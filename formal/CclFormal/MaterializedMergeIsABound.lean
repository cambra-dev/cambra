import CclFormal.Coalesce
import CclFormal.SubtypeCheckDecidesSubtyping
import CclFormal.SubtypingIsTransitive
import CclFormal.UnderFactsIsEquivalent

/-!
# The materialized merge is a bound of both operands

`merge_is_a_bound` connects successful materialization to `Subtyping`.
It requires concrete operands and merge, plus each operand's `DataAgree` relation to the merge.
Its edges are decided with the free theory's answers (`freeAsk`), and a derivation there is one in
every theory, so `merge_is_a_bound_in` states the bound in every theory.
`merge_is_least_position` is a separate conditional statement over representation bounds.

The Boolean sample predicates do not quantify over every possible subtype bound.
See `formal/design.md`, "Bound and leastness hypotheses" and "Checked samples and their limits".
-/

namespace CclFormal
namespace CompactTy

/-- If all three positions materialize, check that the merge bounds both operand types
in the polarity's direction. Otherwise return true without asserting materialization. -/
def MergeIsBoundAt (pol : Bool) (a b : CompactTy) : Bool :=
  match coalesce pol a, coalesce pol b, coalesce pol (merge pol a b) with
  | .ok (some ta), .ok (some tb), .ok (some tm) =>
      if pol then subtypeCheck freeAsk [] ta tm && subtypeCheck freeAsk [] tb tm
      else subtypeCheck freeAsk [] tm ta && subtypeCheck freeAsk [] tm tb
  | _, _, _ => true

/-! ## Concrete positions

`concreteAt pol` combines `wellFormed` and recursive kind resolution, at the polarity coalesce reads
the position at. An `unknown` kind defaults to compute but can merge to data, so separately
defaulted operand types need not describe the combined position. A function slot materializes from
two positions coalesce builds from its operands, the merged domain at the flipped polarity and the
merged codomain (`opsDomain`, `opsCodomain`), so it is concrete where those two are.
-/

/-- A record slot's map is shallower than its position. -/
theorem mapDepth_lt_record {a : List Atom} {m : List (FieldKey × CompactTy)}
    {L : List (List Predicate)} {v : Option (List (FieldKey × CompactTy))}
    {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))} {c : Option (List Predicate)}
    {wd : Option TupleWidth} : mapDepth m < depth (.mk a (some (m, L)) v f c wd) := by
  have h : optRecDepth (some (m, L)) ≤
      Nat.max (optRecDepth (some (m, L))) (Nat.max (optMapDepth v) (optFnDepth f)) :=
    Nat.le_max_left _ _
  rw [depth]
  simp only [optRecDepth] at h ⊢
  omega

/-- A variant slot's map is shallower than its position. -/
theorem mapDepth_lt_variant {a : List Atom} {m : List (FieldKey × CompactTy)}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))} {c : Option (List Predicate)}
    {wd : Option TupleWidth} : mapDepth m < depth (.mk a r (some m) f c wd) := by
  have h : optMapDepth (some m) ≤
      Nat.max (optRecDepth r) (Nat.max (optMapDepth (some m)) (optFnDepth f)) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  rw [depth]
  simp only [optMapDepth] at h ⊢
  omega

/-- A payload a map resolves is no deeper than the map. -/
theorem depth_le_mapDepth_of_lookup {m : List (FieldKey × CompactTy)} {k : FieldKey}
    {v : CompactTy} (h : m.lookup k = some v) : depth v ≤ mapDepth m :=
  le_mapDepth (p := (k, v)) (mem_of_lookup h)

/-- A worklist step: a payload no deeper than its map comes before the map's remaining worklist. -/
theorem worklist_lt {d n len : Nat} (h : d ≤ n) :
    Prod.Lex (· < ·) (· < ·) (d, 0) (n, len + 1) := by
  rcases Nat.lt_or_ge d n with hlt | hge
  · exact Prod.Lex.left _ _ hlt
  · obtain rfl : d = n := by omega
    exact Prod.Lex.right _ (Nat.succ_pos _)

mutual

/-- Every function slot has a resolved kind, and the merged domain and codomain it materializes from
are concrete at the polarities coalesce reads them at. -/
def kindResolvedAt (pol : Bool) : CompactTy → Bool
  | .mk _ r v f _ _ =>
    (match r with
     | none => true
     | some (m, _) => kindResolvedKeys pol m (m.map Prod.fst))
      && (match v with
          | none => true
          | some m => kindResolvedKeys pol m (m.map Prod.fst))
      && (match f with
          | none => true
          | some (k, t) =>
            (k == .data || k == .compute)
              && wellFormed (opsDomain (!pol) t) && kindResolvedAt (!pol) (opsDomain (!pol) t)
              && wellFormed (opsCodomain pol k t) && kindResolvedAt pol (opsCodomain pol k t))
termination_by t => (depth t, 0)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ mapDepth_lt_record
    | exact Prod.Lex.left _ _ mapDepth_lt_variant
    | exact Prod.Lex.left _ _ (depth_opsDomain_lt _)
    | exact Prod.Lex.left _ _ (depth_opsCodomain_lt _ _)

/-- All payloads of a map are `kindResolvedAt` (worklist form, as `wellFormedKeys`). -/
def kindResolvedKeys (pol : Bool) (m : List (FieldKey × CompactTy)) : List FieldKey → Bool
  | [] => true
  | k :: ks =>
    (match h : m.lookup k with
     | some v => kindResolvedAt pol v
     | none => true)
      && kindResolvedKeys pol m ks
termination_by ks => (mapDepth m, ks.length)
decreasing_by
  · exact worklist_lt (depth_le_mapDepth_of_lookup h)
  · exact Prod.Lex.right _ (by simp)

end

/-- A *concrete position* at polarity `pol`: the input-bound invariant, plus a kind at every
function slot that is neither `unknown` nor `conflict`, read through the positions coalesce
materializes at that polarity. The compact-form analogue of a concrete `Ty`, and what
`merge_is_a_bound` assumes of one position. -/
def concreteAt (pol : Bool) (t : CompactTy) : Bool := wellFormed t && kindResolvedAt pol t

/-- Pointwise reading of `kindResolvedKeys`, as `wfKeys_iff`. -/
theorem kindResolvedKeys_iff {pol : Bool} {m : List (FieldKey × CompactTy)} {ks : List FieldKey} :
    kindResolvedKeys pol m ks = true ↔
      ∀ k ∈ ks, ∀ v, m.lookup k = some v → kindResolvedAt pol v = true := by
  induction ks with
  | nil => simp [kindResolvedKeys]
  | cons k ks ih =>
    rw [kindResolvedKeys, Bool.and_eq_true, ih]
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

/-- Conditional monotonicity from absorption to materialized subtyping.
The proof requires concrete positions and domain agreement. Type-level leastness is
proved separately, not by reflecting subtyping into absorption. -/
def CoalesceMonotoneAt (pol : Bool) (a b : CompactTy) : Bool :=
  if equiv (merge pol a b) b then
    match coalesce pol a, coalesce pol b with
    | .ok (some ta), .ok (some tb) =>
        if pol then subtypeCheck freeAsk [] ta tb else subtypeCheck freeAsk [] tb ta
    | _, _ => true
  else true

/-! ## One slot at a time

A position with a single populated slot materializes to that slot's contribution with the position's
refinements attached: the other three helpers answer `none` and
their `if` drops them, so `combine` sees one entry. -/

theorem coalesce_atoms_only (pol : Bool) (as : List Atom) (c : Option (List Predicate)) :
    coalesce pol (.mk as none none none c wd) =
      combine ((atomShapes pol as).map some) c := by
  rw [coalesce, recordShapes_none, variantShapes_none, funShapes_none]
  show combine ((atomShapes pol as).map some ++ [] ++ [] ++ []) c = _
  simp

theorem coalesce_record_only (pol : Bool) (m : List (FieldKey × CompactTy))
    (L : List (List Predicate)) (c : Option (List Predicate)) :
    coalesce pol (.mk [] (some (m, L)) none none c wd) =
      (do
        let x ← recordShapes pol (.mk [] (some (m, L)) none none c wd)
        .ok (x.map (attachRefinements · c))) := by
  rw [coalesce, variantShapes_none, funShapes_none]
  rcases h : recordShapes pol (.mk [] (some (m, L)) none none c wd) with e | x
  · rfl
  · show combine ([] ++ [x] ++ [] ++ []) c = _
    simp [combine]
    rfl

theorem coalesce_variant_only (pol : Bool) (m : List (FieldKey × CompactTy))
    (c : Option (List Predicate)) :
    coalesce pol (.mk [] none (some m) none c wd) =
      (do
        let x ← variantShapes pol (.mk [] none (some m) none c wd)
        .ok (x.map (attachRefinements · c))) := by
  rw [coalesce, recordShapes_none, funShapes_none]
  rcases h : variantShapes pol (.mk [] none (some m) none c wd) with e | x
  · rfl
  · show combine ([] ++ [] ++ [x] ++ []) c = _
    simp [combine]
    rfl

theorem coalesce_fun_only (pol : Bool) (g : KindMerge × MergeTree (CompactTy × CompactTy))
    (c : Option (List Predicate)) :
    coalesce pol (.mk [] none none (some g) c wd) =
      (do
        let x ← funShapes pol (.mk [] none none (some g) c wd)
        .ok (x.map (attachRefinements · c))) := by
  rw [coalesce, recordShapes_none, variantShapes_none]
  rcases h : funShapes pol (.mk [] none none (some g) c wd) with e | x
  · rfl
  · show combine ([] ++ [] ++ [] ++ [x]) c = _
    simp [combine]
    rfl

/-! ## The atoms case

The first case of `CoalesceMonotoneAt`'s proof. Materializing at all means exactly one of the atom,
record, variant, and function shapes is populated, and `absorbedBy pol a b` forces
the same one on both sides, so each case reasons about a single slot. -/

/-- `coalesce` on a position whose only content is atoms and refinements. -/
theorem coalesce_atoms (pol : Bool) (as : List Atom) (c : Option (List Predicate)) :
    coalesce pol (.mk as none none none c wd) =
      (match atomShapes pol as with
       | [] => .ok none
       | [t] => .ok (some (attachRefinements t c))
       | _ => .error .incompatible) := by
  rw [coalesce_atoms_only]
  rcases h : atomShapes pol as with _ | ⟨x, xs⟩
  · simp [combine]
  · rcases xs with _ | ⟨y, ys⟩
    · simp [combine]
    · simp [combine]

/-! ## The relation the proof carries

`Subtyping T [] x y` reads the values of `x` at the root. A product's positions and fields are read
at their paths, so the proof carries the semantic part at every path (`Theory.WithinAt`): a
component's relation, read at its path, is part of its product's. A position's binder references
read the earlier positions, so a tuple reads its position's relation at the point reread through
the position's telescope (`Loc.telescope`). The structural part holds in every context and at every
mode, because a part of a product is judged in its product's context (`positionContext`). `BelowIn`
is the structural part and the semantic part at every path; in any context it is `Subtyping`
(`BelowIn.subtyping`). The proof holds in every theory `T`.
-/

/-- Every point in `x`'s leaves at `π` satisfying `x`'s lifted refinements there is in `y`'s leaves
there and satisfies `y`'s. At the root this is `Theory.Within`. -/
def _root_.CclFormal.Theory.WithinAt (T : Theory) (π : Path) (x y : Ty) : Prop :=
  ∀ p, (∀ e ∈ x.leaves π, T.inLeaf p e.1 e.2) →
    Predicate.allHold (T.atom p) (x.liftedRefinements π) = true →
    (∀ e ∈ y.leaves π, T.inLeaf p e.1 e.2) ∧
      Predicate.allHold (T.atom p) (y.liftedRefinements π) = true

/-- `x` is structurally below `y` in every context and at every mode, and within it at every
path. -/
def BelowIn (T : Theory) (x y : Ty) : Prop :=
  (∀ Δ m, StructurallyBelow T Δ m x y) ∧ ∀ π, T.WithinAt π x y

/-- At the root, a relation at every path is `Theory.Within` in any context. -/
theorem _root_.CclFormal.Theory.WithinAt.within {T : Theory} {Δ : List Binder} {x y : Ty}
    (h : T.WithinAt [] x y) : T.Within Δ x y := by
  refine Theory.Within.of_nil fun p _ hx hxr => ?_
  rw [Ty.refinementsIn_nil] at hxr ⊢
  exact h p hx hxr

theorem BelowIn.subtyping {T : Theory} {Δ : List Binder} {x y : Ty} (h : BelowIn T x y) :
    Subtyping T Δ x y :=
  ⟨h.1 Δ none, (h.2 []).within⟩

/-- The polarity's direction: the lower operand's type below the upper's at a positive position,
above it at a negative one. -/
def Bounded (T : Theory) (pol : Bool) (x y : Ty) : Prop :=
  if pol then BelowIn T x y else BelowIn T y x

/-- A structural relation the product rules build: closed under the tuple and record rules, and
under attaching refinement layers to unrefined sides. `StructurallyBelow T` in every context and at
every mode is one; `ShapeBelow`, which compares the trees alone, is another. The product lemmas
below are stated over any such relation, so the bound and the semantic part alone share them. -/
structure ProductRel (S : Ty → Ty → Prop) : Prop where
  tuple : ∀ {a b : List Ty}, a.length = b.length →
    (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 → S t0 t1) → S (.tuple a) (.tuple b)
  tupleOpen : ∀ {a b : List Ty}, b.length ≤ a.length →
    (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 → S t0 t1) →
    S (.tuple a) (.openTuple b)
  openTuple : ∀ {a b : List Ty}, b.length ≤ a.length →
    (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 → S t0 t1) →
    S (.openTuple a) (.openTuple b)
  record : ∀ {a b : List (String × Ty)},
    (∀ n t1, (n, t1) ∈ b → (lookupBy a n).isSome) →
    (∀ n t0 t1, (n, t1) ∈ b → lookupBy a n = some t0 → S t0 t1) → S (.record a) (.record b)
  attach : ∀ {x y : Ty}, x.isRefined = false → y.isRefined = false → S x y →
    ∀ P Q, S (attachRefinements x P) (attachRefinements y Q)

/-- `x` is below `y` by `S`, and within it at every path. `BelowIn T` is `BelowBy` the structural
part in every context and at every mode. -/
def BelowBy (S : Ty → Ty → Prop) (T : Theory) (x y : Ty) : Prop := S x y ∧ ∀ π, T.WithinAt π x y

/-- `BelowBy` in the polarity's direction. -/
def BoundedBy (S : Ty → Ty → Prop) (T : Theory) (pol : Bool) (x y : Ty) : Prop :=
  if pol then BelowBy S T x y else BelowBy S T y x

/-- A type with refinements attached is within the type. -/
theorem _root_.CclFormal.Theory.within_attach_left {T : Theory} {Δ : List Binder} {t : Ty}
    (ht : t.isRefined = false) (c : Option (List Predicate)) :
    T.Within Δ (attachRefinements t c) t := by
  intro p _ hb hr
  refine ⟨fun e he => hb e (by rw [leaves_attachRefinements]; exact he), ?_⟩
  rw [Ty.refinementsIn, liftedRefinements_attachRefinements [] ht, List.map_append,
    Predicate.allHold_append, Bool.and_eq_true] at hr
  exact hr.2

/-- Refinements attached to the sides of a structural edge between unrefined types keep it: a
product's parts are judged with the lhs as their root, and the attached lhs is within it. -/
theorem _root_.CclFormal.StructurallyBelow.attach {T : Theory} {Δ : List Binder}
    {m : Option Path} {x y : Ty} (hx : x.isRefined = false) (hy : y.isRefined = false)
    (h : StructurallyBelow T Δ m x y) (P Q : Option (List Predicate)) :
    StructurallyBelow T Δ m (attachRefinements x P) (attachRefinements y Q) := by
  have hpx := peel_attachRefinements hx P
  have hpy := peel_attachRefinements hy Q
  have ex : x.peel.1 = x := by rw [Ty.peel_of_not_refined hx]
  have ey : y.peel.1 = y := by rw [Ty.peel_of_not_refined hy]
  have hw : m = none → T.Within Δ (attachRefinements x P) x :=
    fun _ => Theory.within_attach_left hx P
  cases hxp : x.isProduct
  · have hyp : y.isProduct = false := by
      have := h.isProduct_peel
      rw [ex, ey, hxp] at this
      exact this.symm
    exact .of_peel_left (by rw [hpx]; exact hxp)
      (.of_peel_right (by rw [hpy]; exact hyp) (by rw [hpx, hpy]; exact h))
  · cases h with
    | tuple hx' hy' hlen hpt =>
        exact .tuple (hpx.trans (ex.symm.trans hx')) (hpy.trans (ey.symm.trans hy')) hlen
          fun i t0 t1 h0 h1 => StructurallyBelow.narrow_position hw i (hpt i t0 t1 h0 h1)
    | tupleOpen hx' hy' hlen hpt =>
        exact .tupleOpen (hpx.trans (ex.symm.trans hx')) (hpy.trans (ey.symm.trans hy')) hlen
          fun i t0 t1 h0 h1 => StructurallyBelow.narrow_position hw i (hpt i t0 t1 h0 h1)
    | openTuple hx' hy' hlen hpt =>
        exact .openTuple (hpx.trans (ex.symm.trans hx')) (hpy.trans (ey.symm.trans hy')) hlen
          fun i t0 t1 h0 h1 => StructurallyBelow.narrow_position hw i (hpt i t0 t1 h0 h1)
    | record hx' hy' hsome hpt =>
        exact .record (hpx.trans (ex.symm.trans hx')) (hpy.trans (ey.symm.trans hy')) hsome
          fun n t0 t1 hm hl => StructurallyBelow.narrow_parts hw (hpt n t0 t1 hm hl)
    | refinedL => simp [Ty.isRefined] at hx
    | refinedR => simp [Ty.isRefined] at hy
    | chain ha => cases x <;> simp_all [inIntChain, Ty.isProduct]
    | _ => simp [Ty.isProduct] at hxp

theorem structurallyBelow_productRel (T : Theory) :
    ProductRel (fun x y => ∀ Δ m, StructurallyBelow T Δ m x y) :=
  ⟨fun hlen h _ _ => .tuple rfl rfl hlen fun i t0 t1 h0 h1 => h i t0 t1 h0 h1 _ _,
    fun hlen h _ _ => .tupleOpen rfl rfl hlen fun i t0 t1 h0 h1 => h i t0 t1 h0 h1 _ _,
    fun hlen h _ _ => .openTuple rfl rfl hlen fun i t0 t1 h0 h1 => h i t0 t1 h0 h1 _ _,
    fun hsome h _ _ => .record rfl rfl hsome fun n t0 t1 hm hl => h n t0 t1 hm hl _ _,
    fun hx hy h P Q Δ m => (h Δ m).attach hx hy P Q⟩

/-- The trees of two types compared without their frames: the widths and keys of products and the
kinds of their leaves, which is what a theory reads through paths. A function and a variant are
leaves here, below any function or variant. -/
inductive ShapeBelow : Ty → Ty → Prop where
  | base (b : BaseTy) : ShapeBelow (.base b) (.base b)
  | chain {a b : Ty} : inIntChain a = true → inIntChain b = true → ShapeBelow a b
  | dataSource (s : String) : ShapeBelow (.dataSource s) (.dataSource s)
  | txn : ShapeBelow .txn .txn
  | fn {n0 n1 : Option String} {k0 k1 : FunKind} {d0 c0 d1 c1 : Ty} :
      ShapeBelow (.fn n0 k0 d0 c0) (.fn n1 k1 d1 c1)
  | variant {a b : List (FieldKey × Ty)} : ShapeBelow (.variant a) (.variant b)
  | tuple {a b : List Ty} : a.length = b.length →
      (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 → ShapeBelow t0 t1) →
      ShapeBelow (.tuple a) (.tuple b)
  | tupleOpen {a b : List Ty} : b.length ≤ a.length →
      (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 → ShapeBelow t0 t1) →
      ShapeBelow (.tuple a) (.openTuple b)
  | openTuple {a b : List Ty} : b.length ≤ a.length →
      (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 → ShapeBelow t0 t1) →
      ShapeBelow (.openTuple a) (.openTuple b)
  | record {a b : List (String × Ty)} :
      (∀ n t1, (n, t1) ∈ b → (lookupBy a n).isSome) →
      (∀ n t0 t1, (n, t1) ∈ b → lookupBy a n = some t0 → ShapeBelow t0 t1) →
      ShapeBelow (.record a) (.record b)
  | refinedL {b : Ty} {ps : List Predicate} {y : Ty} : ShapeBelow b y → ShapeBelow (.refined b ps) y
  | refinedR {x b : Ty} {ps : List Predicate} : ShapeBelow x b → ShapeBelow x (.refined b ps)

theorem ShapeBelow.of_peel_left : {x y : Ty} → ShapeBelow x.peel.1 y → ShapeBelow x y
  | .refined _ _, _, h => .refinedL (ShapeBelow.of_peel_left h)
  | .base _, _, h | .uintRange _, _, h | .dataSource _, _, h | .txn, _, h | .fn .., _, h
  | .tuple _, _, h | .openTuple _, _, h | .record _, _, h | .variant _, _, h => h

theorem ShapeBelow.of_peel_right : {x y : Ty} → ShapeBelow x y.peel.1 → ShapeBelow x y
  | _, .refined _ _, h => .refinedR (ShapeBelow.of_peel_right h)
  | _, .base _, h | _, .uintRange _, h | _, .dataSource _, h | _, .txn, h | _, .fn .., h
  | _, .tuple _, h | _, .openTuple _, h | _, .record _, h | _, .variant _, h => h

theorem ShapeBelow.peel {x y : Ty} (h : ShapeBelow x y) : ShapeBelow x.peel.1 y.peel.1 := by
  induction h with
  | refinedL _ ih => exact ih
  | refinedR _ ih => exact ih
  | chain ha hb =>
      rw [Ty.peel_of_not_refined (Ty.isRefined_of_inIntChain ha),
        Ty.peel_of_not_refined (Ty.isRefined_of_inIntChain hb)]
      exact .chain ha hb
  | base b => exact .base b
  | dataSource s => exact .dataSource s
  | txn => exact .txn
  | fn => exact .fn
  | variant => exact .variant
  | tuple h1 h2 => exact .tuple h1 h2
  | tupleOpen h1 h2 => exact .tupleOpen h1 h2
  | openTuple h1 h2 => exact .openTuple h1 h2
  | record h1 h2 => exact .record h1 h2

theorem shapeBelow_productRel : ProductRel ShapeBelow :=
  ⟨.tuple, .tupleOpen, .openTuple, .record, fun hx hy h P Q =>
    .of_peel_left (.of_peel_right (by
      rw [peel_attachRefinements hx, peel_attachRefinements hy]; exact h))⟩

/-- A structural edge relates the trees: its frames are what `ShapeBelow` leaves out. -/
theorem _root_.CclFormal.StructurallyBelow.toShape {T : Theory} {Δ : List Binder}
    {m : Option Path} {x y : Ty} (h : StructurallyBelow T Δ m x y) : ShapeBelow x y := by
  induction h with
  | base b => exact .base b
  | chain ha hb => exact .chain ha hb
  | dataSource s => exact .dataSource s
  | txn => exact .txn
  | fnCompute => exact .fn
  | fnData => exact .fn
  | tuple hx hy hlen _ ih =>
      exact .of_peel_left (.of_peel_right (by rw [hx, hy]; exact .tuple hlen ih))
  | tupleOpen hx hy hlen _ ih =>
      exact .of_peel_left (.of_peel_right (by rw [hx, hy]; exact .tupleOpen hlen ih))
  | openTuple hx hy hlen _ ih =>
      exact .of_peel_left (.of_peel_right (by rw [hx, hy]; exact .openTuple hlen ih))
  | record hx hy hsome _ ih =>
      exact .of_peel_left (.of_peel_right (by rw [hx, hy]; exact .record hsome ih))
  | variant => exact .variant
  | refinedL _ _ ih => exact .refinedL ih
  | refinedR _ _ ih => exact .refinedR ih

theorem BelowIn.toShape {T : Theory} {x y : Ty} (h : BelowIn T x y) : BelowBy ShapeBelow T x y :=
  ⟨(h.1 [] none).toShape, h.2⟩

/-- A relation every leaf and lifted refinement of `y` reads from a related part of `x`: the part
`x'` at `σ` holds some of `x`'s leaves and lifted refinements, and the part `y'` of `y` it is
related to holds the leaf or refinement. -/
theorem Theory.withinAt_of_parts {T : Theory} {π : Path} {x y : Ty}
    (hparts : ∀ (e : Path × Ty ⊕ Predicate), (match e with
        | .inl e => e ∈ y.leaves π
        | .inr q => q ∈ y.liftedRefinements π) →
      ∃ σ x' y', (∀ e' ∈ x'.leaves σ, e' ∈ x.leaves π) ∧
        (∀ q ∈ x'.liftedRefinements σ, q ∈ x.liftedRefinements π) ∧ T.WithinAt σ x' y' ∧
        (match e with
          | .inl e => e ∈ y'.leaves σ
          | .inr q => q ∈ y'.liftedRefinements σ)) :
    T.WithinAt π x y := by
  intro p hleaf hlift
  rw [Predicate.allHold_iff] at hlift
  have hpart : ∀ (x' y' : Ty) (σ : Path), (∀ e' ∈ x'.leaves σ, e' ∈ x.leaves π) →
      (∀ q ∈ x'.liftedRefinements σ, q ∈ x.liftedRefinements π) → T.WithinAt σ x' y' →
      (∀ e ∈ y'.leaves σ, T.inLeaf p e.1 e.2) ∧
        Predicate.allHold (T.atom p) (y'.liftedRefinements σ) = true := by
    intro x' y' σ hl hq hw
    exact hw p (fun e he => hleaf e (hl e he))
      ((Predicate.allHold_iff _ _).mpr fun q hq' => hlift q (hq q hq'))
  refine ⟨fun e he => ?_, (Predicate.allHold_iff _ _).mpr fun q hq => ?_⟩
  · obtain ⟨σ, x', y', hl, hq, hw, he'⟩ := hparts (.inl e) he
    exact (hpart x' y' σ hl hq hw).1 e he'
  · obtain ⟨σ, x', y', hl, hq', hw, hqy⟩ := hparts (.inr q) hq
    exact (Predicate.allHold_iff _ _).mp (hpart x' y' σ hl hq' hw).2 q hqy

/-- Two layers of refinements on an unrefined type are one layer holding both. -/
theorem attachRefinements_attachRefinements {t : Ty} (ht : t.isRefined = false)
    (ps : List Predicate) : (c : Option (List Predicate)) →
      attachRefinements (attachRefinements t (some ps)) c =
        attachRefinements t (some (ps ++ c.getD []))
  | none => by
    show attachRefinements t (some ps) = attachRefinements t (some (ps ++ []))
    rw [List.append_nil]
  | some [] => by
    rcases ps with _ | ⟨p, ps⟩
    · simp [attachRefinements]
    · cases t <;> simp_all [attachRefinements, Ty.isRefined]
  | some (q :: qs) => by
    rcases ps with _ | ⟨p, ps⟩
    · cases t <;> simp_all [attachRefinements, Ty.isRefined]
    · cases t <;> simp_all [attachRefinements, Ty.isRefined]

/-- The point's assignment read at `π`: an atom about the element is the root's atom at `π`. -/
def readAtPath (T : Theory) (p : T.Point) (π : Path) : Predicate → Bool :=
  fun q => T.atom p (q.lift π)

theorem allHold_lifted (T : Theory) (p : T.Point) (π : Path) (qs : List Predicate) :
    Predicate.allHold (T.atom p) (qs.map (·.lift π)) = Predicate.allHold (readAtPath T p π) qs :=
  Predicate.allHold_lift _ _ _

/-- Refinements ride a relation of unrefined types: where the points of the lower one satisfying
its lifted refinements and `P` satisfy `Q`, attaching `P` and `Q` keeps the relation. -/
theorem BelowBy.attach {S : Ty → Ty → Prop} (hS : ProductRel S) {T : Theory} {x y : Ty}
    (hx : x.isRefined = false) (hy : y.isRefined = false)
    (h : BelowBy S T x y) {P Q : Option (List Predicate)}
    (hPQ : ∀ π p, (∀ e ∈ x.leaves π, T.inLeaf p e.1 e.2) →
      Predicate.allHold (T.atom p) (x.liftedRefinements π) = true →
      Predicate.allHold (readAtPath T p π) (P.getD []) = true →
      Predicate.allHold (readAtPath T p π) (Q.getD []) = true) :
    BelowBy S T (attachRefinements x P) (attachRefinements y Q) := by
  refine ⟨hS.attach hx hy h.1 P Q, fun π p hleaf hlift => ?_⟩
  · rw [leaves_attachRefinements] at hleaf
    rw [liftedRefinements_attachRefinements π hx, Predicate.allHold_append,
      allHold_lifted, Bool.and_eq_true] at hlift
    obtain ⟨hl, hr⟩ := h.2 π p hleaf hlift.2
    refine ⟨by rw [leaves_attachRefinements]; exact hl, ?_⟩
    rw [liftedRefinements_attachRefinements π hy, Predicate.allHold_append, allHold_lifted, hr,
      hPQ π p hleaf hlift.2 hlift.1]
    rfl

theorem BelowIn.attach {T : Theory} {x y : Ty} (hx : x.isRefined = false) (hy : y.isRefined = false)
    (h : BelowIn T x y) {P Q : Option (List Predicate)}
    (hPQ : ∀ π p, (∀ e ∈ x.leaves π, T.inLeaf p e.1 e.2) →
      Predicate.allHold (T.atom p) (x.liftedRefinements π) = true →
      Predicate.allHold (readAtPath T p π) (P.getD []) = true →
      Predicate.allHold (readAtPath T p π) (Q.getD []) = true) :
    BelowIn T (attachRefinements x P) (attachRefinements y Q) :=
  BelowBy.attach (structurallyBelow_productRel T) hx hy h hPQ

/-! ### Reading a product's rows

A product's rows read through its paths (`withRows`), and a product structurally below another has
every path the other has (`Ty.hasPath_of_structurallyBelow`), so the lower one's rows read through
at least the upper one's paths. A point of a product satisfies the description its positions' and
fields' types give it (`allHold_description`), which `rowsRefinements` takes out of the rows.
-/

theorem Ty.hasPath_nil (t : Ty) : t.hasPath [] = true := by
  cases t <;> simp [Ty.hasPath]

theorem Ty.hasPath_refined (b : Ty) (ps : List Predicate) (σ : Path) :
    (Ty.refined b ps).hasPath σ = b.hasPath σ := by
  cases σ with
  | nil => simp [Ty.hasPath_nil]
  | cons k σ => simp [Ty.hasPath]

theorem Ty.hasPath_tuple (ts : List Ty) (i : Nat) (σ : Path) :
    (Ty.tuple ts).hasPath (.idx i :: σ) = (match ts[i]? with
      | some t => t.hasPath σ
      | none => false) := by
  rw [Ty.hasPath]
  split <;> simp_all

theorem Ty.hasPath_openTuple (ts : List Ty) (i : Nat) (σ : Path) :
    (Ty.openTuple ts).hasPath (.idx i :: σ) = (match ts[i]? with
      | some t => t.hasPath σ
      | none => false) := by
  rw [Ty.hasPath]
  split <;> simp_all

theorem Ty.hasPath_record (fs : List (String × Ty)) (n : String) (σ : Path) :
    (Ty.record fs).hasPath (.name n :: σ) = (match lookupBy fs n with
      | some t => t.hasPath σ
      | none => false) := by
  rw [Ty.hasPath]
  split <;> simp_all

/-- Of a tuple's positions, the path into one the other lists. -/
theorem hasPath_seq {a b : List Ty} (hlen : b.length ≤ a.length)
    (ih : ∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 →
      ∀ σ, t1.hasPath σ = true → t0.hasPath σ = true)
    (i : Nat) (σ : Path) :
    (match b[i]? with | some t => t.hasPath σ | none => false) = true →
      (match a[i]? with | some t => t.hasPath σ | none => false) = true := by
  intro h
  rcases hb : b[i]? with _ | t1
  · rw [hb] at h; cases h
  rw [hb] at h
  have hi : i < b.length := by
    rcases Nat.lt_or_ge i b.length with hi | hi
    · exact hi
    · rw [List.getElem?_eq_none hi] at hb; cases hb
  have ha : a[i]? = some (a[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  rw [ha]
  exact ih i _ t1 ha hb σ h

/-- A type below another in the trees alone has every path the other has: a product below another
has its positions and fields, and every other type has only the root. -/
theorem Ty.hasPath_of_shapeBelow {x y : Ty} (h : ShapeBelow x y) :
    ∀ σ, y.hasPath σ = true → x.hasPath σ = true := by
  induction h with
  | @chain a b hx hy =>
    intro σ hσ
    cases σ with
    | nil => exact Ty.hasPath_nil _
    | cons k σ =>
      exfalso
      cases b <;> simp_all [inIntChain, Ty.hasPath]
  | tuple hlen _ ih =>
    intro σ hσ
    rcases σ with _ | ⟨k, σ⟩
    · exact Ty.hasPath_nil _
    rcases k with i | n
    · rw [Ty.hasPath_tuple] at hσ ⊢
      exact hasPath_seq (by omega) ih i σ hσ
    · simp [Ty.hasPath] at hσ
  | tupleOpen hlen _ ih =>
    intro σ hσ
    rcases σ with _ | ⟨k, σ⟩
    · exact Ty.hasPath_nil _
    rcases k with i | n
    · rw [Ty.hasPath_openTuple] at hσ
      rw [Ty.hasPath_tuple]
      exact hasPath_seq hlen ih i σ hσ
    · simp [Ty.hasPath] at hσ
  | openTuple hlen _ ih =>
    intro σ hσ
    rcases σ with _ | ⟨k, σ⟩
    · exact Ty.hasPath_nil _
    rcases k with i | n
    · rw [Ty.hasPath_openTuple] at hσ ⊢
      exact hasPath_seq hlen ih i σ hσ
    · simp [Ty.hasPath] at hσ
  | @record a b hkeys _ ih =>
    intro σ hσ
    rcases σ with _ | ⟨k, σ⟩
    · exact Ty.hasPath_nil _
    rcases k with i | n
    · simp [Ty.hasPath] at hσ
    · rw [Ty.hasPath_record] at hσ ⊢
      rcases hb : lookupBy b n with _ | t1
      · rw [hb] at hσ; cases hσ
      rw [hb] at hσ
      have hmem := lookupBy_mem hb
      obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.mp (hkeys n t1 hmem)
      rw [ht0]
      exact ih n t0 t1 hmem ht0 σ hσ
  | refinedL _ ih =>
    intro σ hσ
    rw [Ty.hasPath_refined]
    exact ih σ hσ
  | refinedR _ ih =>
    intro σ hσ
    rw [Ty.hasPath_refined] at hσ
    exact ih σ hσ
  | _ =>
    intro σ hσ
    cases σ <;> simp_all [Ty.hasPath]

/-- The same of a structural edge, which relates the trees. -/
theorem Ty.hasPath_of_structurallyBelow {T : Theory} {Δ : List Binder} {m : Option Path}
    {x y : Ty} (h : StructurallyBelow T Δ m x y) :
    ∀ σ, y.hasPath σ = true → x.hasPath σ = true :=
  Ty.hasPath_of_shapeBelow h.toShape

/-- A point in a type's leaves at `π` satisfies the bounds of its range leaves, read at `π`. -/
theorem allHold_leafBounds {T : Theory} {p : T.Point} {π : Path} {t : Ty}
    (hleaf : ∀ e ∈ t.leaves π, T.inLeaf p e.1 e.2) :
    Predicate.allHold (readAtPath T p π) t.leafBounds = true := by
  rw [← allHold_lifted, Predicate.allHold_iff]
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp hq'
  rcases e with ⟨σ, l⟩
  obtain ⟨n, rfl⟩ : ∃ n, l = .uintRange n := by
    cases l <;> first | exact ⟨_, rfl⟩ | simp at hqe
  simp only at hqe
  have hin : (π ++ σ, Ty.uintRange n) ∈ t.leaves π := by
    have := Ty.leaves_append π [] t
    rw [List.append_nil] at this
    rw [this]
    exact List.mem_map.mpr ⟨(σ, .uintRange n), he, rfl⟩
  have hb : T.below p (π ++ σ) n := hleaf _ hin
  have hall := (T.allHold_rangeBound_iff p hb.1 n).mpr hb
  rw [Predicate.allHold_iff] at hall
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hqe
  rw [Predicate.lift_lift]
  exact hall _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-- A point in a type at `π` satisfying its lifted refinements satisfies the description its rows
are read beside (`withRows`). -/
theorem allHold_description {T : Theory} {p : T.Point} {π : Path} {t : Ty}
    (hleaf : ∀ e ∈ t.leaves π, T.inLeaf p e.1 e.2)
    (hlift : Predicate.allHold (T.atom p) (t.liftedRefinements π) = true) :
    Predicate.allHold (readAtPath T p π) (t.liftedRefinements [] ++ t.leafBounds) = true := by
  rw [Predicate.allHold_append, allHold_leafBounds hleaf, ← allHold_lifted,
    ← Ty.liftedRefinements_append, List.append_nil, hlift]
  rfl

/-- At a point in a leaf of the `Int` chain, the assignment read there compares as integers. -/
theorem compared_readAtPath {T : Theory} {p : T.Point} {π : Path} {t : Ty}
    (h : T.inLeaf p π t) : Compared (inIntChain t) (readAtPath T p π) := by
  refine ⟨T.atom_coherent p π, ?_⟩
  cases hc : inIntChain t
  · exact Or.inl rfl
  · have hprim : T.prim p π .int := by
      rcases t with (_ | _ | _ | _) | n | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp_all [inIntChain, Theory.inLeaf, Theory.below]
    exact Or.inr (Or.inl ⟨_, _, T.atom_lift_eq_readAt p hprim⟩)

/-- At a point in an atom's leaf, the assignment read there satisfies its rank's bound. -/
theorem rankBound_readAtPath {T : Theory} {p : T.Point} {π : Path} {α : Atom} {r : ChainRank}
    (hr : α.chainRank = some r) (h : T.inLeaf p π (atomTy α)) :
    rankBound (readAtPath T p π) r = true := by
  rcases α with (b | n | s | _) <;> (try cases b) <;>
    simp only [Atom.chainRank, reduceCtorEq, Option.some.injEq] at hr
  · subst hr
    rfl
  · subst hr
    simp only [rankBound]
    rw [← allHold_lifted]
    exact (T.allHold_rangeBound_iff p h.1 n).mpr h

/-- Two function types relate at every path wherever they relate structurally: a function is a
leaf the theory does not read. -/
theorem belowIn_fn {T : Theory} {n0 n1 : Option String} {k0 k1 : FunKind} {d0 c0 d1 c1 : Ty}
    (h : ∀ Δ m, StructurallyBelow T Δ m (.fn n0 k0 d0 c0) (.fn n1 k1 d1 c1)) :
    BelowIn T (.fn n0 k0 d0 c0) (.fn n1 k1 d1 c1) := by
  refine ⟨h, fun π p _ _ => ⟨fun e he => ?_, by simp [Ty.liftedRefinements, Predicate.allHold]⟩⟩
  simp only [Ty.leaves, List.mem_singleton] at he
  subst he
  trivial

/-- A positive merge its upper operand absorbs: at every assignment the position compares where the
merge keeps the lower operand's refinements, they entail the upper operand's. -/
theorem reads_of_absorbed_true {ints : Bool} {w1 w2 : Option ChainRank} {p q : List Predicate}
    (h : refinementsEquiv ints (mergeSlot true true w1 (some p) true w2 (some q)) (some q) = true)
    {a : Predicate → Bool} (ha : Compared ints a) (hk : keptBy a true w1 w2 = true)
    (hp : Predicate.allHold a p = true) : Predicate.allHold a q = true := by
  have := refinementsEquiv_iff.mp h a ha
  rw [slotRead_mergeSlot] at this
  simp only [contributed_shaped, slotRead, Option.map_some, hp, hk, mergeTruth,
    Bool.true_and, ↓reduceIte, Bool.true_or, Option.some.injEq] at this
  exact this.symm

/-- A negative merge its upper operand absorbs: at every assignment the position compares, the
upper operand's refinements entail the lower operand's. -/
theorem reads_of_absorbed_false {ints : Bool} {w1 w2 : Option ChainRank} {p q : List Predicate}
    (h : refinementsEquiv ints (mergeSlot false true w1 (some p) true w2 (some q)) (some q) = true)
    {a : Predicate → Bool} (ha : Compared ints a) (hq : Predicate.allHold a q = true) :
    Predicate.allHold a p = true := by
  have := refinementsEquiv_iff.mp h a ha
  rw [slotRead_mergeSlot] at this
  simp only [contributed_shaped, slotRead, Option.map_some, hq, keptBy_false, mergeTruth,
    Bool.and_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at this
  exact this

/-- A positive merge its upper operand absorbs at a position off the `Int` chain: `𝑝 ∨ 𝑞`
coherently equivalent to `𝑞` makes `𝑝` entail `𝑞` coherently. -/
theorem CoherentEntails_of_absorbed_true {p q : List Predicate}
    (h : refinementsEquiv false (mergeSlot true true none (some p) true none (some q)) (some q)
      = true) :
    CoherentEntails p q :=
  fun _ hc hp => reads_of_absorbed_true h ⟨hc, Or.inl rfl⟩ rfl hp

/-- A negative merge its upper operand absorbs at a position off the `Int` chain: `𝑝 ∧ 𝑞`
coherently equivalent to `𝑞` makes `𝑞` entail `𝑝` coherently. -/
theorem CoherentEntails_of_absorbed_false {p q : List Predicate}
    (h : refinementsEquiv false (mergeSlot false true none (some p) true none (some q)) (some q)
      = true) :
    CoherentEntails q p :=
  fun _ hc hq => reads_of_absorbed_false h ⟨hc, Or.inl rfl⟩ hq

/-! ## Keyed slots

A keyed slot materializes its payloads in the map's order, so the shape's fields are the map's keys
carrying the payloads' types. `KeyedRelation` is that relation, and
the three keyed cases all read their slot through it. -/

/-- Two keyed lists carrying the same keys in the same order, payloads related by
`R`. -/
def KeyedRelation {α β} (R : α → β → Prop) : List (FieldKey × α) → List (FieldKey × β) → Prop
  | [], [] => True
  | (k, v) :: m, (k', t) :: kvs => k = k' ∧ R v t ∧ KeyedRelation R m kvs
  | _, _ => False

/-- A key resolving on the left resolves on the right, to a related payload. -/
theorem KeyedRelation.lookup {α β} {R : α → β → Prop} :
    ∀ {m : List (FieldKey × α)} {kvs : List (FieldKey × β)}, KeyedRelation R m kvs →
      ∀ {k v}, m.lookup k = some v → ∃ t, kvs.lookup k = some t ∧ R v t
  | [], [], _, _, _, hl => by simp at hl
  | [], _ :: _, h, _, _, _ => by simp [KeyedRelation] at h
  | _ :: _, [], h, _, _, _ => by simp [KeyedRelation] at h
  | (k, v) :: m, (k', t) :: kvs, h, k₀, v₀, hl => by
    obtain ⟨hk, hR, hrest⟩ := h
    subst hk
    simp only [List.lookup_cons] at hl ⊢
    by_cases hbeq : (k₀ == k) = true
    · rw [hbeq] at hl ⊢
      simp only at hl ⊢
      cases hl
      exact ⟨t, rfl, hR⟩
    · simp only [Bool.not_eq_true] at hbeq
      rw [hbeq] at hl ⊢
      simp only at hl ⊢
      exact KeyedRelation.lookup hrest hl

/-- A key resolving on the right resolves on the left, to a related payload —
the converse of [`KeyedRelation.lookup`]. -/
theorem KeyedRelation.lookup' {α β} {R : α → β → Prop} :
    ∀ {m : List (FieldKey × α)} {kvs : List (FieldKey × β)}, KeyedRelation R m kvs →
      ∀ {k t}, kvs.lookup k = some t → ∃ v, m.lookup k = some v ∧ R v t
  | [], [], _, _, _, hl => by simp at hl
  | [], _ :: _, h, _, _, _ => by simp [KeyedRelation] at h
  | _ :: _, [], h, _, _, _ => by simp [KeyedRelation] at h
  | (k, v) :: m, (k', t) :: kvs, h, k₀, t₀, hl => by
    obtain ⟨hk, hR, hrest⟩ := h
    subst hk
    simp only [List.lookup_cons] at hl ⊢
    by_cases hbeq : (k₀ == k) = true
    · rw [hbeq] at hl ⊢
      simp only at hl ⊢
      cases hl
      exact ⟨v, rfl, hR⟩
    · simp only [Bool.not_eq_true] at hbeq
      rw [hbeq] at hl ⊢
      simp only at hl ⊢
      exact KeyedRelation.lookup' hrest hl

/-- The keys of a related pair agree, so a key missing on the left is missing on
the right. -/
theorem KeyedRelation.keys {α β} {R : α → β → Prop} :
    ∀ {m : List (FieldKey × α)} {kvs : List (FieldKey × β)}, KeyedRelation R m kvs →
      kvs.map Prod.fst = m.map Prod.fst
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [KeyedRelation] at h
  | _ :: _, [], h => by simp [KeyedRelation] at h
  | (k, v) :: m, (k', t) :: kvs, h => by
    obtain ⟨hk, -, hrest⟩ := h
    subst hk
    simpa using KeyedRelation.keys hrest

/-- `coalesce` materializes a keyed slot pointwise: the two `mapM`s it runs give
exactly `KeyedRelation`. -/
theorem coalesce_keyed_rel (pol : Bool) :
    ∀ (m : List (FieldKey × CompactTy)) (payloads : List (Option Ty)) (ts : List Ty),
      m.mapM (fun kv => coalesce pol kv.2) = .ok payloads → payloads.mapM id = some ts →
      KeyedRelation (fun v t => coalesce pol v = .ok (some t)) m ((m.map Prod.fst).zip ts)
  | [], payloads, ts, hm, hp => by
    cases mapM_ok_nil hm
    cases mapM_some_nil hp
    trivial
  | (k, v) :: m, payloads, ts, hm, hp => by
    obtain ⟨o, ps, hov, hps, rfl⟩ := mapM_ok_cons hm
    obtain ⟨t, ts', hot, hpts, rfl⟩ := mapM_some_cons hp
    have ho : o = some t := hot
    subst ho
    refine ⟨rfl, hov, ?_⟩
    exact coalesce_keyed_rel pol m ps ts' hps hpts

/-- `coalesce` on a position whose only content is a variant slot and refinements. -/
theorem coalesce_variant_ok (pol : Bool) {m : List (FieldKey × CompactTy)}
    {c : Option (List Predicate)} {ty : Ty}
    (h : coalesce pol (.mk [] none (some m) none c wd) = .ok (some ty)) :
    ∃ kvs, ty = attachRefinements (.variant kvs) c ∧
      KeyedRelation (fun v t => coalesce pol v = .ok (some t)) m kvs := by
  have hattach : m.attach.mapM (fun vp => coalesce pol vp.val.snd)
      = m.mapM (fun kv => coalesce pol kv.2) := by
    have hgen : ∀ (f : FieldKey × CompactTy → Except CoalesceError (Option Ty)),
        m.attach.mapM (fun x => f x.1) = m.mapM f := by
      intro f
      simp
    exact hgen (fun kv => coalesce pol kv.2)
  -- Case on the slot's contribution first: that reduces the outer bind, so the
  -- contribution's own shape is read off `hv` rather than through it.
  rcases hv : variantShapes pol (.mk [] none (some m) none c wd) with e | x <;>
    rw [coalesce_variant_only, hv] at h
  · cases h
  rcases x with _ | base
  · cases h
  cases h
  rw [variantShapes, hattach] at hv
  rcases hpay : m.mapM (fun kv => coalesce pol kv.2) with e | payloads <;> rw [hpay] at hv
  · cases hv
  · -- The remaining bind reduces definitionally, which a type ascription is
    -- enough to say.
    replace hv : (Except.ok ((payloads.mapM id).map
        (fun ts => Ty.variant ((m.map Prod.fst).zip ts))) : Except CoalesceError (Option Ty))
        = .ok (some base) := hv
    rcases hts : payloads.mapM id with _ | ts <;> rw [hts] at hv
    · cases hv
    · cases hv
      exact ⟨(m.map Prod.fst).zip ts, rfl, coalesce_keyed_rel pol m payloads ts hpay hts⟩

/-- `coalesce` on a position whose only content is a record slot and refinements: the
payloads materialize pointwise, and the shape is the tuple the width names when the keys are
indices and a record when they are names. The refusals — an empty field set, mixed keys, a
conflicted width, and an index map that is not its width's positions — do not materialize. -/
theorem coalesce_record_ok (pol : Bool) {m : List (FieldKey × CompactTy)}
    {L : List (List Predicate)}
    {c : Option (List Predicate)} {wd : Option TupleWidth} {ty : Ty}
    (h : coalesce pol (.mk [] (some (m, L)) none none c wd) = .ok (some ty)) :
    m ≠ [] ∧ ∃ (ts : List Ty) (base : Ty), ty = attachRefinements (withRows L base) c ∧
      KeyedRelation (fun v t => coalesce pol v = .ok (some t)) m ((m.map Prod.fst).zip ts) ∧
      ((∃ idxs us, indexKeys m = some idxs ∧ byIndex m.length (idxs.zip ts) = some us ∧
          TupleOf wd m.length us base) ∨
       (∃ names, nameKeys m = some names ∧ base = .record (names.zip ts))) := by
  have hattach : m.attach.mapM (fun rp => coalesce pol rp.val.snd)
      = m.mapM (fun kv => coalesce pol kv.2) := by
    have hgen : ∀ (f : FieldKey × CompactTy → Except CoalesceError (Option Ty)),
        m.attach.mapM (fun x => f x.1) = m.mapM f := by
      intro f
      simp
    exact hgen (fun kv => coalesce pol kv.2)
  rcases hr : recordShapes pol (.mk [] (some (m, L)) none none c wd) with e | x <;>
    rw [coalesce_record_only, hr] at h
  · cases h
  rcases x with _ | base
  · cases h
  cases h
  rw [recordShapes, hattach] at hr
  by_cases hm : m.isEmpty = true
  · rw [if_pos hm] at hr
    cases hr
  rw [if_neg hm] at hr
  refine ⟨fun hnil => hm (by simp [hnil]), ?_⟩
  rcases hidx : indexKeys m with _ | idxs <;> rw [hidx] at hr <;> try simp only at hr
  · rcases hnm : nameKeys m with _ | names <;> rw [hnm] at hr <;> try simp only at hr
    · cases hr
    · rcases hpay : m.mapM (fun kv => coalesce pol kv.2) with e | payloads <;> rw [hpay] at hr
      · cases hr
      · replace hr : (Except.ok ((payloads.mapM id).map
            (fun ts => withRows L (Ty.record (names.zip ts))))
            : Except CoalesceError (Option Ty)) = .ok (some base) := hr
        rcases hts : payloads.mapM id with _ | ts <;> rw [hts] at hr
        · cases hr
        · cases hr
          exact ⟨ts, _, rfl, coalesce_keyed_rel pol m payloads ts hpay hts,
            Or.inr ⟨names, rfl, rfl⟩⟩
  · rcases hpay : m.mapM (fun kv => coalesce pol kv.2) with e | payloads <;> rw [hpay] at hr
    · cases hr
    · replace hr : (do
          let shape ← tupleShape wd idxs payloads
          pure (shape.map (withRows L)) : Except CoalesceError (Option Ty)) = .ok (some base) := hr
      rcases hsh : tupleShape wd idxs payloads with e | sh <;> rw [hsh] at hr
      · cases hr
      replace hr : (Except.ok (sh.map (withRows L)) : Except CoalesceError (Option Ty))
          = .ok (some base) := hr
      rcases sh with _ | bare
      · cases hr
      cases hr
      obtain ⟨ts, us, hts, hus, hof⟩ := tupleShape_ok hsh
      have hilen : idxs.length = m.length := by
        have := congrArg List.length (indexKeys_keys hidx)
        simpa using this.symm
      rw [hilen] at hus hof
      exact ⟨ts, bare, rfl, coalesce_keyed_rel pol m payloads ts hpay hts,
        Or.inl ⟨idxs, us, rfl, hus, hof⟩⟩

/-- Dedup keeps a non-empty list non-empty, so a position with atoms contributes
a shape. -/
theorem eraseDups_ne_nil {α} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l ≠ [] → l.eraseDups ≠ []
  | [], h => absurd rfl h
  | x :: xs, _ => by
    intro hz
    have hmem : x ∈ (x :: xs).eraseDups := List.mem_eraseDups.mpr (by simp)
    rw [hz] at hmem
    simp at hmem

/-- Two leaves of one position related in the subtype direction: equal, or on the `Int` chain with
the lower one's values among the upper's. -/
def LeafLe (x y : Ty) : Prop := x = y ∨ intChainLe x y = true

/-- A leaf whose type the theory reads at most as a base is within itself at every path. -/
theorem withinAt_refl {T : Theory} (π : Path) (x : Ty) : T.WithinAt π x x :=
  fun _ h1 h2 => ⟨h1, h2⟩

/-- Two leaves of the `Int` chain, the lower one's values among the upper's. -/
theorem belowIn_of_intChainLe {T : Theory} {x y : Ty} (h : intChainLe x y = true) :
    BelowIn T x y := by
  unfold intChainLe at h
  split at h
  · rename_i a b
    refine ⟨fun _ _ => .chain rfl rfl, fun π p hl _ => ?_⟩
    simp only [Ty.leaves, List.mem_singleton, forall_eq, Ty.liftedRefinements] at hl ⊢
    exact ⟨T.below_mono hl (by simpa using h), rfl⟩
  · refine ⟨fun _ _ => .chain rfl rfl, fun π p hl _ => ?_⟩
    simp only [Ty.leaves, List.mem_singleton, forall_eq, Ty.liftedRefinements] at hl ⊢
    exact ⟨T.below_int hl, rfl⟩
  · exact ⟨fun _ _ => .base .int, fun π => withinAt_refl π _⟩
  · cases h

/-- An atom's type is below itself. -/
theorem belowIn_atomTy_refl (T : Theory) (α : Atom) : BelowIn T (atomTy α) (atomTy α) := by
  refine ⟨fun _ _ => ?_, fun π => withinAt_refl π _⟩
  rcases α with (b | n | s | _)
  · exact .base b
  · exact .chain rfl rfl
  · exact .dataSource s
  · exact .txn

theorem belowIn_atomTy (T : Theory) {α β : Atom} (h : LeafLe (atomTy α) (atomTy β)) :
    BelowIn T (atomTy α) (atomTy β) := by
  rcases h with h | h
  · rw [h]
    exact belowIn_atomTy_refl T β
  · exact belowIn_of_intChainLe h

theorem intChainToward_refl (pol : Bool) {x : Ty} (h : inIntChain x = true) :
    intChainToward pol x x = true := by
  unfold inIntChain at h
  split at h <;> cases pol <;> simp_all [intChainToward, intChainLe]

theorem intChainToward_total (pol : Bool) {x y : Ty} (hx : inIntChain x = true)
    (hy : inIntChain y = true) : intChainToward pol x y = true ∨ intChainToward pol y x = true := by
  unfold inIntChain at hx hy
  split at hx <;> split at hy <;> cases pol <;> simp_all [intChainToward, intChainLe] <;> omega

theorem intChainToward_trans (pol : Bool) {x y z : Ty} (h1 : intChainToward pol x y = true)
    (h2 : intChainToward pol y z = true) : intChainToward pol x z = true := by
  cases pol <;> simp only [intChainToward, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
    unfold intChainLe at h1 h2 <;> split at h1 <;> split at h2 <;>
    simp_all [intChainLe] <;> omega

/-- A list holding a chain atom holds an extreme one: every chain atom there is toward it. -/
theorem exists_intChain_extreme (pol : Bool) :
    ∀ {L : List Ty} {x : Ty}, x ∈ L → inIntChain x = true →
      ∃ m ∈ L, inIntChain m = true ∧ ∀ u ∈ L, inIntChain u = true → intChainToward pol u m = true
  | [], _, hx, _ => absurd hx (by simp)
  | y :: ys, x, hx, hxc => by
    by_cases hrest : ∃ z ∈ ys, inIntChain z = true
    · obtain ⟨z, hz, hzc⟩ := hrest
      obtain ⟨m, hm, hmc, hmax⟩ := exists_intChain_extreme pol hz hzc
      by_cases hyc : inIntChain y = true
      · rcases intChainToward_total pol hyc hmc with hym | hmy
        · refine ⟨m, List.mem_cons_of_mem _ hm, hmc, fun u hu huc => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hym
          · exact hmax u hu huc
        · refine ⟨y, List.mem_cons_self .., hyc, fun u hu huc => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu
          · exact intChainToward_refl pol hyc
          · exact intChainToward_trans pol (hmax u hu huc) hmy
      · refine ⟨m, List.mem_cons_of_mem _ hm, hmc, fun u hu huc => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · exact absurd huc hyc
        · exact hmax u hu huc
    · have hy : x = y := by
        rcases List.mem_cons.mp hx with h | h
        · exact h
        · exact absurd ⟨x, h, hxc⟩ hrest
      subst hy
      refine ⟨x, List.mem_cons_self .., hxc, fun u hu huc => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact intChainToward_refl pol hxc
      · exact absurd ⟨u, hu, huc⟩ hrest

/-- The extreme chain atom survives `absorbUIntRanges`. -/
theorem mem_absorbUIntRanges_of_extreme {pol : Bool} {L : List Ty} {m : Ty} (hm : m ∈ L)
    (hmax : ∀ u ∈ L, inIntChain u = true → intChainToward pol u m = true) :
    m ∈ absorbUIntRanges pol L := by
  refine List.mem_filter.mpr ⟨hm, ?_⟩
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_true]
  refine Or.inr fun u hu => ?_
  cases huc : inIntChain u
  · simp
  · simp [hmax u hu huc]

/-- `absorbUIntRanges` keeps a subset of its input. -/
theorem mem_of_mem_absorbUIntRanges {pol : Bool} {L : List Ty} {t : Ty}
    (h : t ∈ absorbUIntRanges pol L) : t ∈ L :=
  (List.mem_filter.mp h).1

/-- `absorbUIntRanges` keeps every atom off the chain and the chain's extreme, so it keeps a
non-empty list non-empty. -/
theorem absorbUIntRanges_ne_nil (pol : Bool) {L : List Ty} (h : L ≠ []) :
    absorbUIntRanges pol L ≠ [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L h
  intro he
  cases hxc : inIntChain x
  · have : x ∈ absorbUIntRanges pol L := List.mem_filter.mpr ⟨hx, by simp [hxc]⟩
    simp [he] at this
  · obtain ⟨m, hm, -, hmax⟩ := exists_intChain_extreme pol hx hxc
    have := mem_absorbUIntRanges_of_extreme hm hmax
    simp [he] at this

theorem atomShapes_nil (pol : Bool) : atomShapes pol [] = [] := by
  simp [atomShapes, absorbUIntRanges]

theorem atomShapes_ne_nil (pol : Bool) {as : List Atom} (h : as ≠ []) : atomShapes pol as ≠ [] :=
  absorbUIntRanges_ne_nil pol (eraseDups_ne_nil (by simpa using h))

/-- **Materializing means exactly one slot carries the position.** The four
contributions concatenate and `combine` accepts only a singleton, so a position with two populated
slots has no type — which is what lets every case of the
monotonicity lemma be about a single slot. -/
theorem coalesce_shape (pol : Bool) {as : List Atom}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {v : Option (List (FieldKey × CompactTy))}
      {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))}
    {c : Option (List Predicate)} {ty : Ty}
    (h : coalesce pol (.mk as r v f c wd) = .ok (some ty)) :
    (as ≠ [] ∧ r = none ∧ v = none ∧ f = none) ∨
    (as = [] ∧ (∃ m, r = some m) ∧ v = none ∧ f = none) ∨
    (as = [] ∧ r = none ∧ (∃ m, v = some m) ∧ f = none) ∨
    (as = [] ∧ r = none ∧ v = none ∧ ∃ g, f = some g) := by
  rw [coalesce] at h
  rcases hr : recordShapes pol (.mk as r v f c wd) with e | rx <;> rw [hr] at h
  · cases h
  rcases hv : variantShapes pol (.mk as r v f c wd) with e | vx <;> rw [hv] at h
  · cases h
  rcases hf : funShapes pol (.mk as r v f c wd) with e | fx <;> rw [hf] at h
  · cases h
  obtain ⟨t, hlen, -⟩ := combine_ok h
  -- One shape survives, so the four contributions' lengths sum to one. The atom
  -- contribution is non-empty exactly when the atom list is.
  have hcount := congrArg List.length hlen
  have hzero : (atomShapes pol as).length = 0 → as = [] := by
    intro hz
    rcases as with _ | ⟨a, as'⟩
    · rfl
    · exact absurd (List.eq_nil_of_length_eq_zero hz) (atomShapes_ne_nil pol (by simp))
  have hpos : as ≠ [] → 0 < (atomShapes pol as).length := by
    intro hne
    rcases hd : atomShapes pol as with _ | ⟨x, xs⟩
    · exact absurd hd (atomShapes_ne_nil pol hne)
    · simp
  rcases r with _ | mr <;> rcases v with _ | mv <;> rcases f with _ | g <;>
    simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true,
      List.length_append, List.length_map, List.length_nil, List.length_cons,
      Nat.add_zero, Nat.zero_add] at hcount
  · exact Or.inl ⟨fun hnil => by rw [hnil, atomShapes_nil] at hcount; simp at hcount, rfl, rfl, rfl⟩
  · refine Or.inr (Or.inr (Or.inr ⟨?_, rfl, rfl, ⟨g, rfl⟩⟩))
    exact hzero (by omega)
  · refine Or.inr (Or.inr (Or.inl ⟨?_, rfl, ⟨mv, rfl⟩, rfl⟩))
    exact hzero (by omega)
  · exact absurd hcount (by omega)
  · refine Or.inr (Or.inl ⟨?_, ⟨mr, rfl⟩, rfl, rfl⟩)
    exact hzero (by omega)
  · exact absurd hcount (by omega)
  · exact absurd hcount (by omega)
  · exact absurd hcount (by omega)

/-! ## Where the merge had to move a data domain

`DataAgree` requires equivalent domains when the left function is data, at either polarity.
It recurses into shared keyed payloads, both directions of domain pairs, and codomains.
This is a proof hypothesis, not a characterization of arbitrary bound existence.
See `formal/design.md`, "Bound and leastness hypotheses".
-/

mutual

def DataAgree (pol : Bool) : CompactTy → CompactTy → Bool
  | .mk _ r₁ v₁ f₁ _ _, .mk _ r₂ v₂ f₂ _ _ =>
    (match r₁, r₂ with
     | some (m₁, _), some (m₂, _) => DataAgreeKeys pol m₁ m₂ (m₁.map Prod.fst)
     | _, _ => true)
      && (match v₁, v₂ with
          | some m₁, some m₂ => DataAgreeKeys pol m₁ m₂ (m₁.map Prod.fst)
          | _, _ => true)
      && (match f₁, f₂ with
          | some (k₁, t₁), some (k₂, t₂) =>
            -- **At both polarities**, because the domain merges contravariantly at both:
            -- a positive merge meets the domains too, so the evidence that two `data`
            -- domains disagreed is erased either way.
            (if k₁ == KindMerge.data then equiv (opsDomain (!pol) t₁) (opsDomain (!pol) t₂)
              else true)
              -- Both orders, because the function case reads its hypothesis in
              -- both: a `data` slot needs the domain edge each way.
              && DataAgree (!pol) (opsDomain (!pol) t₁) (opsDomain (!pol) t₂)
              && DataAgree (!pol) (opsDomain (!pol) t₂) (opsDomain (!pol) t₁)
              && DataAgree pol (opsCodomain pol k₁ t₁) (opsCodomain pol k₂ t₂)
          | _, _ => true)
termination_by a b => (depth a + depth b, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left
       have := @mapDepth_lt_record
       have := @mapDepth_lt_variant
       first
         | exact Nat.add_lt_add mapDepth_lt_record mapDepth_lt_record
         | exact Nat.add_lt_add mapDepth_lt_variant mapDepth_lt_variant)
    | (apply Prod.Lex.left
       first
         | exact Nat.add_lt_add (depth_opsDomain_lt _) (depth_opsDomain_lt _)
         | (rw [Nat.add_comm]; exact Nat.add_lt_add (depth_opsDomain_lt _) (depth_opsDomain_lt _))
         | exact Nat.add_lt_add (depth_opsCodomain_lt _ _) (depth_opsCodomain_lt _ _))

/-- The condition on the payloads a pair of keyed slots share (worklist form, as
`wellFormedKeys`). A key only one side carries imposes nothing: the merge cannot move a
domain it did not combine. -/
def DataAgreeKeys (pol : Bool) (m₁ m₂ : List (FieldKey × CompactTy)) : List FieldKey → Bool
  | [] => true
  | k :: ks =>
    (match h₁ : m₁.lookup k, h₂ : m₂.lookup k with
     | some x, some y => DataAgree pol x y
     | _, _ => true)
      && DataAgreeKeys pol m₁ m₂ ks
termination_by ks => (mapDepth m₁ + mapDepth m₂, ks.length)
decreasing_by
  · exact worklist_lt (Nat.add_le_add (depth_le_mapDepth_of_lookup h₁)
      (depth_le_mapDepth_of_lookup h₂))
  · exact Prod.Lex.right _ (by simp)

end

/-- Pointwise reading of `DataAgreeKeys`, as `wfKeys_iff`. -/
theorem DataAgreeKeys_iff {pol : Bool} {m₁ m₂ : List (FieldKey × CompactTy)} {ks : List FieldKey} :
    DataAgreeKeys pol m₁ m₂ ks = true ↔
      ∀ k ∈ ks, ∀ x y, m₁.lookup k = some x → m₂.lookup k = some y →
        DataAgree pol x y = true := by
  induction ks with
  | nil => simp [DataAgreeKeys]
  | cons k ks ih =>
    rw [DataAgreeKeys, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hhead, htail⟩ k' hk'
      rcases List.mem_cons.mp hk' with h | h
      · subst h
        intro x y hx hy
        rw [hx, hy] at hhead
        exact hhead
      · exact htail k' h
    · intro h
      refine ⟨?_, fun k' hk' => h k' (by simp [hk'])⟩
      rcases hx : m₁.lookup k with _ | x
      · rfl
      · rcases hy : m₂.lookup k with _ | y
        · rfl
        · exact h k (by simp) x y hx hy

/-! ## The shapes of two related positions agree

`equiv` requires the same slot *presence* on both sides, and a merge leaves a slot absent only when
both operands do, so a slot the lower operand carries and the upper one lacks refutes `absorbedBy`
outright. The atom lists are the one slot that
compares by containment rather than presence. -/

theorem absorbedBy_atoms_sub {pol : Bool} {as bs : List Atom} {r v f c r' v' f' c'}
    (hle : absorbedBy pol (.mk as r v f c wd) (.mk bs r' v' f' c' wd')) : ∀ x ∈ as, x ∈ bs := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨hat, -⟩, -⟩, -⟩, -⟩, -⟩ := hle
  intro x hx
  have := (List.all_eq_true.mp hat) x (by simp [hx])
  simpa using this

theorem absorbedBy_record_absurd {pol : Bool} {as bs : List Atom}
    {mr : List (FieldKey × CompactTy) × List (List Predicate)}
    {v f c v' f' c'} (hle : absorbedBy pol (.mk as (some mr) v f c wd) (.mk bs none v' f' c' wd')) : False
      := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨-, hrec⟩, -⟩, -⟩, -⟩ := hle
  simp at hrec

theorem absorbedBy_variant_absurd {pol : Bool} {as bs : List Atom}
    {mv : List (FieldKey × CompactTy)}
    {r f c r' f' c'} (hle : absorbedBy pol (.mk as r (some mv) f c wd) (.mk bs r' none f' c' wd')) : False
      := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hvar⟩, -⟩, -⟩ := hle
  simp at hvar

theorem absorbedBy_fun_absurd {pol : Bool} {as bs : List Atom}
    {g : KindMerge × MergeTree (CompactTy × CompactTy)}
    {r v c r' v' c'} (hle : absorbedBy pol (.mk as r v (some g) c wd) (.mk bs r' v' none c' wd')) : False
      := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hfn⟩, -⟩ := hle
  simp at hfn

/-! ## Inverting `absorbedBy` on a keyed slot

A slot's merge is one of two keyed operations, and which one it is depends on the slot and the
polarity together: records intersect at a positive position and unite at a negative one, variants
the other way. The two inversions below are stated on the map operation rather than the slot, so
each slot's four cases are two
applications apiece. -/

/-- A united map is `equiv` to the upper operand only if the lower operand's keys
are all the upper's, with the shared payloads related. A key held by the lower
operand alone survives the union, and the upper operand has nothing to match it. -/
theorem le_of_unionMap {pol : Bool} {m₁ m₂ : List (FieldKey × CompactTy)}
    (h₁ : subtypeKeys (unionMap pol m₁ m₂) m₂ ((unionMap pol m₁ m₂).map Prod.fst) = true) :
    ∀ k v, m₁.lookup k = some v → ∃ w, m₂.lookup k = some w ∧ absorbedBy pol v w := by
  intro k v hv
  rcases hw : m₂.lookup k with _ | w
  · have hM : (unionMap pol m₁ m₂).lookup k = some v := by
      rw [unionMap_lookup, hv, hw]
    obtain ⟨x, y, -, hy, -⟩ := subtypeKeys_iff.mp h₁ k (mem_keys_of_lookup hM)
    rw [hw] at hy
    cases hy
  · have hM : (unionMap pol m₁ m₂).lookup k = some (merge pol v w) := by
      rw [unionMap_lookup, hv, hw]
    refine ⟨w, rfl, ?_⟩
    obtain ⟨x, y, hx, hy, heq⟩ := subtypeKeys_iff.mp h₁ k (mem_keys_of_lookup hM)
    rw [hM] at hx
    rw [hw] at hy
    cases hx
    cases hy
    exact heq

/-- An intersected map is `equiv` to the upper operand only if the upper operand's
keys are all the lower's, with the payloads related. The intersection drops a key
the lower operand lacks, and then the upper operand has a key it cannot match. -/
theorem le_of_intersectMap {pol : Bool} {m₁ m₂ : List (FieldKey × CompactTy)}
    (h₁ : subtypeKeys (intersectMap pol m₁ m₂) m₂ ((intersectMap pol m₁ m₂).map Prod.fst) = true)
    (h₂ : subtypeKeys m₂ (intersectMap pol m₁ m₂) (m₂.map Prod.fst) = true) :
    ∀ k w, m₂.lookup k = some w → ∃ v, m₁.lookup k = some v ∧ absorbedBy pol v w := by
  intro k w hw
  obtain ⟨x, y, -, hy, -⟩ := subtypeKeys_iff.mp h₂ k (mem_keys_of_lookup hw)
  rcases hv : m₁.lookup k with _ | v
  · rw [intersectMap_lookup, hv, hw] at hy
    simp at hy
  · refine ⟨v, rfl, ?_⟩
    have hM : (intersectMap pol m₁ m₂).lookup k = some (merge pol v w) := by
      rw [intersectMap_lookup, hv, hw]
    obtain ⟨x', y', hx', hy', heq⟩ := subtypeKeys_iff.mp h₁ k (mem_keys_of_lookup hM)
    rw [hM] at hx'
    rw [hw] at hy'
    cases hx'
    cases hy'
    exact heq

/-- The record slot's two `subtypeKeys` facts and its rows, with the merge's shape reduced. Records
intersect at a positive position and unite at a negative one — the opposite of the
variant slot, which is what makes their variance opposite. -/
theorem equiv_record_slot {pol : Bool} {m₁ m₂ : List (FieldKey × CompactTy)}
    {L₁ L₂ : List (List Predicate)} {ca cb : Option (List Predicate)}
    (hle : absorbedBy pol (.mk [] (some (m₁, L₁)) none none ca wda)
      (.mk [] (some (m₂, L₂)) none none cb wdb)) :
    (if pol then
      subtypeKeys (intersectMap pol m₁ m₂) m₂ ((intersectMap pol m₁ m₂).map Prod.fst) = true ∧
        subtypeKeys m₂ (intersectMap pol m₁ m₂) (m₂.map Prod.fst) = true
    else
      subtypeKeys (unionMap pol m₁ m₂) m₂ ((unionMap pol m₁ m₂).map Prod.fst) = true ∧
        subtypeKeys m₂ (unionMap pol m₁ m₂) (m₂.map Prod.fst) = true) ∧
      rowsEquiv (mergeRows pol
        (fun π => mapHasPath m₁ π &&
          mapHasPath (if pol then intersectMap pol m₁ m₂ else unionMap pol m₁ m₂) π)
        (fun π => mapHasPath m₂ π &&
          mapHasPath (if pol then intersectMap pol m₁ m₂ else unionMap pol m₁ m₂) π)
        L₁ L₂) L₂ = true := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨-, -⟩, ⟨hrec, -⟩⟩, -⟩, -⟩, -⟩ := hle
  cases pol
  · simp only [Bool.false_eq_true, if_false] at hrec ⊢
    rw [← unionMap] at hrec
    exact hrec
  · simpa only [if_true] using hrec

/-- The width the record slot carries, read off `absorbedBy`: merging the lower operand's width
into the upper one's leaves the upper one's. -/
theorem absorbedBy_width {pol : Bool} {as bs : List Atom} {r v f c r' v' f' c'}
    {wda wdb : Option TupleWidth}
    (hle : absorbedBy pol (.mk as r v f c wda) (.mk bs r' v' f' c' wdb)) :
    mergeWidth pol wda wdb = wdb := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨-, -⟩, ⟨-, hw⟩⟩, -⟩, -⟩, -⟩ := hle
  simpa using hw

/-- Two widths whose tuples relate by subtyping, lower first: the widths are equal when both are
closed, and the upper one is not closed when the lower one is open. The positions are the record
slot's question. -/
def WidthBelow : Option TupleWidth → Option TupleWidth → Prop
  | some (.exactly m), some (.exactly n) => m = n
  | some (.atLeast _ _), some (.exactly _) => False
  | _, _ => True

/-- A width absorbed into another sits below it at a positive position and above it at a negative
one: a positive merge joins two closed widths only when they are equal and never answers a closed
width for an open one, and a negative merge meets an open width with a closed one at the closed
one. -/
theorem widthBelow_of_absorbed (pol : Bool) {wda wdb : Option TupleWidth}
    (h : mergeWidth pol wda wdb = wdb) :
    if pol then WidthBelow wda wdb else WidthBelow wdb wda := by
  rcases wda with _ | (m | ⟨p, _ | c⟩ | _) <;> rcases wdb with _ | (n | ⟨q, _ | d⟩ | _) <;>
    cases pol <;>
    simp only [mergeWidth, TupleWidth.merge, Option.some.injEq, Bool.false_eq_true, if_true,
      if_false, WidthBelow] at h ⊢ <;>
    (repeat' split at h) <;> simp_all

/-- The variant slot's two `subtypeKeys` facts, with the merge's shape reduced. -/
theorem equiv_variant_slot {pol : Bool} {m₁ m₂ : List (FieldKey × CompactTy)}
    {ca cb : Option (List Predicate)}
    (hle : absorbedBy pol (.mk [] none (some m₁) none ca wda) (.mk [] none (some m₂) none cb wdb)) :
    (if pol then
      subtypeKeys (unionMap pol m₁ m₂) m₂ ((unionMap pol m₁ m₂).map Prod.fst) = true ∧
        subtypeKeys m₂ (unionMap pol m₁ m₂) (m₂.map Prod.fst) = true
    else
      subtypeKeys (intersectMap pol m₁ m₂) m₂ ((intersectMap pol m₁ m₂).map Prod.fst) = true ∧
        subtypeKeys m₂ (intersectMap pol m₁ m₂) (m₂.map Prod.fst) = true) := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hvar⟩, -⟩, -⟩ := hle
  cases pol
  · simpa only [Bool.false_eq_true, if_false] using hvar
  · simp only [if_true] at hvar
    rw [← unionMap] at hvar
    simpa using hvar

/-- Every entry of a related pair's right side resolves on the left, given
duplicate-free keys — which `wellFormed` supplies. -/
theorem KeyedRelation.mem {α β} {R : α → β → Prop} :
    ∀ {m : List (FieldKey × α)} {kvs : List (FieldKey × β)}, KeyedRelation R m kvs →
      nodupKeys (m.map Prod.fst) = true →
      ∀ e ∈ kvs, ∃ v, m.lookup e.1 = some v ∧ R v e.2
  | [], [], _, _, _, he => by simp at he
  | [], _ :: _, h, _, _, _ => by simp [KeyedRelation] at h
  | _ :: _, [], h, _, _, _ => by simp [KeyedRelation] at h
  | (k, v) :: m, (k', t) :: kvs, h, hnd, e, he => by
    obtain ⟨hk, hR, hrest⟩ := h
    subst hk
    simp only [List.map_cons, nodupKeys, Bool.and_eq_true] at hnd
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨v, by simp, hR⟩
    · obtain ⟨v', hv', hR'⟩ := KeyedRelation.mem hrest hnd.2 e he'
      have hne : e.1 ≠ k := by
        intro heq
        have hmem : k ∈ m.map Prod.fst := by
          rw [← heq, ← KeyedRelation.keys hrest]
          exact List.mem_map_of_mem he'
        simp [hmem] at hnd
      refine ⟨v', ?_, hR'⟩
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
      exact hv'

/-- Two variants from a per-tag statement: each tag the lower variant may produce is accepted by the
upper one, its payload below the upper one's. A variant is a leaf the theory reads nothing of. -/
theorem belowIn_variant_of_mem {T : Theory} {a b : List (FieldKey × Ty)}
    (h : ∀ e ∈ a, ∃ u, List.lookup e.1 b = some u ∧ BelowIn T e.2 u) :
    BelowIn T (.variant a) (.variant b) := by
  refine ⟨fun Δ m => .variant (fun k t0 hk => ?_) (fun k t0 t1 hk hl => ?_)
      (fun k t0 t1 hk hl => ?_),
    fun π p _ _ => ⟨fun e he => ?_, by simp [Ty.liftedRefinements, Predicate.allHold]⟩⟩
  · obtain ⟨u, hu, -⟩ := h (k, t0) hk
    simp [lookupBy_eq_lookup, hu]
  · obtain ⟨u, hu, hb⟩ := h (k, t0) hk
    rw [lookupBy_eq_lookup] at hl
    simp only at hu
    rw [hu] at hl
    cases hl
    exact hb.1 Δ none
  · obtain ⟨u, hu, hb⟩ := h (k, t0) hk
    rw [lookupBy_eq_lookup] at hl
    simp only at hu
    rw [hu] at hl
    cases hl
    exact (hb.2 []).within
  · simp only [Ty.leaves, List.mem_singleton] at he
    subst he
    trivial

/-- Looking a key up through an injective re-tagging of the key list. -/
theorem lookup_zip_map_key {α β γ} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (g : α → β) (hg : ∀ x y, g x = g y → x = y) :
    ∀ (ks : List α) (vs : List γ) (k : α),
      List.lookup (g k) ((ks.map g).zip vs) = List.lookup k (ks.zip vs)
  | [], vs, k => by simp
  | k' :: ks, [], k => by simp
  | k' :: ks, v :: vs, k => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases hk : k = k'
    · subst hk
      simp
    · rw [beq_eq_false_iff_ne.mpr hk, beq_eq_false_iff_ne.mpr (fun h => hk (hg _ _ h))]
      exact lookup_zip_map_key g hg ks vs k

/-- A dense index map's positions, read back: its payloads are the map's, by index. -/
theorem byIndex_get {n : Nat} {kvs : List (Nat × Ty)} {us : List Ty}
    (h : byIndex n kvs = some us) :
    us.length = n ∧ ∀ (i : Nat) (y : Ty), i < n → us[i]? = some y → List.lookup i kvs = some y := by
  rw [byIndex] at h
  obtain ⟨hlen, hget⟩ := mapM_some_get h
  refine ⟨by simpa using hlen, fun i y hi hy => ?_⟩
  exact hget i i y (by simp [hi]) hy

/-- Positions related at every path relate the tuples listing them: position `𝑗` of the tuple at `π`
is read at the point reread through the position's telescope (`holdsAtSeq_cons`), and the
positions' relation holds at every point. -/
theorem holdsAtSeq_of_positions {T : Theory} : {um us : List Ty} → us.length ≤ um.length →
    (∀ (j : Nat) (x y : Ty), um[j]? = some x → us[j]? = some y → ∀ π, T.WithinAt π x y) →
    ∀ (π : Path) (p : T.Point), HoldsAt T p π (.tuple um) → HoldsAt T p π (.tuple us)
  | um, us, hlen, hpos, π, p, h => by
    suffices key : ∀ (um us : List Ty), us.length ≤ um.length →
        (∀ (j : Nat) (x y : Ty), um[j]? = some x → us[j]? = some y → ∀ π, T.WithinAt π x y) →
        ∀ (i : Nat), HoldsAtSeq T p π i um → HoldsAtSeq T p π i us from
      key um us hlen hpos 0 h
    intro um us
    induction us generalizing um with
    | nil => intro _ _ i _; simp [HoldsAtSeq, Ty.leavesSeq, Ty.liftedRefinementsSeq,
        Predicate.allHold]
    | cons y us ih =>
      intro hlen hpos i h
      rcases um with _ | ⟨x, um⟩
      · simp at hlen
      rw [holdsAtSeq_cons] at h ⊢
      have hw := hpos 0 x y rfl rfl (π ++ [.idx i]) _ h.1.1 h.1.2
      exact ⟨hw, ih um (by simpa using hlen)
        (fun j x' y' hx hy => hpos (j + 1) x' y' hx hy) (i + 1) h.2⟩

/-- Two tuples, each closed or open, related position by position: the widths relate
(`WidthBelow`) and the lower one lists every position the upper one does. -/
theorem belowBy_tuples {S : Ty → Ty → Prop} (hS : ProductRel S) {T : Theory}
    {wm ws : Option TupleWidth} {nm ns : Nat} {um us : List Ty}
    {tm tsub : Ty} (hm : TupleOf wm nm um tm) (hs : TupleOf ws ns us tsub)
    (hlm : um.length = nm) (hls : us.length = ns) (hwidth : WidthBelow wm ws)
    (hlen : us.length ≤ um.length)
    (hpos : ∀ (i : Nat) (x y : Ty), um[i]? = some x → us[i]? = some y → BelowBy S T x y) :
    BelowBy S T tm tsub ∧ tm.isRefined = false ∧ tsub.isRefined = false := by
  have hsb : ∀ (i : Nat) t0 t1, um[i]? = some t0 → us[i]? = some t1 → S t0 t1 :=
    fun i t0 t1 h0 h1 => (hpos i t0 t1 h0 h1).1
  have hwithin : ∀ π, T.WithinAt π (.tuple um) (.tuple us) := fun π p hl hr =>
    holdsAtSeq_of_positions hlen (fun j x y hx hy => (hpos j x y hx hy).2) π p ⟨hl, hr⟩
  -- An open tuple reads its positions as a closed one does.
  have hopen : ∀ (xs : List Ty) (π : Path),
      (Ty.openTuple xs).leaves π = (Ty.tuple xs).leaves π ∧
        (Ty.openTuple xs).liftedRefinements π = (Ty.tuple xs).liftedRefinements π :=
    fun xs π => ⟨by simp [Ty.leaves], by simp [Ty.liftedRefinements]⟩
  have hw : ∀ (x y : Ty), (∀ π, x.leaves π = (Ty.tuple um).leaves π ∧
      x.liftedRefinements π = (Ty.tuple um).liftedRefinements π) →
      (∀ π, y.leaves π = (Ty.tuple us).leaves π ∧
        y.liftedRefinements π = (Ty.tuple us).liftedRefinements π) →
      ∀ π, T.WithinAt π x y := by
    intro x y hx hy π p hl hr
    rw [(hx π).1] at hl
    rw [(hx π).2] at hr
    rw [(hy π).1, (hy π).2]
    exact hwithin π p hl hr
  rcases hm with ⟨rfl, rfl⟩ | ⟨c, rfl, rfl⟩ <;> rcases hs with ⟨rfl, rfl⟩ | ⟨d, rfl, rfl⟩
  · simp only [WidthBelow] at hwidth
    exact ⟨⟨hS.tuple (by omega) hsb, hwithin⟩, rfl, rfl⟩
  · exact ⟨⟨hS.tupleOpen hlen hsb,
      hw _ _ (fun π => ⟨rfl, rfl⟩) (fun π => hopen us π)⟩, rfl, rfl⟩
  · simp [WidthBelow] at hwidth
  · exact ⟨⟨hS.openTuple hlen hsb,
      hw _ _ (fun π => hopen um π) (fun π => hopen us π)⟩, rfl, rfl⟩

theorem Ty.mem_leavesFields {π : Path} {e : Path × Ty} : {fs : List (String × Ty)} →
    (e ∈ Ty.leavesFields π fs ↔ ∃ n t, (n, t) ∈ fs ∧ e ∈ t.leaves (π ++ [.name n]))
  | [] => by simp [Ty.leavesFields]
  | (n, t) :: fs => by
    simp only [Ty.leavesFields, List.mem_append, Ty.mem_leavesFields (fs := fs), List.mem_cons]
    constructor
    · rintro (h | ⟨n', t', hm, he⟩)
      · exact ⟨n, t, .inl rfl, h⟩
      · exact ⟨n', t', .inr hm, he⟩
    · rintro ⟨n', t', hm | hm, he⟩
      · cases hm
        exact .inl he
      · exact .inr ⟨n', t', hm, he⟩

theorem Ty.mem_liftedRefinementsFields {π : Path} {q : Predicate} : {fs : List (String × Ty)} →
    (q ∈ Ty.liftedRefinementsFields π fs ↔
      ∃ n t, (n, t) ∈ fs ∧ q ∈ t.liftedRefinements (π ++ [.name n]))
  | [] => by simp [Ty.liftedRefinementsFields]
  | (n, t) :: fs => by
    simp only [Ty.liftedRefinementsFields, List.mem_append,
      Ty.mem_liftedRefinementsFields (fs := fs), List.mem_cons]
    constructor
    · rintro (h | ⟨n', t', hm, he⟩)
      · exact ⟨n, t, .inl rfl, h⟩
      · exact ⟨n', t', .inr hm, he⟩
    · rintro ⟨n', t', hm | hm, he⟩
      · cases hm
        exact .inl he
      · exact .inr ⟨n', t', hm, he⟩

/-- Two records from a per-field statement: each field the upper record has is one of the lower's,
its type below the upper one's. -/
theorem belowBy_record_of_mem {S : Ty → Ty → Prop} (hS : ProductRel S) {T : Theory}
    {a b : List (String × Ty)}
    (h : ∀ e ∈ b, ∃ u, List.lookup e.1 a = some u ∧ BelowBy S T u e.2) :
    BelowBy S T (.record a) (.record b) := by
  have hl : ∀ n t1, (n, t1) ∈ b → ∃ u, lookupBy a n = some u ∧ BelowBy S T u t1 := by
    intro n t1 hm
    obtain ⟨u, hu, hb⟩ := h (n, t1) hm
    exact ⟨u, by rw [lookupBy_eq_lookup]; exact hu, hb⟩
  refine ⟨hS.record (fun n t1 hm => ?_) (fun n t0 t1 hm h0 => ?_), fun π => ?_⟩
  · obtain ⟨u, hu, -⟩ := hl n t1 hm
    simp [hu]
  · obtain ⟨u, hu, hb⟩ := hl n t1 hm
    rw [hu] at h0
    cases h0
    exact hb.1
  · apply Theory.withinAt_of_parts
    intro e he
    have hpart : ∀ n t1, (n, t1) ∈ b → ∃ u, BelowBy S T u t1 ∧
        (∀ e' ∈ u.leaves (π ++ [.name n]), e' ∈ (Ty.record a).leaves π) ∧
        (∀ q ∈ u.liftedRefinements (π ++ [.name n]), q ∈ (Ty.record a).liftedRefinements π) := by
      intro n t1 hm
      obtain ⟨u, hu, hb⟩ := hl n t1 hm
      have hmem := lookupBy_mem hu
      refine ⟨u, hb, fun e' he' => ?_, fun q hq => ?_⟩
      · simp only [Ty.leaves]
        exact Ty.mem_leavesFields.mpr ⟨n, u, hmem, he'⟩
      · simp only [Ty.liftedRefinements]
        exact Ty.mem_liftedRefinementsFields.mpr ⟨n, u, hmem, hq⟩
    rcases e with e | q
    · simp only [Ty.leaves] at he
      obtain ⟨n, t1, hm, het⟩ := Ty.mem_leavesFields.mp he
      obtain ⟨u, hb, hl', hq'⟩ := hpart n t1 hm
      exact ⟨_, u, t1, hl', hq', hb.2 _, het⟩
    · simp only [Ty.liftedRefinements] at he
      obtain ⟨n, t1, hm, hqt⟩ := Ty.mem_liftedRefinementsFields.mp he
      obtain ⟨u, hb, hl', hq'⟩ := hpart n t1 hm
      exact ⟨_, u, t1, hl', hq', hb.2 _, hqt⟩

/-- A list of duplicate-free keys is no longer than one containing all of them. -/
theorem nodupKeys_length_le : ∀ {a b : List FieldKey}, nodupKeys a = true →
    (∀ x ∈ a, x ∈ b) → a.length ≤ b.length
  | [], _, _, _ => by simp
  | x :: as, b, hnd, hsub => by
    simp only [nodupKeys, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hnd
    have hxb : x ∈ b := hsub x (by simp)
    have hsub' : ∀ y ∈ as, y ∈ b.erase x := by
      intro y hy
      have hne : y ≠ x := by
        intro heq
        subst heq
        simp [hy] at hnd
      exact (List.mem_erase_of_ne hne).mpr (hsub y (by simp [hy]))
    have hle := nodupKeys_length_le hnd.2 hsub'
    rw [List.length_erase_of_mem hxb] at hle
    have hpos : 0 < b.length := List.length_pos_of_mem hxb
    simp only [List.length_cons]
    omega

/-- Re-tagging a key list distributes over the zip. -/
theorem zip_map_left {α β γ} (g : α → β) :
    ∀ (ks : List α) (vs : List γ),
      (ks.map g).zip vs = (ks.zip vs).map (fun kv => (g kv.1, kv.2))
  | [], vs => by simp
  | k :: ks, [] => by simp
  | k :: ks, v :: vs => by simpa using zip_map_left g ks vs

/-- An index key is not a name key. -/
theorem idx_ne_name {k : FieldKey} {idxs : List Nat} {names : List String}
    (hi : k ∈ idxs.map FieldKey.idx) (hn : k ∈ names.map FieldKey.name) : False := by
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hi
  obtain ⟨s, -, hs⟩ := List.mem_map.mp hn
  cases hs

/-- A non-empty contained map shares a key, so key lists that cannot share one
refute the containment. Two record slots related by `absorbedBy` therefore materialize at
the same shape: a map of names shares no key with a map of indices. -/
theorem keys_disjoint_absurd {ms ss : List (FieldKey × CompactTy)}
    (hsub : ∀ k ∈ ss.map Prod.fst, k ∈ ms.map Prod.fst) (hne : ss ≠ [])
    (hdisj : ∀ k, k ∈ ms.map Prod.fst → k ∈ ss.map Prod.fst → False) : False := by
  rcases ss with _ | ⟨⟨k, w⟩, rest⟩
  · exact hne rfl
  · have hk : k ∈ ((k, w) :: rest).map Prod.fst := by simp
    exact hdisj k (hsub k hk) hk

/-- The record slot's comparison, stated once for both polarities: the contained
map's materialization is the right-hand side, because a record with more fields is the subtype and a
merge narrows the field set toward whichever operand `absorbedBy` puts
above. `R` is materialization and `Q` is the payload relation. -/
theorem belowBy_record_shapes {S : Ty → Ty → Prop} (hS : ProductRel S) {T : Theory}
    {R : CompactTy → Ty → Prop}
    {Q : CompactTy → CompactTy → Prop}
    {ms ss : List (FieldKey × CompactTy)} {wm ws : Option TupleWidth} {tsm tss : List Ty}
    {tm tsub : Ty}
    (hnds : nodupKeys (ss.map Prod.fst) = true)
    (hrelm : KeyedRelation R ms ((ms.map Prod.fst).zip tsm))
    (hrels : KeyedRelation R ss ((ss.map Prod.fst).zip tss))
    (hnes : ss ≠ [])
    (hsub : ∀ k w, ss.lookup k = some w → ∃ v, ms.lookup k = some v ∧ Q v w)
    (hstep : ∀ k v w tv tw, ms.lookup k = some v → ss.lookup k = some w → Q v w →
      R v tv → R w tw → BelowBy S T tv tw)
    (hwidth : WidthBelow wm ws)
    (hm : (∃ idxs us, indexKeys ms = some idxs ∧ byIndex ms.length (idxs.zip tsm) = some us ∧
            TupleOf wm ms.length us tm) ∨
          (∃ names, nameKeys ms = some names ∧ tm = .record (names.zip tsm)))
    (hs : (∃ idxs us, indexKeys ss = some idxs ∧ byIndex ss.length (idxs.zip tss) = some us ∧
            TupleOf ws ss.length us tsub) ∨
          (∃ names, nameKeys ss = some names ∧ tsub = .record (names.zip tss))) :
    BelowBy S T tm tsub ∧ tm.isRefined = false ∧ tsub.isRefined = false := by
  have hkeys : ∀ k ∈ ss.map Prod.fst, k ∈ ms.map Prod.fst := by
    intro k hk
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (lookup_of_mem_keys hk)
    obtain ⟨v, hv, -⟩ := hsub k w hw
    exact mem_keys_of_lookup hv
  rcases hm with ⟨idxs₁, u₁, hi₁, hb₁, hof₁⟩ | ⟨names₁, hn₁, rfl⟩ <;>
    rcases hs with ⟨idxs₂, u₂, hi₂, hb₂, hof₂⟩ | ⟨names₂, hn₂, rfl⟩
  · -- Both index-keyed: tuples, compared width and position by position.
    obtain ⟨hlen₁, hget₁⟩ := byIndex_get hb₁
    obtain ⟨hlen₂, hget₂⟩ := byIndex_get hb₂
    have hlen : u₂.length ≤ u₁.length := by
      have hkl := nodupKeys_length_le hnds hkeys
      simp only [List.length_map] at hkl
      omega
    refine belowBy_tuples hS hof₁ hof₂ hlen₁ hlen₂ hwidth hlen fun i x y hx hy => ?_
    have hinj : ∀ a b : Nat, FieldKey.idx a = FieldKey.idx b → a = b := by
      intro a b h
      cases h
      rfl
    have hix : i < u₁.length := by
      rcases Nat.lt_or_ge i u₁.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hx
        cases hx
    have hiy : i < u₂.length := by
      rcases Nat.lt_or_ge i u₂.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hy
        cases hy
    have hkss : ((ss.map Prod.fst).zip tss).lookup (FieldKey.idx i) = some y := by
      rw [indexKeys_keys hi₂, lookup_zip_map_key FieldKey.idx hinj]
      exact hget₂ i y (by omega) hy
    have hkms : ((ms.map Prod.fst).zip tsm).lookup (FieldKey.idx i) = some x := by
      rw [indexKeys_keys hi₁, lookup_zip_map_key FieldKey.idx hinj]
      exact hget₁ i x (by omega) hx
    obtain ⟨w, hw, hRw⟩ := hrels.lookup' hkss
    obtain ⟨v, hv, hQ⟩ := hsub _ w hw
    obtain ⟨u, hu, hRv⟩ := hrelm.lookup hv
    rw [hkms] at hu
    simp only [Option.some.injEq] at hu
    subst hu
    exact hstep _ v w x y hv hw hQ hRv hRw
  · exact absurd (keys_disjoint_absurd hkeys hnes fun k hk₁ hk₂ =>
      idx_ne_name (indexKeys_keys hi₁ ▸ hk₁) (nameKeys_keys hn₂ ▸ hk₂)) not_false
  · exact absurd (keys_disjoint_absurd hkeys hnes fun k hk₁ hk₂ =>
      idx_ne_name (indexKeys_keys hi₂ ▸ hk₂) (nameKeys_keys hn₁ ▸ hk₁)) not_false
  · -- Both name-keyed: records, compared field by field.
    refine ⟨?_, by simp [Ty.isRefined], by simp [Ty.isRefined]⟩
    refine belowBy_record_of_mem hS fun e he => ?_
    have hmem : (FieldKey.name e.1, e.2) ∈ (ss.map Prod.fst).zip tss := by
      rw [nameKeys_keys hn₂, zip_map_left]
      exact List.mem_map_of_mem he
    obtain ⟨w, hw, hRw⟩ := hrels.mem hnds _ hmem
    obtain ⟨v, hv, hQ⟩ := hsub _ w hw
    obtain ⟨u, hu, hRv⟩ := hrelm.lookup hv
    refine ⟨u, ?_, hstep _ v w u e.2 hv hw hQ hRv hRw⟩
    rw [nameKeys_keys hn₁] at hu
    rw [lookup_zip_map_key FieldKey.name (fun _ _ h => by cases h; rfl)] at hu
    exact hu

/-- The record case of `CoalesceMonotoneAt`. A record's fields are covariant and its field set
contravariant, and the merge intersects the set at a positive position and unites it at a negative
one, so in both the contained map's materialization is the right-hand side. The rows ride the same
edge: the lower side's rows entail the upper side's (`equiv_record_slot`), and the upper side reads
through fewer paths, so the lower side's refinements give the upper side's
(`rowsRefinements_of_rowsRefinements`). -/
theorem coalesce_monotone_record_by {S : Ty → Ty → Prop} (hS : ProductRel S)
    (hpath : ∀ {x y : Ty}, S x y → ∀ σ, y.hasPath σ = true → x.hasPath σ = true)
    (T : Theory) (pol : Bool) {m₁ m₂ : List (FieldKey × CompactTy)}
    {L₁ L₂ : List (List Predicate)} {ca cb : Option (List Predicate)} {ta tb : Ty}
    (hwa : wellFormed (.mk [] (some (m₁, L₁)) none none ca wda) = true)
    (hwb : wellFormed (.mk [] (some (m₂, L₂)) none none cb wdb) = true)
    (ih : ∀ k v w tv tw, m₁.lookup k = some v → m₂.lookup k = some w → absorbedBy pol v w →
      coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) → BoundedBy S T pol tv tw)
    (hle : absorbedBy pol (.mk [] (some (m₁, L₁)) none none ca wda)
      (.mk [] (some (m₂, L₂)) none none cb wdb))
    (ha : coalesce pol (.mk [] (some (m₁, L₁)) none none ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] (some (m₂, L₂)) none none cb wdb) = .ok (some tb)) :
    BoundedBy S T pol ta tb := by
  obtain ⟨hne₁, ts₁, base₁, rfl, hrel₁, hshape₁⟩ := coalesce_record_ok pol ha
  obtain ⟨hne₂, ts₂, base₂, rfl, hrel₂, hshape₂⟩ := coalesce_record_ok pol hb
  rw [wellFormed.eq_def] at hwa hwb
  simp only [Bool.and_eq_true] at hwa hwb
  have hnd₁ : nodupKeys (m₁.map Prod.fst) = true := hwa.1.1.1.1.2
  have hnd₂ : nodupKeys (m₂.map Prod.fst) = true := hwb.1.1.1.1.2
  have hL₁ : L₁ ≠ [] := by
    intro h
    have := hwa.1.1.1.2
    simp [h] at this
  have hL₂ : L₂ ≠ [] := by
    intro h
    have := hwb.1.1.1.2
    simp [h] at this
  -- A position with no atoms is off the `Int` chain, so `equiv` compares its slots
  -- propositionally, and the merge widens neither side.
  have hrefinements : refinementsEquiv false (mergeSlot pol true none ca true none cb) cb = true := by
    rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
    simp only [Bool.and_eq_true] at hle
    simpa [chainBesideOther, chainRank, widestRank, namesShape] using hle.2
  have hwidth := widthBelow_of_absorbed pol (absorbedBy_width hle)
  obtain ⟨hkeys, hrows⟩ := equiv_record_slot hle
  rcases ca with _ | p
  · exact absurd hwa.2 (by simp)
  rcases cb with _ | q
  · exact absurd hwb.2 (by simp)
  -- The rows and the refinement slot ride one layer on the bare product.
  have hlayer : ∀ (L : List (List Predicate)) (base : Ty) (c : List Predicate),
      base.isRefined = false →
      attachRefinements (withRows L base) (some c) =
        attachRefinements base
          (some (rowsRefinements base.hasPath (base.liftedRefinements [] ++ base.leafBounds) L
            ++ c))
    := fun L base c hnr => by
      rw [withRows, attachRefinements_attachRefinements hnr]
      rfl
  cases pol
  · obtain ⟨hsc, hnr₂, hnr₁⟩ :=
      belowBy_record_shapes hS (T := T) (R := fun v t => coalesce false v = .ok (some t))
        (Q := fun a b => absorbedBy false b a) hnd₁ hrel₂ hrel₁ hne₁
        (fun k w hw => le_of_unionMap hkeys.1 k w hw)
        (fun k v w tv tw hv hw hQ hRv hRw => by
          simpa [BoundedBy] using ih k w v tw tv hw hv hQ hRw hRv)
        (by simpa using hwidth) hshape₂ hshape₁
    -- A negative merge pairs the rows, so the upper side's rows hold wherever the pairs do. The
    -- merged tree holds the lower side's, so restricting its rows keeps them whole.
    have hreads : ∀ r ∈ L₁, ∀ q ∈ r, q.readsOnly (fun π => mapHasPath m₁ π &&
        mapHasPath (if false = true then intersectMap false m₁ m₂ else unionMap false m₁ m₂) π)
          = true := by
      have hgrow := hasPath_of_recordMap (recordMap_merge_some false
        (x := .mk [] (some (m₁, L₁)) none none (some p) wda)
        (y := .mk [] (some (m₂, L₂)) none none (some q) wdb) rfl rfl)
      have hown := hwa.1.1.1.2.2
      simp only [List.all_eq_true] at hown
      intro r hr c hc
      refine Predicate.readsOnly_mono (fun π hπ => ?_) (hown r hr c hc)
      rw [hπ, Bool.true_and, ← congrFun hgrow π]
      exact hasPath_merge_false_left _ _ π (by rw [hasPath_record]; exact hπ)
    have hLL : ∀ w, rowsHold w L₂ = true → rowsHold w L₁ = true := by
      intro w h
      have hpair := rowsHold_of_rowsEntail (rowsEquiv_symm hrows |> fun h => by
        simp only [rowsEquiv, Bool.and_eq_true] at h; exact h.1) h
      simp only [mergeRows, Bool.false_eq_true, if_false, rowsHold_conjProd,
        Bool.and_eq_true] at hpair
      have hself := rowsEquiv_restrictRows_self hreads
      simp only [rowsEquiv, Bool.and_eq_true] at hself
      exact rowsHold_of_rowsEntail hself.1 hpair.1
    show BelowBy S T _ _
    rw [hlayer _ _ _ hnr₂, hlayer _ _ _ hnr₁]
    refine BelowBy.attach hS hnr₂ hnr₁ hsc fun π pt hleaf hlift hP => ?_
    simp only [Option.getD_some, Predicate.allHold_append, Bool.and_eq_true] at hP ⊢
    exact ⟨rowsRefinements_of_rowsRefinements (hpath hsc.1) hL₂ hLL
        (allHold_description hleaf hlift) hP.1,
      CoherentEntails_of_absorbed_false hrefinements _ (T.atom_coherent pt π) hP.2⟩
  · obtain ⟨hsc, hnr₁, hnr₂⟩ :=
      belowBy_record_shapes hS (T := T) (R := fun v t => coalesce true v = .ok (some t))
        (Q := absorbedBy true) hnd₂ hrel₁ hrel₂ hne₂
        (fun k w hw => le_of_intersectMap hkeys.1 hkeys.2 k w hw)
        (fun k v w tv tw hv hw hQ hRv hRw => by
          simpa [BoundedBy] using ih k v w tv tw hv hw hQ hRv hRw)
        (by simpa using hwidth) hshape₁ hshape₂
    -- A positive merge appends the rows restricted, which only forgets, so each of the lower side's
    -- rows holds one of the upper's.
    have hLL : ∀ w, rowsHold w L₁ = true → rowsHold w L₂ = true := by
      intro w h
      simp only [rowsEquiv, Bool.and_eq_true, mergeRows, if_true, rowsEntail_append_left] at hrows
      exact rowsHold_of_rowsEntail hrows.1.1 (rowsHold_restrictRows_of_rowsHold h)
    show BelowBy S T _ _
    rw [hlayer _ _ _ hnr₁, hlayer _ _ _ hnr₂]
    refine BelowBy.attach hS hnr₁ hnr₂ hsc fun π pt hleaf hlift hP => ?_
    simp only [Option.getD_some, Predicate.allHold_append, Bool.and_eq_true] at hP ⊢
    exact ⟨rowsRefinements_of_rowsRefinements (hpath hsc.1) hL₁ hLL
        (allHold_description hleaf hlift) hP.1,
      CoherentEntails_of_absorbed_true hrefinements _ (T.atom_coherent pt π) hP.2⟩

theorem coalesce_monotone_record (T : Theory) (pol : Bool) {m₁ m₂ : List (FieldKey × CompactTy)}
    {L₁ L₂ : List (List Predicate)} {ca cb : Option (List Predicate)} {ta tb : Ty}
    (hwa : wellFormed (.mk [] (some (m₁, L₁)) none none ca wda) = true)
    (hwb : wellFormed (.mk [] (some (m₂, L₂)) none none cb wdb) = true)
    (ih : ∀ k v w tv tw, m₁.lookup k = some v → m₂.lookup k = some w → absorbedBy pol v w →
      coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) → Bounded T pol tv tw)
    (hle : absorbedBy pol (.mk [] (some (m₁, L₁)) none none ca wda)
      (.mk [] (some (m₂, L₂)) none none cb wdb))
    (ha : coalesce pol (.mk [] (some (m₁, L₁)) none none ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] (some (m₂, L₂)) none none cb wdb) = .ok (some tb)) :
    Bounded T pol ta tb :=
  coalesce_monotone_record_by (structurallyBelow_productRel T)
    (fun h => Ty.hasPath_of_structurallyBelow (h [] none)) T pol
    hwa hwb ih hle ha hb

/-- The variant case of `CoalesceMonotoneAt`, taking the payloads' monotonicity as `ih`. A
variant's tags run with the subtyping edge — a subtype may produce fewer of them — and the merge
unites them at a positive position and intersects them at a negative one, so in both the smaller tag
set is the subtype and the comparison is read with
one orientation twice. -/
theorem coalesce_monotone_variant (T : Theory) (pol : Bool) {m₁ m₂ : List (FieldKey × CompactTy)}
    {ca cb : Option (List Predicate)} {ta tb : Ty}
    (hwa : wellFormed (.mk [] none (some m₁) none ca wda) = true)
    (hwb : wellFormed (.mk [] none (some m₂) none cb wdb) = true)
    (ih : ∀ k v w tv tw, m₁.lookup k = some v → m₂.lookup k = some w → absorbedBy pol v w →
      coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) → Bounded T pol tv tw)
    (hle : absorbedBy pol (.mk [] none (some m₁) none ca wda) (.mk [] none (some m₂) none cb wdb))
    (ha : coalesce pol (.mk [] none (some m₁) none ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] none (some m₂) none cb wdb) = .ok (some tb)) :
    Bounded T pol ta tb := by
  obtain ⟨kvs₁, rfl, hrel₁⟩ := coalesce_variant_ok pol ha
  obtain ⟨kvs₂, rfl, hrel₂⟩ := coalesce_variant_ok pol hb
  rw [wellFormed.eq_def] at hwa hwb
  simp only [Bool.and_eq_true] at hwa hwb
  have hnd₁ : nodupKeys (m₁.map Prod.fst) = true := hwa.1.1.2.2
  have hnd₂ : nodupKeys (m₂.map Prod.fst) = true := hwb.1.1.2.2
  -- A position with no atoms is off the `Int` chain, so `equiv` compares its slots
  -- propositionally, and the merge widens neither side.
  have hrefinements : refinementsEquiv false (mergeSlot pol true none ca true none cb) cb = true := by
    rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
    simp only [Bool.and_eq_true] at hle
    simpa [chainBesideOther, chainRank, widestRank, namesShape] using hle.2
  have hnr : ∀ kvs : List (FieldKey × Ty), (Ty.variant kvs).isRefined = false := by
    intro kvs
    simp [Ty.isRefined]
  rcases ca with _ | p
  · exact absurd hwa.2 (by simp)
  rcases cb with _ | q
  · exact absurd hwb.2 (by simp)
  cases pol
  · -- Negative: the tags intersect, so `m₂`'s entries drive the comparison.
    show BelowIn T _ _
    refine BelowIn.attach (hnr _) (hnr _) ?_ fun π pt _ _ hq =>
      CoherentEntails_of_absorbed_false hrefinements _ (T.atom_coherent pt π) hq
    refine belowIn_variant_of_mem fun e he => ?_
    obtain ⟨w, hw, hcw⟩ := hrel₂.mem hnd₂ e he
    obtain ⟨v, hv, hlevw⟩ := le_of_intersectMap (equiv_variant_slot hle).1
      (equiv_variant_slot hle).2 e.1 w hw
    obtain ⟨u, hu, hcv⟩ := hrel₁.lookup hv
    exact ⟨u, hu, by simpa [Bounded] using ih e.1 v w u e.2 hv hw hlevw hcv hcw⟩
  · -- Positive: the tags union, so `m₁`'s entries drive it.
    show BelowIn T _ _
    refine BelowIn.attach (hnr _) (hnr _) ?_ fun π pt _ _ hp =>
      CoherentEntails_of_absorbed_true hrefinements _ (T.atom_coherent pt π) hp
    refine belowIn_variant_of_mem fun e he => ?_
    obtain ⟨v, hv, hcv⟩ := hrel₁.mem hnd₁ e he
    obtain ⟨w, hw, hlevw⟩ := le_of_unionMap (equiv_variant_slot hle).1 e.1 v hv
    obtain ⟨u, hu, hcw⟩ := hrel₂.lookup hw
    exact ⟨u, hu, by simpa [Bounded] using ih e.1 v w e.2 u hv hw hlevw hcv hcw⟩

/-- `Bounded` in the free theory is the checker's verdict, which `CoalesceMonotoneAt` reads. -/
theorem subtypeCheck_of_bounded {pol : Bool} {ta tb : Ty} (h : Bounded Theory.free pol ta tb) :
    (if pol then subtypeCheck freeAsk [] ta tb else subtypeCheck freeAsk [] tb ta) = true := by
  cases pol
  · exact subtypeCheck_of_subtyping freeAsk_decides (BelowIn.subtyping (by simpa [Bounded] using h))
  · exact subtypeCheck_of_subtyping freeAsk_decides (BelowIn.subtyping (by simpa [Bounded] using h))

/-- An atom materializes to a leaf: never a refinement, and at or below itself. -/
theorem atomTy_leaf (α : Atom) :
    (atomTy α).isRefined = false ∧ LeafLe (atomTy α) (atomTy α) := by
  cases α <;> exact ⟨rfl, Or.inl rfl⟩

/-- An atom's type is one leaf, at the path it sits at. -/
theorem atomTy_leaves (α : Atom) (π : Path) : (atomTy α).leaves π = [(π, atomTy α)] := by
  cases α <;> rfl

/-- A singleton `atomShapes` names one of the position's atoms, and every atom there is related to
it in the polarity's direction: equal, or a chain atom that `absorbUIntRanges` dropped beside the
chain's extreme. -/
theorem atomShapes_singleton {pol : Bool} {as : List Atom} {t : Ty}
    (h : atomShapes pol as = [t]) :
    (∃ α ∈ as, atomTy α = t) ∧ ∀ α ∈ as,
      if pol then LeafLe (atomTy α) t else LeafLe t (atomTy α) := by
  unfold atomShapes at h
  have ht : t ∈ (as.map atomTy).eraseDups :=
    mem_of_mem_absorbUIntRanges (pol := pol) (by rw [h]; simp)
  refine ⟨List.mem_map.mp (List.mem_eraseDups.mp ht), fun α hα => ?_⟩
  have hx : atomTy α ∈ (as.map atomTy).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_map_of_mem hα)
  generalize (as.map atomTy).eraseDups = L at h hx ht
  generalize atomTy α = x at hx
  have hkept : ∀ y ∈ absorbUIntRanges pol L, y = t := fun y hy => by
    rw [h] at hy
    simpa using hy
  cases hxc : inIntChain x
  · obtain rfl := hkept x (List.mem_filter.mpr ⟨hx, by simp [hxc]⟩)
    split <;> exact Or.inl rfl
  · obtain ⟨m, hm, -, hmax⟩ := exists_intChain_extreme pol hx hxc
    obtain rfl := hkept m (mem_absorbUIntRanges_of_extreme hm hmax)
    have hrel := hmax x hx hxc
    cases pol <;> simp only [intChainToward, Bool.false_eq_true, ↓reduceIte] at hrel ⊢ <;>
      exact Or.inr hrel

/-- Two atoms related both ways are one atom: the only edges between distinct atoms are a range
below a wider range and a range below `Int`, and neither has a converse. -/
theorem atomTy_antisymm (α β : Atom)
    (h1 : LeafLe (atomTy α) (atomTy β)) (h2 : LeafLe (atomTy β) (atomTy α)) :
    atomTy α = atomTy β := by
  rcases h1 with h1 | h1
  · exact h1
  rcases h2 with h2 | h2
  · exact h2.symm
  rcases α with (b | n | s | _) <;> rcases β with (b' | n' | s' | _) <;> (try cases b) <;>
    (try cases b') <;> simp_all [atomTy, intChainLe] <;> omega

/-- An atom is on the `Int` chain exactly when its type is `Int` or a range. -/
theorem inIntChain_atomTy (α : Atom) : inIntChain (atomTy α) = α.chainRank.isSome := by
  rcases α with (b | n | s | _) <;> (try cases b) <;> rfl

/-- Two related atoms are both on the `Int` chain or both off it. -/
theorem chainRank_isSome_of_rel {x y : Atom} (h : LeafLe (atomTy x) (atomTy y)) :
    x.chainRank.isSome = y.chainRank.isSome := by
  rw [← inIntChain_atomTy, ← inIntChain_atomTy]
  rcases h with h | h
  · rw [h]
  rcases x with (b | n | s | _) <;> rcases y with (b' | n' | s' | _) <;> (try cases b) <;>
    (try cases b') <;> simp_all [atomTy, intChainLe, inIntChain]

/-- An atom below another ranks no wider on the `Int` chain. -/
theorem omax_chainRank_of_rel {x y : Atom} (h : LeafLe (atomTy x) (atomTy y)) :
    ChainRank.omax x.chainRank y.chainRank = y.chainRank := by
  rcases h with h | h
  · rcases x with (b | n | s | _) <;> rcases y with (b' | n' | s' | _) <;> (try cases b) <;>
      (try cases b') <;>
      simp_all [atomTy, Atom.chainRank, ChainRank.omax, ChainRank.max]
  rcases x with (b | n | s | _) <;> rcases y with (b' | n' | s' | _) <;> (try cases b) <;>
    (try cases b') <;>
    simp_all [atomTy, intChainLe, Atom.chainRank, ChainRank.omax, ChainRank.max]

/-- A member of a list above every other member holds the list's widest rank. -/
theorem widestRank_of_top {l : List Atom} {a : Atom} (ha : a ∈ l)
    (htop : ∀ x ∈ l, LeafLe (atomTy x) (atomTy a)) :
    widestRank l = a.chainRank := by
  have h1 := omax_widestRank_of_mem ha
  have h2 := omax_widestRank_le (r := a.chainRank) fun x hx => omax_chainRank_of_rel (htop x hx)
  rw [ChainRank.omax_comm] at h2
  exact h1.symm.trans h2

/-- The atoms case of `CoalesceMonotoneAt`: a position whose only content is atoms and
refinements. Both operands materialize to the same atom, because the merge unions the atom lists and
`absorbedBy` says the union is the upper operand's, and the refinement slots
then compare by containment in the polarity's direction. -/
theorem coalesce_monotone_atoms (T : Theory) (pol : Bool) {as bs : List Atom}
    {ca cb : Option (List Predicate)} {ta tb : Ty}
    (hwa : wellFormed (.mk as none none none ca wda) = true)
    (hwb : wellFormed (.mk bs none none none cb wdb) = true)
    (hle : absorbedBy pol (.mk as none none none ca wda) (.mk bs none none none cb wdb))
    (ha : coalesce pol (.mk as none none none ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk bs none none none cb wdb) = .ok (some tb)) :
    Bounded T pol ta tb := by
  rw [coalesce_atoms] at ha hb
  -- Exactly one shape survives on each side, or the position did not materialize.
  rcases hda : atomShapes pol as with _ | ⟨α, αs⟩ <;> rw [hda] at ha
  · exact absurd ha (by simp)
  rcases αs with _ | ⟨_, _⟩
  case cons.cons => exact absurd ha (by simp)
  rcases hdb : atomShapes pol bs with _ | ⟨β, βs⟩ <;> rw [hdb] at hb
  · exact absurd hb (by simp)
  rcases βs with _ | ⟨_, _⟩
  case cons.cons => exact absurd hb (by simp)
  simp only [Except.ok.injEq, Option.some.injEq] at ha hb
  subst ha hb
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨hat, -⟩, -⟩, -⟩, -⟩, hcl⟩ := hle
  -- The atom lists union, so `absorbedBy` forces `as ⊆ bs`, and the atom `as` settles to is
  -- then one of `bs`'s, related to the one `bs` settles to in the polarity's direction.
  obtain ⟨⟨a, hain, rfl⟩, htopa⟩ := atomShapes_singleton hda
  obtain ⟨⟨b, hbin, rfl⟩, hbrel⟩ := atomShapes_singleton hdb
  have hsub : ∀ x ∈ as, x ∈ bs := fun x hx => by
    simpa using (List.all_eq_true.mp hat) x (by simp [hx])
  have hrel := hbrel a (hsub a hain)
  -- Every atom of `bs` is related to `b`, so the merged atoms all sit on the `Int` chain or all off
  -- it, as `b` does.
  have hside : ∀ x ∈ as ++ bs, x.chainRank.isSome = b.chainRank.isSome := by
    intro x hx
    have hxb : x ∈ bs := by
      rcases List.mem_append.mp hx with hx | hx
      · exact hsub x hx
      · exact hx
    have := hbrel x hxb
    cases pol
    · exact (chainRank_isSome_of_rel (by simpa using this)).symm
    · exact chainRank_isSome_of_rel (by simpa using this)
  have hany : ∀ (f : Atom → Bool) (c : Bool), (∀ x ∈ as ++ bs, f x = c) → (as ++ bs).any f = c := by
    intro f c hf
    cases c
    · exact List.any_eq_false.mpr fun x hx => by simp [hf x hx]
    · exact List.any_eq_true.mpr ⟨b, by simp [hbin], hf b (by simp [hbin])⟩
  have hon : (as ++ bs).any (·.chainRank.isSome) = b.chainRank.isSome := hany _ _ hside
  have hoff : (as ++ bs).any (·.chainRank.isNone) = !b.chainRank.isSome :=
    hany _ _ fun x hx => by rw [← hside x hx]; cases x.chainRank <;> rfl
  -- A position with atoms has a refinement slot (`wellFormed`), so both sides are `some`.
  have hasne : ¬ as.isEmpty = true := by
    intro h
    rw [List.isEmpty_iff.mp h] at hain
    simp at hain
  have hbsne : ¬ bs.isEmpty = true := by
    intro h
    rw [List.isEmpty_iff.mp h] at hbin
    simp at hbin
  rw [wellFormed.eq_def] at hwa hwb
  simp only [Bool.and_eq_true] at hwa hwb
  rcases ca with _ | p
  · exact absurd hwa.2 (by simp [hasne])
  rcases cb with _ | q
  · exact absurd hwb.2 (by simp [hbsne])
  obtain ⟨hnra, -⟩ := atomTy_leaf a
  obtain ⟨hnrb, -⟩ := atomTy_leaf b
  -- Both sides name a shape, so each contributes its refinements. The merged position holds no
  -- atom of the chain beside one off it, so `equiv` compares the slots, as integers where `b` is on
  -- the chain.
  have hsa : (CompactTy.mk as none none none (some p) wda).namesShape = true := by
    cases h : as.isEmpty
    · simp [namesShape, h]
    · exact absurd h hasne
  have hsb : (CompactTy.mk bs none none none (some q) wdb).namesShape = true := by
    cases h : bs.isEmpty
    · simp [namesShape, h]
    · exact absurd h hbsne
  rw [hsa, hsb] at hcl
  simp only [chainBesideOther, chainRank, offChain, widestRank_isSome, hon, hoff,
    Option.isSome_none, Bool.or_false, Bool.and_not_self, Bool.false_or] at hcl
  have hab : inIntChain (atomTy a) = b.chainRank.isSome := by
    rw [inIntChain_atomTy]
    exact hside a (List.mem_append_left _ hain)
  cases pol
  · -- Negative: `b`'s refinements entail `a`'s wherever `b`'s value sits.
    simp only [Bool.false_eq_true, ↓reduceIte] at hrel
    show BelowIn T _ _
    refine BelowIn.attach hnrb hnra (belowIn_atomTy T hrel) fun π pt hleaf _ hq => ?_
    have hα := compared_readAtPath (hleaf (π, atomTy b) (by simp [atomTy_leaves]))
    rw [inIntChain_atomTy] at hα
    exact reads_of_absorbed_false hcl hα hq
  · -- Positive: `a`'s refinements, within `a`'s own bound, entail `b`'s. The merge widens `a`'s
    -- side by the bound of `as`'s widest rank, which is `a`'s, and `a`'s leaf keeps it.
    simp only [↓reduceIte] at hrel htopa
    show BelowIn T _ _
    refine BelowIn.attach hnra hnrb (belowIn_atomTy T hrel) fun π pt hleaf _ hp => ?_
    have hl := hleaf (π, atomTy a) (by simp [atomTy_leaves])
    have hα := compared_readAtPath hl
    rw [hab] at hα
    refine reads_of_absorbed_true hcl hα ?_ hp
    rw [widestRank_of_top hain htopa]
    rcases hra : a.chainRank with _ | r
    · rfl
    rcases widestRank bs with _ | w
    · rfl
    simp [keptBy, ChainRank.keepsBy, rankBound_readAtPath hra hl]

/-- The atoms case, as an instance of the gate the sample measures. -/
theorem coalesce_monotone_at_atoms (pol : Bool) {as bs : List Atom}
    {ca cb : Option (List Predicate)}
    (hwa : wellFormed (.mk as none none none ca wda) = true)
    (hwb : wellFormed (.mk bs none none none cb wdb) = true) :
    CoalesceMonotoneAt pol (.mk as none none none ca wda) (.mk bs none none none cb wdb) = true := by
  rw [CoalesceMonotoneAt]
  split
  · rename_i hle
    split
    · rename_i ta tb ha hb
      exact subtypeCheck_of_bounded (coalesce_monotone_atoms Theory.free pol hwa hwb hle ha hb)
    · rfl
  · rfl

/-! ## The function case

A function slot materializes from two positions coalesce builds from its operands: the merged domain
at the flipped polarity (`opsDomain`) and the merged codomain (`opsCodomain`), read under the merged
domain's facts at a negative `compute` slot (`codomainUnder`). `absorbedBy` on two function slots
says one's operands are among the other's, so the two merged positions are absorbed in turn. -/

/-- `coalesce` on a position whose only content is a function slot. -/
theorem coalesce_fun_ok (pol : Bool) {k : KindMerge} {t : MergeTree (CompactTy × CompactTy)}
    {c : Option (List Predicate)} {ty : Ty}
    (h : coalesce pol (.mk [] none none (some (k, t)) c wd) = .ok (some ty)) :
    k ≠ .conflict ∧ ∃ dt ct, coalesce (!pol) (opsDomain (!pol) t) = .ok (some dt) ∧
      coalesce pol (opsCodomain pol k t) = .ok (some ct) ∧
      ty = attachRefinements (.fn none (if k == .data then .data else .compute) dt
        (codomainUnder pol k (opsDomain (!pol) t) ct)) c := by
  rw [coalesce_fun_only] at h
  rcases hf : funShapes pol (.mk [] none none (some (k, t)) c wd) with e | x <;>
    rw [hf] at h
  · cases h
  rcases x with _ | base
  · cases h
  replace h : attachRefinements base c = ty := by
    simpa [Bind.bind, Except.bind] using h
  subst h
  rw [funShapes] at hf
  rcases hc : coalesce pol (opsCodomain pol k t) with e | oc <;>
    simp only [hc, Bind.bind, Except.bind] at hf
  · cases hf
  have hk : k ≠ .conflict := by
    rintro rfl
    cases hf
  refine ⟨hk, ?_⟩
  have hf' : (if (k == .data && denotesSeveralDomains (opsDomain (!pol) t)) = true then
      (Except.error .domainJoin : Except CoalesceError (Option Ty)) else
      (coalesce (!pol) (opsDomain (!pol) t)).bind fun dt =>
        pure (funTy (if k == .data then .data else .compute) dt
          (oc.map (codomainUnder pol k (opsDomain (!pol) t))))) = .ok (some base) := by
    cases k <;> first | exact absurd rfl hk | exact hf
  split at hf'
  · cases hf'
  rcases hd : coalesce (!pol) (opsDomain (!pol) t) with e | od <;>
    simp only [hd, Except.bind] at hf'
  · cases hf'
  rcases od with _ | dt
  · simp [funTy, pure, Except.pure] at hf'
  rcases oc with _ | ct
  · simp [funTy, pure, Except.pure] at hf'
  simp only [funTy, Option.map_some, pure, Except.pure, Except.ok.injEq,
    Option.some.injEq] at hf'
  exact ⟨dt, ct, rfl, rfl, by rw [hf']⟩

/-- A function slot materializes to a function type with the position's refinements attached. -/
theorem coalesce_fun_isFn (pol : Bool) {g : KindMerge × MergeTree (CompactTy × CompactTy)}
    {c : Option (List Predicate)} {ty : Ty}
    (h : coalesce pol (.mk [] none none (some g) c wd) = .ok (some ty)) :
    ∃ kf dt ct, ty = attachRefinements (.fn none kf dt ct) c := by
  obtain ⟨k, t⟩ := g
  obtain ⟨-, dt, ct, -, -, rfl⟩ := coalesce_fun_ok pol h
  exact ⟨_, _, _, rfl⟩

/-- Pointwise reading of `wellFormedOps`. -/
theorem wellFormedOps_iff : (t : MergeTree (CompactTy × CompactTy)) →
    wellFormedOps t = true ↔ ∀ x ∈ t.leaves, wellFormed x.1 = true ∧ wellFormed x.2 = true
  | .leaf (d, c) => by
    rw [wellFormedOps]
    simp [MergeTree.leaves]
  | .node l r => by
    rw [wellFormedOps, Bool.and_eq_true, wellFormedOps_iff l, wellFormedOps_iff r]
    simp only [MergeTree.leaves, List.mem_append]
    exact ⟨fun ⟨hl, hr⟩ x hx => hx.elim (hl x) (hr x),
      fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩⟩

/-- A function slot's kind and operands, read off `wellFormed`. -/
theorem wellFormed_fn_slot {as : List Atom}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {v : Option (List (FieldKey × CompactTy))} {k : KindMerge}
    {t : MergeTree (CompactTy × CompactTy)} {c : Option (List Predicate)}
    (h : wellFormed (.mk as r v (some (k, t)) c wd) = true) :
    k ≠ .conflict ∧ ∀ x ∈ t.leaves, wellFormed x.1 = true ∧ wellFormed x.2 = true := by
  rw [wellFormed.eq_def] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hk, ht⟩ := h.1.2
  exact ⟨by simpa using hk, (wellFormedOps_iff t).mp ht⟩

/-! ### The merged positions, as folds over the operands -/

/-- The merge, at polarity `pol`, of what `f` reads off each of a slot's operands. -/
def foldOps (pol : Bool) (f : CompactTy × CompactTy → CompactTy) :
    MergeTree (CompactTy × CompactTy) → CompactTy
  | .leaf x => f x
  | .node l r => merge pol (foldOps pol f l) (foldOps pol f r)

/-- What `opsCodomain` reads off one operand. -/
def codomainOperand (pol : Bool) (k : KindMerge) (x : CompactTy × CompactTy) : CompactTy :=
  if pol || k == .data then x.2 else conditionedOperand x.1 x.2

theorem opsDomain_eq_foldOps (pol : Bool) :
    (t : MergeTree (CompactTy × CompactTy)) → opsDomain pol t = foldOps pol Prod.fst t
  | .leaf (_, _) => rfl
  | .node l r => by
    rw [opsDomain, foldOps, opsDomain_eq_foldOps pol l, opsDomain_eq_foldOps pol r]

theorem opsCodomain_eq_foldOps (pol : Bool) (k : KindMerge) :
    (t : MergeTree (CompactTy × CompactTy)) →
      opsCodomain pol k t = foldOps pol (codomainOperand pol k) t
  | .leaf (_, _) => rfl
  | .node l r => by
    rw [opsCodomain, foldOps, opsCodomain_eq_foldOps pol k l, opsCodomain_eq_foldOps pol k r]

/-- A fold absorbs what it reads off any of its operands. -/
theorem absorbedBy_foldOps_leaf (pol : Bool) (f : CompactTy × CompactTy → CompactTy)
    {x : CompactTy × CompactTy} (hw : wellFormed (f x) = true) :
    (t : MergeTree (CompactTy × CompactTy)) → x ∈ t.leaves → absorbedBy pol (f x) (foldOps pol f t)
  | .leaf y, h => by
    simp only [MergeTree.leaves, List.mem_singleton] at h
    subst h
    exact merge_idem pol (f x) hw
  | .node l r, h => by
    simp only [MergeTree.leaves, List.mem_append] at h
    rw [absorbedBy, foldOps]
    rcases h with h | h
    · have ih := absorbedBy_foldOps_leaf pol f hw l h
      exact equiv_trans _ _ _ (equiv_symm _ _ (merge_assoc pol _ _ _))
        (merge_congr_left pol _ _ _ ih)
    · have ih := absorbedBy_foldOps_leaf pol f hw r h
      refine equiv_trans _ _ _ (merge_congr_right pol _ _ _ (merge_comm pol _ _)) ?_
      refine equiv_trans _ _ _ (equiv_symm _ _ (merge_assoc pol _ _ _)) ?_
      exact equiv_trans _ _ _ (merge_congr_left pol _ _ _ ih) (merge_comm pol _ _)

/-- A fold over operands that are all among another's is absorbed by the other's fold. -/
theorem absorbedBy_foldOps (pol : Bool) (f : CompactTy × CompactTy → CompactTy)
    {t₂ : MergeTree (CompactTy × CompactTy)} :
    (t₁ : MergeTree (CompactTy × CompactTy)) → (∀ x ∈ t₁.leaves, x ∈ t₂.leaves) →
      (∀ x ∈ t₁.leaves, wellFormed (f x) = true) →
      absorbedBy pol (foldOps pol f t₁) (foldOps pol f t₂)
  | .leaf x, hs, hw =>
    absorbedBy_foldOps_leaf pol f (hw x (by simp [MergeTree.leaves])) t₂
      (hs x (by simp [MergeTree.leaves]))
  | .node l r, hs, hw => by
    rw [foldOps]
    exact merge_absorbedBy pol
      (absorbedBy_foldOps pol f l (fun x hx => hs x (by simp [MergeTree.leaves, hx]))
        (fun x hx => hw x (by simp [MergeTree.leaves, hx])))
      (absorbedBy_foldOps pol f r (fun x hx => hs x (by simp [MergeTree.leaves, hx]))
        (fun x hx => hw x (by simp [MergeTree.leaves, hx])))

/-- `absorbedBy` on a function-slot position, read off the slot: the kinds agree, because a mixed
join is `conflict`, and every operand of the lower slot is one of the upper's. -/
theorem equiv_fun_slot {pol : Bool} {k₁ k₂ : KindMerge} {t₁ t₂ : MergeTree (CompactTy × CompactTy)}
    {ca cb : Option (List Predicate)}
    (hk₁ : k₁ = .data ∨ k₁ = .compute) (hk₂ : k₂ = .data ∨ k₂ = .compute)
    (hle : absorbedBy pol (.mk [] none none (some (k₁, t₁)) ca wda)
                  (.mk [] none none (some (k₂, t₂)) cb wdb)) :
    k₁ = k₂ ∧ ∀ x ∈ t₁.leaves, x ∈ t₂.leaves := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, ⟨⟨hkind, hcov⟩, -⟩⟩, -⟩ := hle
  simp only [mergeFun] at hkind hcov
  refine ⟨?_, fun x hx => (covers_iff _ _).mp hcov x (by simp [MergeTree.leaves, hx])⟩
  rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl <;> simp_all [joinKind]

/-- A function edge from its parts: the domain is contravariant, and invariant when both sides are
`data`, because a collection's domain is its data; the codomains relate with the binder in the
upper domain. -/
theorem belowIn_fn_of_parts (T : Theory) (kf : FunKind) {dt₁ dt₂ ct₁ ct₂ : Ty}
    (hdom : BelowIn T dt₂ dt₁) (hinv : kf = .data → BelowIn T dt₁ dt₂)
    (hcod : Subtyping T [.dom dt₂] ct₁ ct₂) :
    BelowIn T (.fn none kf dt₁ ct₁) (.fn none kf dt₂ ct₂) := by
  refine belowIn_fn fun Δ m => ?_
  have hc : Subtyping T (.dom dt₂ :: Δ) ct₁ ct₂ := hcod.of_dom
  cases kf
  · exact .fnCompute trivial (by simp) (hdom.1 Δ none) (hdom.2 []).within hc.1 hc.2
  · exact .fnData (hdom.1 Δ none) (hdom.2 []).within ((hinv rfl).1 Δ none)
      ((hinv rfl).2 []).within hc.1 hc.2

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


def isVariant : Ty → Bool
  | .variant _ => true
  | _ => false

theorem isVariant_ex : ∀ {x : Ty}, isVariant x = true → ∃ tags, x = .variant tags
  | .variant tags, _ => ⟨tags, rfl⟩
  | .base _, h | .uintRange _, h | .dataSource _, h | .txn, h | .fn .., h
  | .tuple _, h | .openTuple _, h | .record _, h | .refined .., h => by simp [isVariant] at h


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


/-- A non-empty map has a key. -/
theorem exists_mem_keys {m : List (FieldKey × CompactTy)} (h : m ≠ []) : ∃ k, k ∈ m.map Prod.fst :=
    by
  rcases m with _ | ⟨⟨k, v⟩, rest⟩
  · exact absurd rfl h
  · exact ⟨k, by simp⟩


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


/-! ## Unique keys at every depth

`Ty.WellFormed` asks for unique record names and variant tags, and `coalesce` materializes every
entry of a keyed slot. A materialization is therefore well-formed where the position has unique
keys in every keyed slot at every depth, its function slots' operands included (`keysUnique`). A
function slot materializes merges of its operands' domains and codomains. A merge keeps
`keysUnique` whatever kinds it joins (`keysUnique_merge`), and it does not keep `wellFormed`, which
excludes the `conflict` kind a merge can produce. -/

mutual

/-- Every keyed slot of the position, at every depth, has unique keys. -/
def keysUnique : CompactTy → Bool
  | .mk _ r v f _ _ =>
    (match r with
     | none => true
     | some (m, _) => nodupKeys (m.map Prod.fst) && keysUniqueFields m)
      && (match v with
          | none => true
          | some m => nodupKeys (m.map Prod.fst) && keysUniqueFields m)
      && (match f with
          | none => true
          | some (_, t) => keysUniqueOps t)
termination_by t => sizeOf t

/-- `keysUnique` of every payload of a map. -/
def keysUniqueFields : List (FieldKey × CompactTy) → Bool
  | [] => true
  | (_, v) :: m => keysUnique v && keysUniqueFields m
termination_by m => sizeOf m

/-- `keysUnique` of every operand's domain and codomain. -/
def keysUniqueOps : MergeTree (CompactTy × CompactTy) → Bool
  | .leaf (d, c) => keysUnique d && keysUnique c
  | .node l r => keysUniqueOps l && keysUniqueOps r
termination_by t => sizeOf t

end

theorem keysUniqueFields_iff : (m : List (FieldKey × CompactTy)) →
    keysUniqueFields m = true ↔ ∀ e ∈ m, keysUnique e.2 = true
  | [] => by simp [keysUniqueFields]
  | (k, v) :: m => by
    rw [keysUniqueFields, Bool.and_eq_true, keysUniqueFields_iff m]
    simp

theorem keysUniqueOps_iff : (t : MergeTree (CompactTy × CompactTy)) →
    keysUniqueOps t = true ↔ ∀ x ∈ t.leaves, keysUnique x.1 = true ∧ keysUnique x.2 = true
  | .leaf (d, c) => by
    rw [keysUniqueOps]
    simp [MergeTree.leaves]
  | .node l r => by
    rw [keysUniqueOps, Bool.and_eq_true, keysUniqueOps_iff l, keysUniqueOps_iff r]
    simp only [MergeTree.leaves, List.mem_append]
    exact ⟨fun ⟨hl, hr⟩ x hx => hx.elim (hl x) (hr x),
      fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩⟩

/-- A position's unique keys, slot by slot. -/
theorem keysUnique_iff {as : List Atom}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {v : Option (List (FieldKey × CompactTy))}
    {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))} {c : Option (List Predicate)} :
    keysUnique (.mk as r v f c wd) = true ↔
      (∀ m L, r = some (m, L) → nodupKeys (m.map Prod.fst) = true ∧ keysUniqueFields m = true) ∧
      (∀ m, v = some m → nodupKeys (m.map Prod.fst) = true ∧ keysUniqueFields m = true) ∧
      (∀ k t, f = some (k, t) → keysUniqueOps t = true) := by
  rw [keysUnique.eq_def]
  rcases r with _ | ⟨m, L⟩ <;> rcases v with _ | m' <;> rcases f with _ | ⟨k, t⟩ <;>
    simp [Bool.and_eq_true, and_assoc]

/-- An operand's domain and codomain are no deeper than its slot's operands. -/
theorem le_opsDepth : (t : MergeTree (CompactTy × CompactTy)) → ∀ x ∈ t.leaves,
    depth x.1 ≤ opsDepth t ∧ depth x.2 ≤ opsDepth t
  | .leaf (d, c), x, hx => by
    simp only [MergeTree.leaves, List.mem_singleton] at hx
    subst hx
    rw [opsDepth]
    exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  | .node l r, x, hx => by
    simp only [MergeTree.leaves, List.mem_append] at hx
    rw [opsDepth]
    rcases hx with hx | hx
    · obtain ⟨h1, h2⟩ := le_opsDepth l x hx
      exact ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_left _ _)⟩
    · obtain ⟨h1, h2⟩ := le_opsDepth r x hx
      exact ⟨Nat.le_trans h1 (Nat.le_max_right _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩

/-- A member of a map with unique keys is what `lookup` finds. -/
theorem lookup_of_mem_nodupKeys {m : List (FieldKey × CompactTy)} {k : FieldKey} {v : CompactTy}
    (hnd : nodupKeys (m.map Prod.fst) = true) (hm : (k, v) ∈ m) : m.lookup k = some v := by
  replace hnd := nodupKeys_iff.mp hnd
  induction m with
  | nil => cases hm
  | cons e rest ih =>
    obtain ⟨a, u⟩ := e
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with heq | hmem
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp [List.lookup]
    · have hne : (k == a) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro rfl
        exact hnd.1 (List.mem_map.mpr ⟨(k, v), hmem, rfl⟩)
      rw [List.lookup, hne]
      exact ih hmem hnd.2

/-- The payloads of a merged map are one side's, or the merge of both sides'. -/
theorem keysUniqueFields_merged {pol : Bool} {ma mb M : List (FieldKey × CompactTy)}
    (hndM : nodupKeys (M.map Prod.fst) = true)
    (hka : keysUniqueFields ma = true) (hkb : keysUniqueFields mb = true)
    (hmerge : ∀ k v w, ma.lookup k = some v → mb.lookup k = some w →
      keysUnique (merge pol v w) = true)
    (hM : ∀ k x, M.lookup k = some x → ma.lookup k = some x ∨ mb.lookup k = some x ∨
      ∃ v w, ma.lookup k = some v ∧ mb.lookup k = some w ∧ x = merge pol v w) :
    keysUniqueFields M = true := by
  rw [keysUniqueFields_iff] at hka hkb ⊢
  intro e he
  rcases hM e.1 e.2 (lookup_of_mem_nodupKeys hndM he) with h | h | ⟨v, w, hv, hw, hx⟩
  · exact hka _ (mem_of_lookup h)
  · exact hkb _ (mem_of_lookup h)
  · rw [hx]
    exact hmerge e.1 v w hv hw

theorem keysUnique_intersectMap {pol : Bool} {ma mb : List (FieldKey × CompactTy)}
    (hnd : nodupKeys (ma.map Prod.fst) = true)
    (hka : keysUniqueFields ma = true) (hkb : keysUniqueFields mb = true)
    (hmerge : ∀ k v w, ma.lookup k = some v → mb.lookup k = some w →
      keysUnique (merge pol v w) = true) :
    nodupKeys ((intersectMap pol ma mb).map Prod.fst) = true ∧
      keysUniqueFields (intersectMap pol ma mb) = true := by
  have hndM : nodupKeys ((intersectMap pol ma mb).map Prod.fst) = true :=
    nodupKeys_intersectMap hnd
  refine ⟨hndM, keysUniqueFields_merged hndM hka hkb hmerge fun k x hx => ?_⟩
  rw [intersectMap_lookup] at hx
  rcases hva : ma.lookup k with _ | v <;> rcases hvb : mb.lookup k with _ | w <;>
    simp only [hva, hvb, Option.some.injEq, reduceCtorEq] at hx
  exact .inr (.inr ⟨v, w, rfl, rfl, hx.symm⟩)

theorem keysUnique_unionMap {pol : Bool} {ma mb : List (FieldKey × CompactTy)}
    (hnda : nodupKeys (ma.map Prod.fst) = true) (hndb : nodupKeys (mb.map Prod.fst) = true)
    (hka : keysUniqueFields ma = true) (hkb : keysUniqueFields mb = true)
    (hmerge : ∀ k v w, ma.lookup k = some v → mb.lookup k = some w →
      keysUnique (merge pol v w) = true) :
    nodupKeys ((unionMap pol ma mb).map Prod.fst) = true ∧
      keysUniqueFields (unionMap pol ma mb) = true := by
  have hndM : nodupKeys ((unionMap pol ma mb).map Prod.fst) = true := nodupKeys_unionMap hnda hndb
  refine ⟨hndM, keysUniqueFields_merged hndM hka hkb hmerge fun k x hx => ?_⟩
  rw [unionMap_lookup] at hx
  rcases hva : ma.lookup k with _ | v <;> rcases hvb : mb.lookup k with _ | w <;>
    simp only [hva, hvb, Option.some.injEq, reduceCtorEq] at hx
  · exact .inr (.inl (by rw [hx]))
  · exact .inl (by rw [hx])
  · exact .inr (.inr ⟨v, w, rfl, rfl, hx.symm⟩)

/-- **Unique keys survive any merge.** Fuel on `depth`, as for the merge's other laws. -/
theorem keysUnique_merge : ∀ (n : Nat) (pol : Bool) (a b : CompactTy), depth a + depth b < n →
    keysUnique a = true → keysUnique b = true → keysUnique (merge pol a b) = true := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ hd
    exact absurd hd (by omega)
  | succ n ih =>
    intro pol a b hd ha hb
    obtain ⟨as, ra, va, fa, ca, wda⟩ := a
    obtain ⟨bs, rb, vb, fb, cb, wdb⟩ := b
    obtain ⟨har, hav, haf⟩ := keysUnique_iff.mp ha
    obtain ⟨hbr, hbv, hbf⟩ := keysUnique_iff.mp hb
    have hmerge : ∀ (ma mb : List (FieldKey × CompactTy)),
        mapDepth ma < depth (CompactTy.mk as ra va fa ca wda) →
        mapDepth mb < depth (CompactTy.mk bs rb vb fb cb wdb) →
        keysUniqueFields ma = true → keysUniqueFields mb = true →
        ∀ k v w, ma.lookup k = some v → mb.lookup k = some w →
          keysUnique (merge pol v w) = true := by
      intro ma mb hda hdb hka hkb k v w hv hw
      have h1 := le_mapDepth (mem_of_lookup hv)
      have h2 := le_mapDepth (mem_of_lookup hw)
      simp only at h1 h2
      exact ih pol v w (by omega) ((keysUniqueFields_iff ma).mp hka _ (mem_of_lookup hv))
        ((keysUniqueFields_iff mb).mp hkb _ (mem_of_lookup hw))
    rw [merge.eq_def]
    refine keysUnique_iff.mpr ⟨fun m L hm => ?_, fun m hm => ?_, fun k t hf => ?_⟩
    · rcases ra with _ | ⟨ma, La⟩ <;> rcases rb with _ | ⟨mb, Lb⟩ <;>
        simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
      · obtain ⟨rfl, rfl⟩ := hm
        exact hbr _ _ rfl
      · obtain ⟨rfl, rfl⟩ := hm
        exact har _ _ rfl
      · obtain ⟨rfl, -⟩ := hm
        obtain ⟨hnda, hka⟩ := har _ _ rfl
        obtain ⟨hndb, hkb⟩ := hbr _ _ rfl
        have hpay := hmerge ma mb mapDepth_lt_record mapDepth_lt_record hka hkb
        cases pol
        · exact keysUnique_unionMap hnda hndb hka hkb hpay
        · exact keysUnique_intersectMap hnda hka hkb hpay
    · rcases va with _ | ma <;> rcases vb with _ | mb <;>
        simp only [Option.some.injEq, reduceCtorEq] at hm
      · subst hm
        exact hbv _ rfl
      · subst hm
        exact hav _ rfl
      · subst hm
        obtain ⟨hnda, hka⟩ := hav _ rfl
        obtain ⟨hndb, hkb⟩ := hbv _ rfl
        have hpay := hmerge ma mb mapDepth_lt_variant mapDepth_lt_variant hka hkb
        cases pol
        · exact keysUnique_intersectMap hnda hka hkb hpay
        · exact keysUnique_unionMap hnda hndb hka hkb hpay
    · rcases fa with _ | ⟨ka, ta⟩ <;> rcases fb with _ | ⟨kb, tb⟩ <;>
        simp only [mergeFun, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hf
      · obtain ⟨rfl, rfl⟩ := hf
        exact hbf _ _ rfl
      · obtain ⟨rfl, rfl⟩ := hf
        exact haf _ _ rfl
      · obtain ⟨-, rfl⟩ := hf
        rw [keysUniqueOps, Bool.and_eq_true]
        exact ⟨haf _ _ rfl, hbf _ _ rfl⟩

theorem keysUnique_foldOps (pol : Bool) (f : CompactTy × CompactTy → CompactTy) :
    (t : MergeTree (CompactTy × CompactTy)) → (∀ x ∈ t.leaves, keysUnique (f x) = true) →
      keysUnique (foldOps pol f t) = true
  | .leaf x, h => by
    rw [foldOps]
    exact h x (by simp [MergeTree.leaves])
  | .node l r, h => by
    rw [foldOps]
    exact keysUnique_merge _ pol _ _ (Nat.lt_succ_self _)
      (keysUnique_foldOps pol f l fun x hx => h x (by simp [MergeTree.leaves, hx]))
      (keysUnique_foldOps pol f r fun x hx => h x (by simp [MergeTree.leaves, hx]))

theorem keysUnique_restrictedTo (g : Predicate) (d : CompactTy) :
    keysUnique (restrictedTo g d) = keysUnique d := by
  rcases d with ⟨a, r, v, f, c, wd⟩
  rw [restrictedTo]
  exact Bool.eq_iff_iff.mpr (keysUnique_iff.trans keysUnique_iff.symm)

theorem conditionedFields_keys (g : Predicate) : (m : List (FieldKey × CompactTy)) →
    (conditionedFields g m).map Prod.fst = m.map Prod.fst
  | [] => by simp [conditionedFields]
  | (k, v) :: m => by simp [conditionedFields, conditionedFields_keys g m]

/-- Each part conditioned by the condition its key reads: a tuple's position `𝑖` reads it under the
`𝑖` positions before it, a field and an arm as it is. -/
theorem conditionedFields_eq_map (g : Predicate) : (m : List (FieldKey × CompactTy)) →
    conditionedFields g m = m.map fun e => (e.1, conditioned (g.weakenAt e.1) e.2)
  | [] => by simp [conditionedFields]
  | (k, v) :: m => by simp [conditionedFields, conditionedFields_eq_map g m]

theorem conditionedArms_eq_map (g : Predicate) : (m : List (FieldKey × CompactTy)) →
    conditionedArms g m = m.map fun e => (e.1, conditioned g e.2)
  | [] => by simp [conditionedArms]
  | (k, v) :: m => by simp [conditionedArms, conditionedArms_eq_map g m]

theorem keys_map_conditioned (cond : FieldKey → Predicate) (m : List (FieldKey × CompactTy)) :
    (m.map fun e => (e.1, conditioned (cond e.1) e.2)).map Prod.fst = m.map Prod.fst := by
  simp [List.map_map, Function.comp_def]

theorem mem_map_conditioned {cond : FieldKey → Predicate} {m : List (FieldKey × CompactTy)}
    {e : FieldKey × CompactTy} (h : e ∈ m.map fun e => (e.1, conditioned (cond e.1) e.2)) :
    ∃ v, (e.1, v) ∈ m ∧ e.2 = conditioned (cond e.1) v := by
  obtain ⟨⟨k, v⟩, hm, rfl⟩ := List.mem_map.mp h
  exact ⟨v, hm, rfl⟩

theorem lookup_map_conditioned (cond : FieldKey → Predicate) (k : FieldKey) :
    (m : List (FieldKey × CompactTy)) →
      (m.map fun e => (e.1, conditioned (cond e.1) e.2)).lookup k =
        (m.lookup k).map (conditioned (cond k))
  | [] => rfl
  | (k', v) :: m => by
    by_cases h : k = k'
    · subst h
      simp [List.lookup]
    · have hne : (k == k') = false := by simp [h]
      simp [List.lookup, hne, lookup_map_conditioned cond k m]

theorem mem_conditionedOps {g : Predicate} {data : Bool} :
    (t : MergeTree (CompactTy × CompactTy)) → ∀ x ∈ (conditionedOps g data t).leaves,
      ∃ y ∈ t.leaves, x = (if data then y.1 else restrictedTo g y.1, conditioned g.weaken y.2)
  | .leaf (d, c), x, hx => by
    rw [conditionedOps] at hx
    simp only [MergeTree.leaves, List.mem_singleton] at hx
    exact ⟨(d, c), by simp [MergeTree.leaves], hx⟩
  | .node l r, x, hx => by
    rw [conditionedOps] at hx
    simp only [MergeTree.leaves, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := mem_conditionedOps l x hx
      exact ⟨y, by simp [MergeTree.leaves, hy], rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_conditionedOps r x hx
      exact ⟨y, by simp [MergeTree.leaves, hy], rfl⟩

/-- A condition keeps the keys. -/
theorem keysUnique_conditioned : ∀ (n : Nat) (g : Predicate) (c : CompactTy), depth c < n →
    keysUnique c = true → keysUnique (conditioned g c) = true := by
  intro n
  induction n with
  | zero =>
    intro _ _ hd
    exact absurd hd (by omega)
  | succ n ih =>
    intro g c hd hc
    obtain ⟨as, r, v, f, cs, wd⟩ := c
    obtain ⟨hr, hv, hf⟩ := keysUnique_iff.mp hc
    have hfields : ∀ (cond : FieldKey → Predicate) (m : List (FieldKey × CompactTy)),
        mapDepth m < n → nodupKeys (m.map Prod.fst) = true ∧ keysUniqueFields m = true →
        nodupKeys ((m.map fun e => (e.1, conditioned (cond e.1) e.2)).map Prod.fst) = true ∧
          keysUniqueFields (m.map fun e => (e.1, conditioned (cond e.1) e.2)) = true := by
      intro cond m hm ⟨hnd, hk⟩
      refine ⟨by rw [keys_map_conditioned]; exact hnd, (keysUniqueFields_iff _).mpr ?_⟩
      intro e he
      obtain ⟨w, hw, he2⟩ := mem_map_conditioned he
      rw [he2]
      have := le_mapDepth hw
      simp only at this
      exact ih (cond e.1) w (by omega) ((keysUniqueFields_iff m).mp hk _ hw)
    rw [conditioned, keysUnique_iff]
    refine ⟨fun m L hm => ?_, fun m hm => ?_, fun k t hft => ?_⟩
    · rcases r with _ | ⟨m', L'⟩ <;>
        simp only [conditionedRecord, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
      obtain ⟨rfl, -⟩ := hm
      have := mapDepth_lt_record (a := as) (m := m') (L := L') (v := v) (f := f) (c := cs)
        (wd := wd)
      rw [conditionedFields_eq_map]
      exact hfields (g.weakenAt ·) m' (by omega) (hr _ _ rfl)
    · rcases v with _ | m' <;>
        simp only [conditionedVariant, Option.some.injEq, reduceCtorEq] at hm
      subst hm
      have := mapDepth_lt_variant (a := as) (m := m') (r := r) (f := f) (c := cs) (wd := wd)
      rw [conditionedArms_eq_map]
      exact hfields (fun _ => g) m' (by omega) (hv _ rfl)
    · rcases f with _ | ⟨k', t'⟩ <;>
        simp only [conditionedFn, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hft
      obtain ⟨-, rfl⟩ := hft
      have hops := (keysUniqueOps_iff t').mp (hf _ _ rfl)
      have hlt := opsDepth_lt (a := as) (r := r) (v := v) (c := cs) (k := k') (t := t') (wd := wd)
      refine (keysUniqueOps_iff _).mpr fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := mem_conditionedOps t' x hx
      obtain ⟨-, hd2⟩ := le_opsDepth t' y hy
      refine ⟨?_, ih g.weaken y.2 (by omega) (hops y hy).2⟩
      dsimp only
      split
      · exact (hops y hy).1
      · rw [keysUnique_restrictedTo]
        exact (hops y hy).1

theorem keysUnique_codomainOperand (pol : Bool) (k : KindMerge) {x : CompactTy × CompactTy}
    (hc : keysUnique x.2 = true) : keysUnique (codomainOperand pol k x) = true := by
  unfold codomainOperand
  split
  · exact hc
  · unfold conditionedOperand
    split
    · exact hc
    · exact keysUnique_conditioned _ _ _ (Nat.lt_succ_self _) hc

/-- `wellFormed` asks for unique keys at every depth. -/
theorem keysUnique_of_wellFormed : ∀ (n : Nat) (t : CompactTy), depth t < n →
    wellFormed t = true → keysUnique t = true := by
  intro n
  induction n with
  | zero =>
    intro _ hd
    exact absurd hd (by omega)
  | succ n ih =>
    intro t hd hw
    obtain ⟨as, r, v, f, c, wd⟩ := t
    have hfields : ∀ m : List (FieldKey × CompactTy), mapDepth m < n →
        wellFormedKeys m (m.map Prod.fst) = true → nodupKeys (m.map Prod.fst) = true →
        keysUniqueFields m = true := by
      intro m hm hwk hnd
      refine (keysUniqueFields_iff m).mpr fun e he => ?_
      have hlk := lookup_of_mem_nodupKeys hnd he
      have := le_mapDepth he
      exact ih e.2 (by omega) (wfKeys_iff.mp hwk e.1 (mem_keys_of_lookup hlk) e.2 hlk)
    rw [wellFormed.eq_def] at hw
    simp only [Bool.and_eq_true] at hw
    obtain ⟨⟨⟨hwr, hwv⟩, hwf⟩, -⟩ := hw
    refine keysUnique_iff.mpr ⟨fun m L hm => ?_, fun m hm => ?_, fun k t hft => ?_⟩
    · subst hm
      simp only [Bool.and_eq_true] at hwr
      have := mapDepth_lt_record (a := as) (m := m) (L := L) (v := v) (f := f) (c := c) (wd := wd)
      exact ⟨hwr.1.2, hfields m (by omega) hwr.1.1 hwr.1.2⟩
    · subst hm
      simp only [Bool.and_eq_true] at hwv
      have := mapDepth_lt_variant (a := as) (m := m) (r := r) (f := f) (c := c) (wd := wd)
      exact ⟨hwv.2, hfields m (by omega) hwv.1 hwv.2⟩
    · subst hft
      simp only [Bool.and_eq_true] at hwf
      have hops := (wellFormedOps_iff t).mp hwf.2
      have hlt := opsDepth_lt (a := as) (r := r) (v := v) (c := c) (k := k) (t := t) (wd := wd)
      refine (keysUniqueOps_iff t).mpr fun x hx => ?_
      obtain ⟨hd1, hd2⟩ := le_opsDepth t x hx
      exact ⟨ih x.1 (by omega) (hops x hx).1, ih x.2 (by omega) (hops x hx).2⟩


/-! ## Materialization produces well-formed types

`Ty.WellFormed` is the invariant the Rust builders maintain and the representation does not enforce:
uniquely-keyed records and variants, non-empty refinement sets, no refinement under a refinement.
`coalesce` maintains it out of `keysUnique`, which `wellFormed` implies, so the relation's theorems
apply to every type the solver reports. -/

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

/-- Materialization is well-formed where the position's keys are unique at every depth. Fuel on
`depth`, the measure `coalesce`'s own recursion uses. -/
theorem coalesce_wellFormed_of_keysUnique : ∀ (n : Nat) (pol : Bool) (t : CompactTy) (ty : Ty),
    depth t < n → keysUnique t = true → coalesce pol t = .ok (some ty) → ty.WellFormed := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ hd
    exact absurd hd (by omega)
  | succ n ih =>
    intro pol t ty hd hk hc
    obtain ⟨as, r, v, f, c, wd⟩ := t
    obtain ⟨hkr, hkv, hkf⟩ := keysUnique_iff.mp hk
    rcases coalesce_shape pol hc with ⟨-, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨m, L⟩, rfl⟩, rfl, rfl⟩
      | ⟨rfl, rfl, ⟨m, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨⟨k, t⟩, rfl⟩⟩
    · obtain ⟨s, -, rfl, hnrs, hws⟩ := coalesce_atoms_ok pol hc
      exact attachRefinements_wellFormed hnrs hws c
    · obtain ⟨hndk, hkm⟩ := hkr m L rfl
      obtain ⟨base, rfl, hnr, hne, hkind, -, hbw, hnp, -⟩ := coalesce_record_view pol hndk hc
      rw [withRows, attachRefinements_attachRefinements hnr]
      refine attachRefinements_wellFormed hnr (product_wellFormed ?_ hnp fun k t hpa => ?_) _
      · obtain ⟨k0, hk0⟩ := exists_mem_keys hne
        rw [hkind k0 hk0]
        rfl
      · obtain ⟨w, hwlk, hcw⟩ := hbw k t hpa
        have hdw : depth w < depth (CompactTy.mk [] (some (m, L)) none none c wd) :=
          depth_recordPayload_lt (mem_of_lookup hwlk)
        exact ih pol w t (by omega) ((keysUniqueFields_iff m).mp hkm _ (mem_of_lookup hwlk)) hcw
    · obtain ⟨hndk, hkm⟩ := hkv m rfl
      obtain ⟨base, rfl, hnr, hvb, -, hbw, hnp⟩ := coalesce_variant_view pol hndk hc
      refine attachRefinements_wellFormed hnr (variant_wellFormed hvb hnp fun k t hpa => ?_) c
      obtain ⟨w, hwlk, hcw⟩ := hbw k t hpa
      have hdw : depth w < depth (CompactTy.mk [] none (some m) none c wd) :=
        depth_variantPayload_lt (mem_of_lookup hwlk)
      exact ih pol w t (by omega) ((keysUniqueFields_iff m).mp hkm _ (mem_of_lookup hwlk)) hcw
    · obtain ⟨-, dt, ct, hdt, hct, rfl⟩ := coalesce_fun_ok pol hc
      have hops := (keysUniqueOps_iff t).mp (hkf k t rfl)
      have hkd : keysUnique (opsDomain (!pol) t) = true := by
        rw [opsDomain_eq_foldOps]
        exact keysUnique_foldOps _ _ t fun x hx => (hops x hx).1
      have hkc : keysUnique (opsCodomain pol k t) = true := by
        rw [opsCodomain_eq_foldOps]
        exact keysUnique_foldOps _ _ t fun x hx => keysUnique_codomainOperand pol k (hops x hx).2
      have h1 := depth_opsDomain_lt (a := []) (r := none) (v := none) (c := c) (k := k) (t := t)
        (wd := wd) (!pol)
      have h2 := depth_opsCodomain_lt (a := []) (r := none) (v := none) (c := c) (k := k) (t := t)
        (wd := wd) pol k
      have hwdt := ih (!pol) _ dt (by omega) hkd hdt
      have hwct := ih pol _ ct (by omega) hkc hct
      have hwu : (codomainUnder pol k (opsDomain (!pol) t) ct).WellFormed := by
        unfold codomainUnder
        split
        · exact hwct
        · exact Ty.wellFormed_underFacts ct hwct _
      exact attachRefinements_wellFormed (by simp [Ty.isRefined]) (.fn hwdt hwu) c

/-- **Materialization is well-formed.** `wellFormed` asks for unique keys at every depth
(`keysUnique_of_wellFormed`). -/
theorem coalesce_wellFormed : ∀ (n : Nat) (pol : Bool) (t : CompactTy) (ty : Ty),
    depth t < n → wellFormed t = true → coalesce pol t = .ok (some ty) → ty.WellFormed :=
  fun n pol t ty hd hw hc =>
    coalesce_wellFormed_of_keysUnique n pol t ty hd (keysUnique_of_wellFormed n t hd hw) hc


/-- A domain's binder facts read no path of the codomain's value. -/
theorem readPaths_binderFacts (d : CompactTy) : ∀ f ∈ binderFacts d, f.readPaths = [] := by
  intro f hf
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hf
  exact Predicate.readPaths_atBinder q

/-! ## A condition keeps a position well-formed

`conditioned` keeps every key and every slot's presence. It rewrites each refinement `p` to
`not g or p`, which reads the paths `p` reads where `g` reads none, so a row that `wellFormed`
admits stays admitted. -/

theorem lookup_conditionedFields (g : Predicate) (k : FieldKey) (m : List (FieldKey × CompactTy)) :
    (conditionedFields g m).lookup k = (m.lookup k).map (conditioned (g.weakenAt k)) := by
  rw [conditionedFields_eq_map]
  exact lookup_map_conditioned (g.weakenAt ·) k m

/-- A condition keeps the product tree. -/
theorem hasPath_conditioned : ∀ (n : Nat) (g : Predicate) (c : CompactTy), depth c < n →
    (conditioned g c).hasPath = c.hasPath := by
  intro n
  induction n with
  | zero =>
    intro _ _ hd
    exact absurd hd (by omega)
  | succ n ih =>
    intro g c hd
    obtain ⟨as, r, v, f, cs, wd⟩ := c
    rw [conditioned]
    rcases r with _ | ⟨m, L⟩
    · funext π
      rw [conditionedRecord, hasPath, hasPath]
    · rw [conditionedRecord, hasPath_record, hasPath_record]
      have hdm := mapDepth_lt_record (a := as) (m := m) (L := L) (v := v) (f := f) (c := cs)
        (wd := wd)
      refine mapHasPath_congr (fun k => ?_) (fun k w w' hw hw' => ?_)
      · rw [lookup_conditionedFields]
        cases m.lookup k <;> simp
      · rw [lookup_conditionedFields, hw'] at hw
        simp only [Option.map_some, Option.some.injEq] at hw
        subst hw
        have hle := le_mapDepth (mem_of_lookup hw')
        simp only at hle
        exact ih _ w' (by omega)

theorem wellFormed_restrictedTo (g : Predicate) (d : CompactTy) :
    wellFormed (restrictedTo g d) = wellFormed d := by
  rcases d with ⟨a, r, v, f, c, wd⟩
  rw [restrictedTo, wellFormed.eq_def, wellFormed.eq_def]
  rcases c with _ | ps <;> rfl

theorem readPaths_andAll : (gs : List Predicate) → (∀ f ∈ gs, f.readPaths = []) →
    (andAll gs).readPaths = []
  | [], _ => rfl
  | [p], h => h p (by simp)
  | p :: q :: ps, h => by
    show (Predicate.binop "and" p (andAll (q :: ps))).readPaths = []
    simp only [Predicate.readPaths, h p (by simp),
      readPaths_andAll (q :: ps) fun f hf => h f (List.mem_cons_of_mem _ hf), List.append_nil]

theorem readsOnly_implies {g : Predicate} (hg : g.readPaths = []) (keep : Path → Bool)
    (p : Predicate) : (Predicate.implies g p).readsOnly keep = p.readsOnly keep := by
  simp [Predicate.readsOnly, Predicate.implies, Predicate.readPaths, hg]

/-- A condition that reads no path keeps a position well-formed. -/
theorem wellFormed_conditioned : ∀ (n : Nat) (g : Predicate) (c : CompactTy), depth c < n →
    g.readPaths = [] → wellFormed c = true → wellFormed (conditioned g c) = true := by
  intro n
  induction n with
  | zero =>
    intro _ _ hd
    exact absurd hd (by omega)
  | succ n ih =>
    intro g c hd hg hw
    obtain ⟨as, r, v, f, cs, wd⟩ := c
    have hfields : ∀ (cond : FieldKey → Predicate) (m : List (FieldKey × CompactTy)),
        (∀ k, (cond k).readPaths = []) → mapDepth m < n →
        wellFormedKeys m (m.map Prod.fst) = true → nodupKeys (m.map Prod.fst) = true →
        wellFormedKeys (m.map fun e => (e.1, conditioned (cond e.1) e.2))
            ((m.map fun e => (e.1, conditioned (cond e.1) e.2)).map Prod.fst) = true ∧
          nodupKeys ((m.map fun e => (e.1, conditioned (cond e.1) e.2)).map Prod.fst) = true := by
      intro cond m hc hm hwk hnd
      refine ⟨wfKeys_iff.mpr fun k _ w hw => ?_, by rw [keys_map_conditioned]; exact hnd⟩
      rw [lookup_map_conditioned] at hw
      rcases hlk : m.lookup k with _ | u <;> rw [hlk] at hw
      · cases hw
      · simp only [Option.map_some, Option.some.injEq] at hw
        subst hw
        have hle := le_mapDepth (mem_of_lookup hlk)
        simp only at hle
        exact ih (cond k) u (by omega) (hc k) (wfKeys_iff.mp hwk k (mem_keys_of_lookup hlk) u hlk)
    have hweak : ∀ k, (g.weakenAt k).readPaths = [] := fun k => by
      cases k with
      | idx i => exact (Predicate.readPaths_weakenBy i g).trans hg
      | name _ => exact hg
    have hpaths := hasPath_conditioned (n + 1) g (.mk as r v f cs wd) hd
    rw [wellFormed.eq_def] at hw
    rw [conditioned, wellFormed.eq_def]
    rw [conditioned] at hpaths
    simp only [Bool.and_eq_true] at hw ⊢
    obtain ⟨⟨⟨hwr, hwv⟩, hwf⟩, hwc⟩ := hw
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rcases r with _ | ⟨m, L⟩
      · simp [conditionedRecord]
      · simp only [conditionedRecord, Bool.and_eq_true] at hwr hpaths ⊢
        rw [hasPath_record, hasPath_record] at hpaths
        have hdm := mapDepth_lt_record (a := as) (m := m) (L := L) (v := v) (f := f) (c := cs)
          (wd := wd)
        refine ⟨by rw [conditionedFields_eq_map]; exact hfields _ m hweak (by omega) hwr.1.1 hwr.1.2,
          by simpa using hwr.2.1, ?_⟩
        rw [hpaths]
        simpa [List.all_map, Function.comp_def, readsOnly_implies hg] using hwr.2.2
    · rcases v with _ | m
      · simp [conditionedVariant]
      · simp only [conditionedVariant, Bool.and_eq_true] at hwv ⊢
        have hdm := mapDepth_lt_variant (a := as) (m := m) (r := r) (f := f) (c := cs) (wd := wd)
        rw [conditionedArms_eq_map]
        exact hfields (fun _ => g) m (fun _ => hg) (by omega) hwv.1 hwv.2
    · rcases f with _ | ⟨k, t⟩
      · simp [conditionedFn]
      · simp only [conditionedFn, Bool.and_eq_true] at hwf ⊢
        refine ⟨hwf.1, (wellFormedOps_iff _).mpr fun x hx => ?_⟩
        have hops := (wellFormedOps_iff t).mp hwf.2
        have hlt := opsDepth_lt (a := as) (r := r) (v := v) (c := cs) (k := k) (t := t) (wd := wd)
        obtain ⟨y, hy, rfl⟩ := mem_conditionedOps t x hx
        obtain ⟨-, hd2⟩ := le_opsDepth t y hy
        refine ⟨?_, ih g.weaken y.2 (by omega) (by rw [Predicate.readPaths_weaken, hg])
          (hops y hy).2⟩
        dsimp only
        split
        · exact (hops y hy).1
        · rw [wellFormed_restrictedTo]
          exact (hops y hy).1
    · rcases cs with _ | ps
      · simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hwc
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hwc
        simp [conditionedRecord, conditionedVariant, conditionedFn]
      · simp

theorem wellFormed_conditionedOperand (d c : CompactTy) (hc : wellFormed c = true) :
    wellFormed (conditionedOperand d c) = true := by
  unfold conditionedOperand
  have hr := readPaths_binderFacts d
  generalize binderFacts d = gs at hr ⊢
  cases gs with
  | nil => exact hc
  | cons g gs =>
    exact wellFormed_conditioned _ _ _ (Nat.lt_succ_self _) (readPaths_andAll _ hr) hc

theorem wellFormed_codomainOperand (pol : Bool) (k : KindMerge) {x : CompactTy × CompactTy}
    (hc : wellFormed x.2 = true) : wellFormed (codomainOperand pol k x) = true := by
  unfold codomainOperand
  split
  · exact hc
  · exact wellFormed_conditionedOperand x.1 x.2 hc

/-! ## A materialization's values satisfy the position's description
A function slot conditions each operand's codomain on its domain's description (`binderFacts`), and
reads the merged codomain under the merged domain's. Both rest on the description holding of every
value of the position's materialization (`description_holds`): the refinements are the
materialization's own, a range bound is the bound of a leaf no wider than the widest range, a
field's description holds of the field's value, and the rows hold where the materialization's row
refinements do. -/

section

variable {T : Theory}

theorem wellFormed_record_parts {as : List Atom} {m : List (FieldKey × CompactTy)}
    {L : List (List Predicate)} {v : Option (List (FieldKey × CompactTy))}
    {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))} {c : Option (List Predicate)}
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
    {m : List (FieldKey × CompactTy)} {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))}
    {c : Option (List Predicate)} (h : wellFormed (.mk as r (some m) f c wd) = true) :
    wellFormedKeys m (m.map Prod.fst) = true ∧ nodupKeys (m.map Prod.fst) = true := by
  rw [wellFormed.eq_def] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

/-- A layer of refinements holds where its base does and its refinements, read at `π`, do. -/
theorem holdsAt_attach {p : T.Point} {π : Path} {base : Ty} (hnr : base.isRefined = false)
    (c : Option (List Predicate)) :
    HoldsAt T p π (attachRefinements base c) ↔
      HoldsAt T p π base ∧ Predicate.allHold (readAtPath T p π) (c.getD []) = true := by
  unfold HoldsAt
  rw [leaves_attachRefinements, liftedRefinements_attachRefinements π hnr, Predicate.allHold_append,
    allHold_lifted, Bool.and_eq_true]
  constructor
  · rintro ⟨hl, hc, hr⟩
    exact ⟨⟨hl, hr⟩, hc⟩
  · rintro ⟨⟨hl, hr⟩, hc⟩
    exact ⟨hl, hc, hr⟩

/-- The point a product's part at `k` is read at, for the product at `π` read at `p`: a tuple's
position at the point reading its earlier positions at their paths (`Loc.telescope`), a field at
`p`. -/
def partPoint (T : Theory) (p : T.Point) (π : Path) : FieldKey → T.Point
  | .idx i => T.reread p (Loc.telescope π i)
  | .name _ => p

/-- Positions hold where each holds at its path, at the point reading its earlier positions at
their paths. -/
theorem holdsAtSeq_iff {p : T.Point} {π : Path} : {i : Nat} → {ts : List Ty} →
    (HoldsAtSeq T p π i ts ↔ ∀ (j : Nat) (t : Ty), ts[j]? = some t →
      HoldsAt T (T.reread p (Loc.telescope π (i + j))) (π ++ [.idx (i + j)]) t)
  | _, [] => by simp [HoldsAtSeq, Ty.leavesSeq, Ty.liftedRefinementsSeq, Predicate.allHold]
  | i, t :: ts => by
    rw [holdsAtSeq_cons, holdsAtSeq_iff (i := i + 1) (ts := ts)]
    constructor
    · rintro ⟨h0, h⟩ j u hu
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
        subst hu
        exact h0
      | succ j =>
        have e : i + (j + 1) = i + 1 + j := by omega
        rw [e]
        exact h j u (by simpa using hu)
    · intro h
      refine ⟨h 0 t rfl, fun j u hu => ?_⟩
      have e : i + 1 + j = i + (j + 1) := by omega
      rw [e]
      exact h (j + 1) u (by simpa using hu)

/-- A product holds where each of its parts holds, each at its own path and at its part's point. -/
theorem holdsAt_product {p : T.Point} {π : Path} {base : Ty}
    (hk : (productKind base).isSome = true)
    (hnd : ∀ gs : List (String × Ty), base = .record gs → (gs.map (·.1)).Nodup) :
    HoldsAt T p π base ↔
      ∀ k t, productAt base k = some t → HoldsAt T (partPoint T p π k) (π ++ [k]) t := by
  cases base with
  | tuple ts =>
    have e : HoldsAt T p π (.tuple ts) ↔ HoldsAtSeq T p π 0 ts := by
      unfold HoldsAt HoldsAtSeq
      simp only [Ty.leaves, Ty.liftedRefinements]
    rw [e, holdsAtSeq_iff]
    constructor
    · intro h k t hkt
      cases k with
      | name n => cases hkt
      | idx i => simpa [partPoint] using h i t hkt
    · intro h j t hj
      simpa [partPoint] using h (.idx j) t hj
  | openTuple ts =>
    have e : HoldsAt T p π (.openTuple ts) ↔ HoldsAtSeq T p π 0 ts := by
      unfold HoldsAt HoldsAtSeq
      simp only [Ty.leaves, Ty.liftedRefinements]
    rw [e, holdsAtSeq_iff]
    constructor
    · intro h k t hkt
      cases k with
      | name n => cases hkt
      | idx i => simpa [partPoint] using h i t hkt
    · intro h j t hj
      simpa [partPoint] using h (.idx j) t hj
  | record fs =>
    have hn := hnd fs rfl
    simp only [HoldsAt, Ty.leaves, Ty.liftedRefinements, Predicate.allHold_iff]
    constructor
    · rintro ⟨hl, hr⟩ k t hkt
      cases k with
      | idx i => cases hkt
      | name n =>
        have hmem := mem_of_lookup (show fs.lookup n = some t from hkt)
        exact ⟨fun e he => hl e (Ty.mem_leavesFields.mpr ⟨n, t, hmem, he⟩),
          fun q hq => hr q (Ty.mem_liftedRefinementsFields.mpr ⟨n, t, hmem, hq⟩)⟩
    · intro h
      have hlk : ∀ n t, (n, t) ∈ fs → productAt (.record fs) (.name n) = some t := by
        intro n t hmem
        show fs.lookup n = some t
        rw [← lookupBy_eq_lookup]
        exact lookupBy_of_mem_nodup hn hmem
      refine ⟨fun e he => ?_, fun q hq => ?_⟩
      · obtain ⟨n, t, hmem, he⟩ := Ty.mem_leavesFields.mp he
        exact (h (.name n) t (hlk n t hmem)).1 e he
      · obtain ⟨n, t, hmem, hq⟩ := Ty.mem_liftedRefinementsFields.mp hq
        exact (h (.name n) t (hlk n t hmem)).2 q hq
  | _ => simp [productKind] at hk

/-! ## A materialized product's tree is its record slot's

`coalesce` presents each key of the record slot as a position or field carrying the payload's
materialization, and every other shape is a leaf, so the materialized type has exactly the compact
position's paths. -/

theorem Ty.hasPath_cons_productAt {base : Ty} (hnr : base.isRefined = false) (k : FieldKey)
    (σ : Path) :
    base.hasPath (k :: σ) = match productAt base k with
      | some t => t.hasPath σ
      | none => false := by
  cases base with
  | tuple ts =>
    cases k with
    | idx i => rw [Ty.hasPath_tuple]; rfl
    | name n => simp [Ty.hasPath, productAt]
  | openTuple ts =>
    cases k with
    | idx i => rw [Ty.hasPath_openTuple]; rfl
    | name n => simp [Ty.hasPath, productAt]
  | record fs =>
    cases k with
    | idx i => simp [Ty.hasPath, productAt]
    | name n => rw [Ty.hasPath_record, lookupBy_eq_lookup]; rfl
  | refined b ps => simp [Ty.isRefined] at hnr
  | _ => simp [Ty.hasPath, productAt]

theorem hasPath_attachRefinements (t : Ty) (c : Option (List Predicate)) :
    (attachRefinements t c).hasPath = t.hasPath := by
  funext σ
  rcases c with _ | _ | ⟨q, qs⟩
  · rfl
  · rfl
  · cases t <;> simp [attachRefinements, Ty.hasPath_refined]

theorem coalesce_hasPath : ∀ (n : Nat) (pol : Bool) (t : CompactTy) (ty : Ty), depth t < n →
    wellFormed t = true → coalesce pol t = .ok (some ty) → ty.hasPath = t.hasPath := by
  intro n
  induction n with
  | zero => intro _ _ _ h; exact absurd h (by omega)
  | succ n ih =>
    intro pol t ty hd hwt hct
    obtain ⟨as, r, v, f, c, wd⟩ := t
    funext σ
    rcases σ with _ | ⟨k, σ⟩
    · rw [Ty.hasPath_nil, hasPath_nil]
    rcases coalesce_shape pol hct with ⟨hane, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨m, L⟩, rfl⟩, rfl, rfl⟩
        | ⟨rfl, rfl, ⟨m, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨g, rfl⟩⟩
    · obtain ⟨s, hs, rfl, hnr, -⟩ := coalesce_atoms_ok pol hct
      obtain ⟨⟨α, -, rfl⟩, -⟩ := atomShapes_singleton hs
      rw [hasPath_attachRefinements, hasPath_cons_none]
      cases α <;> simp [atomTy, Ty.hasPath]
    · obtain ⟨-, hnd, -⟩ := wellFormed_record_parts hwt
      obtain ⟨base, rfl, hnr, -, -, hfw, hbw, -, -⟩ := coalesce_record_view pol hnd hct
      rw [hasPath_attachRefinements, withRows, hasPath_attachRefinements,
        Ty.hasPath_cons_productAt hnr, hasPath_record, mapHasPath_cons]
      rcases hpk : productAt base k with _ | t
      · rcases hl : m.lookup k with _ | w
        · rfl
        · obtain ⟨t, ht, -⟩ := hfw k w hl
          rw [hpk] at ht
          cases ht
      · obtain ⟨w, hl, hcw⟩ := hbw k t hpk
        rw [hl]
        dsimp only
        have hwk := (wellFormed_record_parts hwt).1
        have hww := wfKeys_iff.mp hwk k (mem_keys_of_lookup hl) w hl
        have hdw := depth_recordPayload_lt (wd := wd) (a := []) (L := L) (v := none) (f := none)
          (c := c) (mem_of_lookup hl)
        rw [ih pol w t (by simp only at hdw; omega) hww hcw]
    · obtain ⟨-, hnd⟩ := wellFormed_variant_parts hwt
      obtain ⟨base, rfl, hnr, hvar, -⟩ := coalesce_variant_view pol hnd hct
      rw [hasPath_attachRefinements, hasPath_cons_none]
      obtain ⟨tags, rfl⟩ := isVariant_ex hvar
      simp [Ty.hasPath]
    · obtain ⟨kk, tt⟩ := g
      obtain ⟨-, dt, ct, -, -, rfl⟩ := coalesce_fun_ok pol hct
      rw [hasPath_cons_none, hasPath_attachRefinements]
      simp [Ty.hasPath]


/-- Lifting a reading by `σ` reads at the joined path. -/
theorem allHold_readAtPath_lift (T : Theory) (p : T.Point) (π σ : Path) (qs : List Predicate) :
    Predicate.allHold (readAtPath T p π) (qs.map (·.lift σ)) =
      Predicate.allHold (readAtPath T p (π ++ σ)) qs := by
  rw [← allHold_lifted, ← allHold_lifted, List.map_map]
  simp only [Function.comp_def, Predicate.lift_lift]

/-- A position's widest range is at least as wide as its materialized leaf, so the leaf's values
satisfy its bound. -/
theorem allHold_widestBound {pol : Bool} {as : List Atom} {t : Ty} (h : atomShapes pol as = [t])
    {p : T.Point} {π : Path} (hin : T.inLeaf p π t) :
    Predicate.allHold (readAtPath T p π) (widestBound as) = true := by
  unfold widestBound
  rcases hw : widestRank as with _ | r
  · rfl
  cases r with
  | int => rfl
  | range n =>
    obtain ⟨⟨α, hα, rfl⟩, hle⟩ := atomShapes_singleton h
    have hom := omax_widestRank_of_mem hα
    rw [hw] at hom
    obtain ⟨α', hα', hch⟩ : ∃ α' ∈ as, α'.chainRank.isSome = true := by
      have := widestRank_isSome as
      rw [hw] at this
      simpa using this.symm
    have hrel := hle α' hα'
    rcases α with b | b | s | _
    · cases b with
      | int => simp [Atom.chainRank, ChainRank.omax, ChainRank.max] at hom
      | _ =>
        exfalso
        rcases α' with b' | n' | s' | _ <;> (try cases b') <;>
          cases pol <;> simp_all [Atom.chainRank, atomTy, LeafLe, intChainLe]
    · simp only [Atom.chainRank, ChainRank.omax, ChainRank.max, Option.some.injEq,
        ChainRank.range.injEq] at hom
      rw [← allHold_lifted, T.allHold_rangeBound_iff p hin.1 n]
      exact T.below_mono hin (by omega)
    · exfalso
      rcases α' with b' | n' | s' | _ <;> (try cases b') <;>
        cases pol <;> simp_all [Atom.chainRank, atomTy, LeafLe, intChainLe]
    · exfalso
      rcases α' with b' | n' | s' | _ <;> (try cases b') <;>
        cases pol <;> simp_all [Atom.chainRank, atomTy, LeafLe, intChainLe]

/-- A part's predicates read at its product's root are the part's own, read at the part's path and
point. -/
theorem allHold_readAtPath_liftPart (T : Theory) (p : T.Point) (π : Path) (k : FieldKey)
    (qs : List Predicate) :
    Predicate.allHold (readAtPath T p π) (qs.map (Predicate.liftPart k)) =
      Predicate.allHold (readAtPath T (partPoint T p π k) (π ++ [k])) qs := by
  cases k with
  | name n => exact allHold_readAtPath_lift T p π [.name n] qs
  | idx i =>
    rw [← allHold_lifted, ← allHold_lifted, partPoint, Theory.allHold_reread, List.map_map,
      List.map_map]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    show ((q.lift [.idx i]).telescopeAt [] i).lift π = (q.lift (π ++ [.idx i])).telescopeAt π i
    rw [Predicate.lift_telescopeAt, Predicate.lift_lift, List.append_nil]

theorem allHold_fieldsDescription {w : Predicate → Bool} : (m : List (FieldKey × CompactTy)) →
    (∀ e ∈ m, Predicate.allHold w ((description e.2).map (Predicate.liftPart e.1)) = true) →
    Predicate.allHold w (fieldsDescription m) = true
  | [], _ => by simp [fieldsDescription, Predicate.allHold]
  | (k, v) :: m, h => by
    simp only [fieldsDescription, Predicate.allHold_append, Bool.and_eq_true]
    exact ⟨h (k, v) (by simp),
      allHold_fieldsDescription m fun e he => h e (List.mem_cons_of_mem _ he)⟩

/-- **A materialization's values satisfy the position's description**, at any path. -/
theorem description_holds : ∀ (n : Nat) (pol : Bool) (t : CompactTy) (ty : Ty), depth t < n →
    wellFormed t = true → coalesce pol t = .ok (some ty) → ∀ (p : T.Point) (π : Path),
      HoldsAt T p π ty → Predicate.allHold (readAtPath T p π) (description t) = true := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ hd
    exact absurd hd (by omega)
  | succ n ih =>
    intro pol t ty hd hw hc p π hin
    obtain ⟨as, r, v, f, c, wd⟩ := t
    simp only [description, Predicate.allHold_append, Bool.and_eq_true]
    rcases coalesce_shape pol hc with ⟨-, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨m, L⟩, rfl⟩, rfl, rfl⟩
      | ⟨rfl, rfl, ⟨m, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨⟨k, t⟩, rfl⟩⟩
    · obtain ⟨s, hs, rfl, hnrs, -⟩ := coalesce_atoms_ok pol hc
      obtain ⟨hbase, hcs⟩ := (holdsAt_attach hnrs c).mp hin
      obtain ⟨⟨α, -, rfl⟩, -⟩ := atomShapes_singleton hs
      have hleaf : T.inLeaf p π (atomTy α) :=
        hbase.1 (π, atomTy α) (by cases α <;> simp [atomTy, Ty.leaves])
      exact ⟨⟨hcs, allHold_widestBound hs hleaf⟩, by simp [recordDescription, Predicate.allHold]⟩
    · obtain ⟨hwk, hndk, hLne, -⟩ := wellFormed_record_parts hw
      have htree : ∀ base, coalesce pol (.mk [] (some (m, L)) none none c wd) =
          .ok (some (attachRefinements (withRows L base) c)) → base.hasPath = mapHasPath m := by
        intro base hcb
        have := coalesce_hasPath (n + 1) pol _ _ hd hw hcb
        rwa [hasPath_attachRefinements, withRows, hasPath_attachRefinements, hasPath_record] at this
      obtain ⟨base, rfl, hnr, hne, hkind, hfw, -, hnp, -⟩ := coalesce_record_view pol hndk hc
      have hbt := htree base hc
      rw [withRows, attachRefinements_attachRefinements hnr] at hin
      obtain ⟨hbase, hrc⟩ := (holdsAt_attach hnr _).mp hin
      simp only [Option.getD_some, Predicate.allHold_append, Bool.and_eq_true] at hrc
      obtain ⟨hrows, hcs⟩ := hrc
      have hk : (productKind base).isSome = true := by
        obtain ⟨k0, hk0⟩ := exists_mem_keys hne
        rw [hkind k0 hk0]
        rfl
      have hprod := (holdsAt_product hk hnp).mp hbase
      refine ⟨⟨hcs, by simp [widestBound, widestRank, Predicate.allHold]⟩, ?_⟩
      simp only [recordDescription, Predicate.allHold_append, Bool.and_eq_true]
      refine ⟨allHold_fieldsDescription m fun e he => ?_, ?_⟩
      · have hlk := lookup_of_mem_nodupKeys hndk he
        obtain ⟨t, hpa, hct⟩ := hfw e.1 e.2 hlk
        have hdw : depth e.2 < depth (CompactTy.mk [] (some (m, L)) none none c wd) :=
          depth_recordPayload_lt he
        rw [allHold_readAtPath_liftPart]
        exact ih pol e.2 t (by omega) (wfKeys_iff.mp hwk e.1 (mem_keys_of_lookup hlk) e.2 hlk) hct
          (partPoint T p π e.1) (π ++ [e.1]) (hprod e.1 t hpa)
      · have hF : Predicate.allHold (readAtPath T p π)
            (base.liftedRefinements [] ++ base.leafBounds) = true := by
          have hlift := Ty.liftedRefinements_append π [] base
          rw [List.append_nil] at hlift
          rw [Predicate.allHold_append, ← allHold_lifted, ← hlift, hbase.2,
            allHold_leafBounds hbase.1]
          rfl
        have h := rowsHold_of_rowsRefinements hLne hF hrows
        rw [hbt] at h
        exact rowsRefinements_of_rowsHold h
    · obtain ⟨-, hndk⟩ := wellFormed_variant_parts hw
      obtain ⟨base, rfl, hnr, -⟩ := coalesce_variant_view pol hndk hc
      obtain ⟨-, hcs⟩ := (holdsAt_attach hnr c).mp hin
      exact ⟨⟨hcs, by simp [widestBound, widestRank, Predicate.allHold]⟩,
        by simp [recordDescription, Predicate.allHold]⟩
    · obtain ⟨-, dt, ct, -, -, rfl⟩ := coalesce_fun_ok pol hc
      obtain ⟨-, hcs⟩ := (holdsAt_attach (by simp [Ty.isRefined]) c).mp hin
      exact ⟨⟨hcs, by simp [widestBound, widestRank, Predicate.allHold]⟩,
        by simp [recordDescription, Predicate.allHold]⟩

end

/-- A domain's binder facts hold wherever the binder's value lies within the domain's
materialization. -/
theorem factsHold_binderFacts (T : Theory) {pol : Bool} {d : CompactTy} {Δ : List Binder}
    {dt dt' : Ty} (hw : wellFormed d = true) (hc : coalesce pol d = .ok (some dt))
    (hin : T.Within Δ dt' dt) : FactsHold T (.dom dt' :: Δ) (binderFacts d) := by
  intro p hp
  obtain ⟨hx, hΔ⟩ := hp
  obtain ⟨hb, hr⟩ := hin (T.binder p) hΔ hx.1 hx.2
  have hp' : HoldsAt T (T.reread (T.binder p) (ctxLoc Δ)) [] dt := by
    refine ⟨fun e he => (Theory.inLeaf_reread _ _ _ _).mpr (hb e he), ?_⟩
    rw [Theory.allHold_reread]
    exact hr
  have h := description_holds (depth d + 1) pol d dt (Nat.lt_succ_self _) hw hc _ [] hp'
  rw [binderFacts, ctxLoc_dom, List.map_map]
  have hm : ((·.relocate (Loc.cons (ctxLoc Δ))) ∘ Predicate.atBinder) =
      (Predicate.atBinder ∘ (·.relocate (ctxLoc Δ))) := by
    funext q
    exact Predicate.atBinder_relocate (ctxLoc_atBinders Δ) q
  rw [hm, ← List.map_map, Predicate.allHold_atBinder]
  have hv : (fun a => T.atom p a.atBinder) = T.atom (T.binder p) := by
    funext a
    exact (T.atom_binder p a).symm
  rw [hv, ← Theory.allHold_reread]
  rw [← allHold_lifted] at h
  simpa [Predicate.lift_nil] using h

/-- The function case of `CoalesceMonotoneAt`. The domains merge at the flipped polarity, so the
domain edge runs the other way (contravariance), and a `data` slot needs it in both directions,
because a data domain is invariant; that agreement is assumed (`hagree`), and the shape it excludes
is the one `Ty` gives no bound for. At a negative `compute` slot each codomain is read under its
merged domain's facts, which changes no value where the argument lies in that domain
(`subtyping_underFacts`), so the codomain edge holds with the binder in the upper domain. -/
theorem coalesce_monotone_fun (T : Theory) (pol : Bool) {k₁ k₂ : KindMerge}
    {t₁ t₂ : MergeTree (CompactTy × CompactTy)} {ca cb : Option (List Predicate)} {ta tb : Ty}
    (hwa : wellFormed (.mk [] none none (some (k₁, t₁)) ca wda) = true)
    (hwb : wellFormed (.mk [] none none (some (k₂, t₂)) cb wdb) = true)
    (hk₁ : k₁ = .data ∨ k₁ = .compute) (hk₂ : k₂ = .data ∨ k₂ = .compute)
    (hwd₁ : wellFormed (opsDomain (!pol) t₁) = true)
    (hwd₂ : wellFormed (opsDomain (!pol) t₂) = true)
    (hwc₁ : wellFormed (opsCodomain pol k₁ t₁) = true)
    (hwc₂ : wellFormed (opsCodomain pol k₂ t₂) = true)
    (hagree : k₁ = .data → equiv (opsDomain (!pol) t₁) (opsDomain (!pol) t₂) = true)
    (ihd : ∀ (x y : CompactTy) (tx ty' : Ty),
      ((x = opsDomain (!pol) t₁ ∧ y = opsDomain (!pol) t₂) ∨
        (x = opsDomain (!pol) t₂ ∧ y = opsDomain (!pol) t₁)) →
      absorbedBy (!pol) x y → coalesce (!pol) x = .ok (some tx) →
      coalesce (!pol) y = .ok (some ty') → Bounded T (!pol) tx ty')
    (ihc : ∀ (tx ty' : Ty), absorbedBy pol (opsCodomain pol k₁ t₁) (opsCodomain pol k₂ t₂) →
      coalesce pol (opsCodomain pol k₁ t₁) = .ok (some tx) →
      coalesce pol (opsCodomain pol k₂ t₂) = .ok (some ty') → Bounded T pol tx ty')
    (hle : absorbedBy pol (.mk [] none none (some (k₁, t₁)) ca wda)
                  (.mk [] none none (some (k₂, t₂)) cb wdb))
    (ha : coalesce pol (.mk [] none none (some (k₁, t₁)) ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] none none (some (k₂, t₂)) cb wdb) = .ok (some tb)) :
    Bounded T pol ta tb := by
  obtain ⟨rfl, hsub⟩ := equiv_fun_slot hk₁ hk₂ hle
  obtain ⟨-, hops₂⟩ := wellFormed_fn_slot hwb
  have hdom : absorbedBy (!pol) (opsDomain (!pol) t₁) (opsDomain (!pol) t₂) := by
    rw [opsDomain_eq_foldOps, opsDomain_eq_foldOps]
    exact absorbedBy_foldOps _ _ t₁ hsub fun x hx => (hops₂ x (hsub x hx)).1
  have hcod : absorbedBy pol (opsCodomain pol k₁ t₁) (opsCodomain pol k₁ t₂) := by
    rw [opsCodomain_eq_foldOps, opsCodomain_eq_foldOps]
    exact absorbedBy_foldOps _ _ t₁ hsub fun x hx =>
      wellFormed_codomainOperand pol k₁ (hops₂ x (hsub x hx)).2
  -- A position with no atoms is off the `Int` chain, so `equiv` compares its slots
  -- propositionally, and the merge widens neither side.
  have hrefinements : refinementsEquiv false (mergeSlot pol true none ca true none cb) cb = true := by
    rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
    simp only [Bool.and_eq_true] at hle
    simpa [chainBesideOther, chainRank, widestRank, namesShape] using hle.2
  rw [wellFormed.eq_def] at hwa hwb
  simp only [Bool.and_eq_true] at hwa hwb
  rcases ca with _ | p
  · exact absurd hwa.2 (by simp)
  rcases cb with _ | q
  · exact absurd hwb.2 (by simp)
  have hnr : ∀ (kf : FunKind) (x y : Ty), (Ty.fn none kf x y).isRefined = false := by
    intro kf x y
    simp [Ty.isRefined]
  obtain ⟨-, dt₁, ct₁, hd₁, hc₁, rfl⟩ := coalesce_fun_ok pol ha
  obtain ⟨-, dt₂, ct₂, hd₂, hc₂, rfl⟩ := coalesce_fun_ok pol hb
  have hcc := ihc ct₁ ct₂ hcod hc₁ hc₂
  rcases hk₁ with rfl | rfl
  · have hfwd := ihd _ _ dt₁ dt₂ (Or.inl ⟨rfl, rfl⟩)
      (absorbedBy_of_equiv _ (hagree rfl) hwd₂) hd₁ hd₂
    have hbwd := ihd _ _ dt₂ dt₁ (Or.inr ⟨rfl, rfl⟩)
      (absorbedBy_of_equiv _ (equiv_symm _ _ (hagree rfl)) hwd₁) hd₂ hd₁
    simp only [codomainUnder, beq_self_eq_true, Bool.or_true, if_true]
    cases pol
    · simp only [Bounded, Bool.false_eq_true, if_false, Bool.not_false, if_true] at hfwd hbwd hcc ⊢
      refine BelowIn.attach (hnr _ _ _) (hnr _ _ _)
        (belowIn_fn_of_parts T .data hfwd (fun _ => hbwd) hcc.subtyping)
        fun π pt _ _ hq => ?_
      exact CoherentEntails_of_absorbed_false hrefinements _ (T.atom_coherent pt π) hq
    · simp only [Bounded, if_true, Bool.not_true, Bool.false_eq_true, if_false] at hfwd hbwd hcc ⊢
      refine BelowIn.attach (hnr _ _ _) (hnr _ _ _)
        (belowIn_fn_of_parts T .data hfwd (fun _ => hbwd) hcc.subtyping)
        fun π pt _ _ hp => ?_
      exact CoherentEntails_of_absorbed_true hrefinements _ (T.atom_coherent pt π) hp
  · have hd := ihd _ _ dt₁ dt₂ (Or.inl ⟨rfl, rfl⟩) hdom hd₁ hd₂
    cases pol
    · simp only [Bounded, Bool.false_eq_true, if_false, Bool.not_false, if_true] at hd hcc ⊢
      -- The codomains, each read under its merged domain's facts, with the binder in `dt₁`:
      -- reading `ct₂` under `opsDomain true t₂`'s facts changes no value there, since `dt₁` is
      -- within that domain's materialization; `ct₂` is below `ct₁` with no binder; and reading
      -- `ct₁` under its own domain's facts changes none either.
      have hwt₁ := coalesce_wellFormed (depth (opsCodomain false .compute t₁) + 1) false _ ct₁
        (by omega) hwc₁ hc₁
      have hwt₂ := coalesce_wellFormed (depth (opsCodomain false .compute t₂) + 1) false _ ct₂
        (by omega) hwc₂ hc₂
      have h₁ := subtyping_underFacts T ct₁ hwt₁ (readPaths_binderFacts _)
        (factsHold_binderFacts T hwd₁ hd₁ (Theory.Within.refl (Δ := []) dt₁))
      have h₂ := subtyping_underFacts T ct₂ hwt₂ (readPaths_binderFacts _)
        (factsHold_binderFacts T hwd₂ hd₂ (Δ := []) (hd.2 []).within)
      have hcod' : Subtyping T [.dom dt₁]
          (codomainUnder false .compute (opsDomain true t₂) ct₂)
          (codomainUnder false .compute (opsDomain true t₁) ct₁) :=
        subtyping_trans (subtyping_trans h₂.2 hcc.subtyping) h₁.1
      refine BelowIn.attach (hnr _ _ _) (hnr _ _ _)
        (belowIn_fn_of_parts T .compute hd (fun h => absurd h (by simp)) hcod')
        fun π pt _ _ hq => ?_
      exact CoherentEntails_of_absorbed_false hrefinements _ (T.atom_coherent pt π) hq
    · simp only [Bounded, if_true, Bool.not_true, Bool.false_eq_true, if_false] at hd hcc ⊢
      simp only [codomainUnder, Bool.true_or, if_true]
      refine BelowIn.attach (hnr _ _ _) (hnr _ _ _)
        (belowIn_fn_of_parts T .compute hd (fun h => absurd h (by simp)) hcc.subtyping)
        fun π pt _ _ hp => ?_
      exact CoherentEntails_of_absorbed_true hrefinements _ (T.atom_coherent pt π) hp

/-- `concreteAt`, projected onto a record slot's key walk. -/
theorem concrete_record_keys {pol : Bool} {as : List Atom} {ma : List (FieldKey × CompactTy)}
    {L v f c} (h : concreteAt pol (.mk as (some (ma, L)) v f c wd) = true) :
    wellFormedKeys ma (ma.map Prod.fst) = true ∧
      kindResolvedKeys pol ma (ma.map Prod.fst) = true := by
  simp only [concreteAt, Bool.and_eq_true] at h
  obtain ⟨hw, hk⟩ := h
  rw [wellFormed.eq_def] at hw
  rw [kindResolvedAt.eq_def] at hk
  simp only [Bool.and_eq_true] at hw hk
  exact ⟨hw.1.1.1.1.1, hk.1.1⟩

/-- `concreteAt`, projected onto a variant slot's key walk. -/
theorem concrete_variant_keys {pol : Bool} {as : List Atom} {ma : List (FieldKey × CompactTy)}
    {r f c} (h : concreteAt pol (.mk as r (some ma) f c wd) = true) :
    wellFormedKeys ma (ma.map Prod.fst) = true ∧
      kindResolvedKeys pol ma (ma.map Prod.fst) = true := by
  simp only [concreteAt, Bool.and_eq_true] at h
  obtain ⟨hw, hk⟩ := h
  rw [wellFormed.eq_def] at hw
  rw [kindResolvedAt.eq_def] at hk
  simp only [Bool.and_eq_true] at hw hk
  exact ⟨hw.1.1.2.1, hk.1.2⟩

/-- `concreteAt`, projected onto a function slot: a resolved kind, and the merged domain and
codomain concrete at the polarities coalesce reads them at. -/
theorem concrete_fun {pol : Bool} {as : List Atom} {k : KindMerge}
    {t : MergeTree (CompactTy × CompactTy)} {r v c}
    (h : concreteAt pol (.mk as r v (some (k, t)) c wd) = true) :
    concreteAt (!pol) (opsDomain (!pol) t) = true ∧ concreteAt pol (opsCodomain pol k t) = true ∧
      (k = .data ∨ k = .compute) := by
  simp only [concreteAt, Bool.and_eq_true] at h
  obtain ⟨-, hk⟩ := h
  rw [kindResolvedAt.eq_def] at hk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hk
  obtain ⟨-, ⟨⟨⟨⟨hkk, hwd⟩, hkd⟩, hwc⟩, hkc⟩⟩ := hk
  exact ⟨by simp [concreteAt, hwd, hkd], by simp [concreteAt, hwc, hkc], hkk⟩

/-! ## The lemma, assembled
Fuel on the summed depth, symmetric because the function case applies the hypothesis to its domains
in both directions. Depth is the measure because the function case recurses into merged positions,
which can be larger than the operands they merge but are no deeper (`merge_depth_le`). Materializing
pins each position to one of four shapes (`coalesce_shape`), and `absorbedBy` refutes every pairing
of different ones, so each surviving case is the matching slot's. -/

theorem coalesce_monotone (T : Theory) : ∀ (n : Nat) (pol : Bool) (a b : CompactTy),
    depth a + depth b < n →
    concreteAt pol a = true → concreteAt pol b = true → DataAgree pol a b = true →
    absorbedBy pol a b →
    ∀ (ta tb : Ty), coalesce pol a = .ok (some ta) → coalesce pol b = .ok (some tb) →
    Bounded T pol ta tb := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ hfuel
    exact absurd hfuel (by omega)
  | succ n ih =>
    intro pol a b hfuel hga hgb hagree hle ta tb ha hb
    obtain ⟨as, ra, va, fa, ca, wda⟩ := a
    obtain ⟨bs, rb, vb, fb, cb, wdb⟩ := b
    -- `concrete` and the pair condition, projected onto a shared keyed payload.
    have hkeyed : ∀ (ma mb : List (FieldKey × CompactTy)),
        wellFormedKeys ma (ma.map Prod.fst) = true → wellFormedKeys mb (mb.map Prod.fst) = true →
        kindResolvedKeys pol ma (ma.map Prod.fst) = true →
        kindResolvedKeys pol mb (mb.map Prod.fst) = true →
        DataAgreeKeys pol ma mb (ma.map Prod.fst) = true →
        mapDepth ma + mapDepth mb < n →
        ∀ k v w tv tw, ma.lookup k = some v → mb.lookup k = some w → absorbedBy pol v w →
          coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) →
          Bounded T pol tv tw := by
      intro ma mb hwa hwb hka hkb hda hsz k v w tv tw hv hw hlevw hcv hcw
      have hsv := depth_le_mapDepth_of_lookup hv
      have hsw := depth_le_mapDepth_of_lookup hw
      refine ih pol v w (by omega) ?_ ?_ ?_ hlevw tv tw hcv hcw
      · simp only [concreteAt, Bool.and_eq_true]
        exact ⟨wfKeys_iff.mp hwa k (mem_keys_of_lookup hv) v hv,
          kindResolvedKeys_iff.mp hka k (mem_keys_of_lookup hv) v hv⟩
      · simp only [concreteAt, Bool.and_eq_true]
        exact ⟨wfKeys_iff.mp hwb k (mem_keys_of_lookup hw) w hw,
          kindResolvedKeys_iff.mp hkb k (mem_keys_of_lookup hw) w hw⟩
      · exact DataAgreeKeys_iff.mp hda k (mem_keys_of_lookup hv) v w hv hw
    rcases coalesce_shape pol ha with
        ⟨hane, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨ma, La⟩, rfl⟩, rfl, rfl⟩ | ⟨rfl, rfl, ⟨ma, rfl⟩, rfl⟩
      | ⟨rfl, rfl, rfl, ⟨ga, rfl⟩⟩ <;>
      rcases coalesce_shape pol hb with
          ⟨hbne, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨mb, Lb⟩, rfl⟩, rfl, rfl⟩ | ⟨rfl, rfl, ⟨mb, rfl⟩, rfl⟩
        | ⟨rfl, rfl, rfl, ⟨gb, rfl⟩⟩
    · simp only [concreteAt, Bool.and_eq_true] at hga hgb
      exact coalesce_monotone_atoms T pol hga.1 hgb.1 hle ha hb
    · exact absurd (List.eq_nil_iff_forall_not_mem.mpr
        (fun x hx => by simpa using absorbedBy_atoms_sub hle x hx)) hane
    · exact absurd (List.eq_nil_iff_forall_not_mem.mpr
        (fun x hx => by simpa using absorbedBy_atoms_sub hle x hx)) hane
    · exact absurd (List.eq_nil_iff_forall_not_mem.mpr
        (fun x hx => by simpa using absorbedBy_atoms_sub hle x hx)) hane
    · exact absurd hle (fun h => absorbedBy_record_absurd h)
    · obtain ⟨hwka, hkka⟩ := concrete_record_keys hga
      obtain ⟨hwkb, hkkb⟩ := concrete_record_keys hgb
      have hda : DataAgreeKeys pol ma mb (ma.map Prod.fst) = true := by
        simp only [DataAgree, Bool.and_eq_true] at hagree
        exact hagree.1.1
      have hsz : mapDepth ma + mapDepth mb < n := by
        have := mapDepth_lt_record (a := []) (m := ma) (L := La) (v := none) (f := none) (c := ca)
          (wd := wda)
        have := mapDepth_lt_record (a := []) (m := mb) (L := Lb) (v := none) (f := none) (c := cb)
          (wd := wdb)
        omega
      simp only [concreteAt, Bool.and_eq_true] at hga hgb
      exact coalesce_monotone_record T pol hga.1 hgb.1
        (hkeyed ma mb hwka hwkb hkka hkkb hda hsz) hle ha hb
    · exact absurd hle (fun h => absorbedBy_record_absurd h)
    · exact absurd hle (fun h => absorbedBy_record_absurd h)
    · exact absurd hle (fun h => absorbedBy_variant_absurd h)
    · exact absurd hle (fun h => absorbedBy_variant_absurd h)
    · obtain ⟨hwka, hkka⟩ := concrete_variant_keys hga
      obtain ⟨hwkb, hkkb⟩ := concrete_variant_keys hgb
      have hda : DataAgreeKeys pol ma mb (ma.map Prod.fst) = true := by
        simp only [DataAgree, Bool.and_eq_true] at hagree
        exact hagree.1.2
      have hsz : mapDepth ma + mapDepth mb < n := by
        have := mapDepth_lt_variant (a := []) (m := ma) (r := none) (f := none) (c := ca)
          (wd := wda)
        have := mapDepth_lt_variant (a := []) (m := mb) (r := none) (f := none) (c := cb)
          (wd := wdb)
        omega
      simp only [concreteAt, Bool.and_eq_true] at hga hgb
      exact coalesce_monotone_variant T pol hga.1 hgb.1
        (hkeyed ma mb hwka hwkb hkka hkkb hda hsz) hle ha hb
    · exact absurd hle (fun h => absorbedBy_variant_absurd h)
    · exact absurd hle (fun h => absorbedBy_fun_absurd h)
    · exact absurd hle (fun h => absorbedBy_fun_absurd h)
    · exact absurd hle (fun h => absorbedBy_fun_absurd h)
    · obtain ⟨k₁, t₁⟩ := ga
      obtain ⟨k₂, t₂⟩ := gb
      obtain ⟨hgd₁, hgc₁, hk₁⟩ := concrete_fun hga
      obtain ⟨hgd₂, hgc₂, hk₂⟩ := concrete_fun hgb
      simp only [DataAgree, Bool.and_eq_true] at hagree
      obtain ⟨-, ⟨⟨hkind, hdd⟩, hddrev⟩, hdc⟩ := hagree
      have hd₁ := depth_opsDomain_lt (a := []) (r := none) (v := none) (c := ca) (k := k₁)
        (t := t₁) (wd := wda) (!pol)
      have hd₂ := depth_opsDomain_lt (a := []) (r := none) (v := none) (c := cb) (k := k₂)
        (t := t₂) (wd := wdb) (!pol)
      have hc₁ := depth_opsCodomain_lt (a := []) (r := none) (v := none) (c := ca) (k := k₁)
        (t := t₁) (wd := wda) pol k₁
      have hc₂ := depth_opsCodomain_lt (a := []) (r := none) (v := none) (c := cb) (k := k₂)
        (t := t₂) (wd := wdb) pol k₂
      have ihd : ∀ (x y : CompactTy) (tx ty' : Ty),
          ((x = opsDomain (!pol) t₁ ∧ y = opsDomain (!pol) t₂) ∨
            (x = opsDomain (!pol) t₂ ∧ y = opsDomain (!pol) t₁)) →
          absorbedBy (!pol) x y → coalesce (!pol) x = .ok (some tx) →
          coalesce (!pol) y = .ok (some ty') → Bounded T (!pol) tx ty' := by
        intro x y tx ty' hxy hlexy hcx hcy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ih (!pol) _ _ (by omega) hgd₁ hgd₂ hdd hlexy tx ty' hcx hcy
        · exact ih (!pol) _ _ (by omega) hgd₂ hgd₁ hddrev hlexy tx ty' hcx hcy
      have ihc : ∀ (tx ty' : Ty), absorbedBy pol (opsCodomain pol k₁ t₁) (opsCodomain pol k₂ t₂) →
          coalesce pol (opsCodomain pol k₁ t₁) = .ok (some tx) →
          coalesce pol (opsCodomain pol k₂ t₂) = .ok (some ty') → Bounded T pol tx ty' := by
        intro tx ty' hlec hcx hcy
        exact ih pol _ _ (by omega) hgc₁ hgc₂ hdc hlec tx ty' hcx hcy
      -- `DataAgree` states the domain edge at both polarities, so the hypothesis is read
      -- straight off it.
      have hagr : k₁ = KindMerge.data →
          equiv (opsDomain (!pol) t₁) (opsDomain (!pol) t₂) = true := by
        intro hkd
        subst hkd
        simpa using hkind
      simp only [concreteAt, Bool.and_eq_true] at hga hgb hgd₁ hgd₂ hgc₁ hgc₂
      exact coalesce_monotone_fun T pol hga.1 hgb.1 hk₁ hk₂ hgd₁.1 hgd₂.1 hgc₁.1 hgc₂.1 hagr ihd
        ihc hle ha hb

/-! ## The semantic part alone

`coalesce_monotone` needs `DataAgree` only for the structural part of a `data` function's domain,
and a theory reads no function's domain: a function and a variant are leaves of the tree a theory
reads through. So the trees (`ShapeBelow`) and the semantic part at every path are related with no
hypothesis on the operands beyond `wellFormed`. The leastness proof reads the merge's own bound
through this. -/

/-- Two variants, or two functions, are leaves of the tree, and every point is in either. -/
theorem belowBy_shape_leaf {T : Theory} {x y : Ty} (hs : ShapeBelow x y)
    (hy : ∀ π, y.leaves π = [(π, y)]) (hly : ∀ π, y.liftedRefinements π = [])
    (hin : ∀ (p : T.Point) π, T.inLeaf p π y) : BelowBy ShapeBelow T x y := by
  refine ⟨hs, fun π p _ _ => ⟨fun e he => ?_, by rw [hly]; rfl⟩⟩
  rw [hy] at he
  simp only [List.mem_singleton] at he
  subst he
  exact hin p π

/-- A position off the `Int` chain whose merge `absorbedBy` collapses compares its refinement slots
propositionally, so the slots ride a relation of the bare types both ways. -/
theorem boundedBy_offChain_slot {T : Theory} {pol : Bool} {x y : Ty} {p q : List Predicate}
    (hx : x.isRefined = false) (hy : y.isRefined = false)
    (hxy : BelowBy ShapeBelow T x y) (hyx : BelowBy ShapeBelow T y x)
    (hrefinements :
      refinementsEquiv false (mergeSlot pol true none (some p) true none (some q)) (some q)
        = true) :
    BoundedBy ShapeBelow T pol (attachRefinements x (some p)) (attachRefinements y (some q)) := by
  cases pol
  · show BelowBy ShapeBelow T _ _
    refine BelowBy.attach shapeBelow_productRel hy hx hyx fun π pt _ _ hq => ?_
    exact CoherentEntails_of_absorbed_false hrefinements _ (T.atom_coherent pt π) hq
  · show BelowBy ShapeBelow T _ _
    refine BelowBy.attach shapeBelow_productRel hx hy hxy fun π pt _ _ hp => ?_
    exact CoherentEntails_of_absorbed_true hrefinements _ (T.atom_coherent pt π) hp

/-- **The semantic part of monotonicity, with no hypothesis on function domains.** The trees are
related and every value of the lower materialization, read at every path, is one of the upper's. -/
theorem coalesce_within (T : Theory) : ∀ (n : Nat) (pol : Bool) (a b : CompactTy),
    depth a + depth b < n → wellFormed a = true → wellFormed b = true → absorbedBy pol a b →
    ∀ (ta tb : Ty), coalesce pol a = .ok (some ta) → coalesce pol b = .ok (some tb) →
    BoundedBy ShapeBelow T pol ta tb := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ hfuel
    exact absurd hfuel (by omega)
  | succ n ih =>
    intro pol a b hfuel hwa hwb hle ta tb ha hb
    obtain ⟨as, ra, va, fa, ca, wda⟩ := a
    obtain ⟨bs, rb, vb, fb, cb, wdb⟩ := b
    rcases coalesce_shape pol ha with
        ⟨hane, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨ma, La⟩, rfl⟩, rfl, rfl⟩ | ⟨rfl, rfl, ⟨ma, rfl⟩, rfl⟩
      | ⟨rfl, rfl, rfl, ⟨ga, rfl⟩⟩ <;>
      rcases coalesce_shape pol hb with
          ⟨hbne, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨mb, Lb⟩, rfl⟩, rfl, rfl⟩ | ⟨rfl, rfl, ⟨mb, rfl⟩, rfl⟩
        | ⟨rfl, rfl, rfl, ⟨gb, rfl⟩⟩
    · have h := coalesce_monotone_atoms T pol hwa hwb hle ha hb
      cases pol
      · exact BelowIn.toShape (by simpa [Bounded] using h)
      · exact BelowIn.toShape (by simpa [Bounded] using h)
    · exact absurd (List.eq_nil_iff_forall_not_mem.mpr
        (fun x hx => by simpa using absorbedBy_atoms_sub hle x hx)) hane
    · exact absurd (List.eq_nil_iff_forall_not_mem.mpr
        (fun x hx => by simpa using absorbedBy_atoms_sub hle x hx)) hane
    · exact absurd (List.eq_nil_iff_forall_not_mem.mpr
        (fun x hx => by simpa using absorbedBy_atoms_sub hle x hx)) hane
    · exact absurd hle (fun h => absorbedBy_record_absurd h)
    · have hka : wellFormedKeys ma (ma.map Prod.fst) = true := by
        rw [wellFormed.eq_def] at hwa
        simp only [Bool.and_eq_true] at hwa
        exact hwa.1.1.1.1.1
      have hkb : wellFormedKeys mb (mb.map Prod.fst) = true := by
        rw [wellFormed.eq_def] at hwb
        simp only [Bool.and_eq_true] at hwb
        exact hwb.1.1.1.1.1
      have hsz : mapDepth ma + mapDepth mb < n := by
        have := mapDepth_lt_record (a := []) (m := ma) (L := La) (v := none) (f := none) (c := ca)
          (wd := wda)
        have := mapDepth_lt_record (a := []) (m := mb) (L := Lb) (v := none) (f := none) (c := cb)
          (wd := wdb)
        omega
      refine coalesce_monotone_record_by shapeBelow_productRel Ty.hasPath_of_shapeBelow T pol
        hwa hwb (fun k v w tv tw hv hw hlevw hcv hcw => ?_) hle ha hb
      have hsv := depth_le_mapDepth_of_lookup hv
      have hsw := depth_le_mapDepth_of_lookup hw
      exact ih pol v w (by omega) (wfKeys_iff.mp hka k (mem_keys_of_lookup hv) v hv)
        (wfKeys_iff.mp hkb k (mem_keys_of_lookup hw) w hw) hlevw tv tw hcv hcw
    · exact absurd hle (fun h => absorbedBy_record_absurd h)
    · exact absurd hle (fun h => absorbedBy_record_absurd h)
    · exact absurd hle (fun h => absorbedBy_variant_absurd h)
    · exact absurd hle (fun h => absorbedBy_variant_absurd h)
    · obtain ⟨kvs₁, rfl, -⟩ := coalesce_variant_ok pol ha
      obtain ⟨kvs₂, rfl, -⟩ := coalesce_variant_ok pol hb
      have hrefinements :
          refinementsEquiv false (mergeSlot pol true none ca true none cb) cb = true := by
        rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
        simp only [Bool.and_eq_true] at hle
        simpa [chainBesideOther, chainRank, widestRank, namesShape] using hle.2
      rw [wellFormed.eq_def] at hwa hwb
      simp only [Bool.and_eq_true] at hwa hwb
      rcases ca with _ | p
      · exact absurd hwa.2 (by simp)
      rcases cb with _ | q
      · exact absurd hwb.2 (by simp)
      have hv : ∀ kvs kvs' : List (FieldKey × Ty),
          BelowBy ShapeBelow T (.variant kvs) (.variant kvs') := fun kvs kvs' =>
        belowBy_shape_leaf .variant (fun _ => rfl) (fun _ => by simp [Ty.liftedRefinements])
          (fun _ _ => trivial)
      exact boundedBy_offChain_slot (by simp [Ty.isRefined]) (by simp [Ty.isRefined]) (hv _ _)
        (hv _ _) hrefinements
    · exact absurd hle (fun h => absorbedBy_variant_absurd h)
    · exact absurd hle (fun h => absorbedBy_fun_absurd h)
    · exact absurd hle (fun h => absorbedBy_fun_absurd h)
    · exact absurd hle (fun h => absorbedBy_fun_absurd h)
    · obtain ⟨kf₁, dt₁, ct₁, rfl⟩ := coalesce_fun_isFn pol ha
      obtain ⟨kf₂, dt₂, ct₂, rfl⟩ := coalesce_fun_isFn pol hb
      have hrefinements :
          refinementsEquiv false (mergeSlot pol true none ca true none cb) cb = true := by
        rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
        simp only [Bool.and_eq_true] at hle
        simpa [chainBesideOther, chainRank, widestRank, namesShape] using hle.2
      rw [wellFormed.eq_def] at hwa hwb
      simp only [Bool.and_eq_true] at hwa hwb
      rcases ca with _ | p
      · exact absurd hwa.2 (by simp)
      rcases cb with _ | q
      · exact absurd hwb.2 (by simp)
      have hf : ∀ (k k' : FunKind) (d c d' c' : Ty),
          BelowBy ShapeBelow T (.fn none k d c) (.fn none k' d' c') := fun _ _ _ _ _ _ =>
        belowBy_shape_leaf .fn (fun _ => rfl) (fun _ => by simp [Ty.liftedRefinements])
          (fun _ _ => trivial)
      exact boundedBy_offChain_slot (by simp [Ty.isRefined]) (by simp [Ty.isRefined]) (hf ..)
        (hf ..) hrefinements

/-! ## Transport: soundness is monotonicity, twice

`absorbedBy_merge_left` and `absorbedBy_merge_right` put both operands below the merge in the order
the merge induces, and monotonicity carries that order to `Subtyping`. So the
soundness half is not a separate argument — it is two instances of `CoalesceMonotoneAt`. -/

theorem merge_is_a_bound_of_monotone (pol : Bool) (a b : CompactTy) (hwa : wellFormed a = true)
    (hwb : wellFormed b = true)
    (hma : CoalesceMonotoneAt pol a (merge pol a b) = true)
    (hmb : CoalesceMonotoneAt pol b (merge pol a b) = true) :
    MergeIsBoundAt pol a b = true := by
  rw [MergeIsBoundAt]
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
  -- Both operands are below the merge, so both `CoalesceMonotoneAt` guards discharge.
  have hla : equiv (merge pol a (merge pol a b)) (merge pol a b) = true :=
    absorbedBy_merge_left pol a b hwa
  have hlb : equiv (merge pol b (merge pol a b)) (merge pol a b) = true :=
    absorbedBy_merge_right pol a b hwb
  rw [CoalesceMonotoneAt, if_pos hla, ha, hm] at hma
  rw [CoalesceMonotoneAt, if_pos hlb, hb, hm] at hmb
  cases pol
  · simp only [Bool.false_eq_true, if_false] at hma hmb ⊢
    simp [hma, hmb]
  · simp only [if_true] at hma hmb ⊢
    simp [hma, hmb]

/-- `CoalesceMonotoneAt`, discharged by `coalesce_monotone`. -/
theorem coalesce_monotone_at_of_monotone (pol : Bool) (a b : CompactTy)
    (hga : concreteAt pol a = true) (hgb : concreteAt pol b = true)
    (hda : DataAgree pol a b = true) : CoalesceMonotoneAt pol a b = true := by
  rw [CoalesceMonotoneAt]
  split
  · rename_i hle
    split
    · rename_i ta tb hca hcb
      exact subtypeCheck_of_bounded (coalesce_monotone Theory.free (depth a + depth b + 1) pol a b
        (by omega) hga hgb hda hle ta tb hca hcb)
    · rfl
  · rfl

/-- **Soundness: the merge is a bound.** Where all three positions materialize, a
positive merge lands above both operands under `Subtyping` and a negative one below
both, on concrete positions whose merge did not have to move a data domain.

The statement is the same with tuple widths in the model. A tuple join exists only where the widths
have one: two closed tuples of different widths conflict at either polarity and the merge does not
materialize, so the statement says nothing of them. Where it materializes, absorption fixes how the
widths relate (`widthBelow_of_absorbed`): equal when both are closed, and never an open tuple below a
closed one. -/
theorem merge_is_a_bound (pol : Bool) (a b : CompactTy) (hga : concreteAt pol a = true)
    (hgb : concreteAt pol b = true)
    (hgm : concreteAt pol (merge pol a b) = true)
    (hda : DataAgree pol a (merge pol a b) = true)
    (hdb : DataAgree pol b (merge pol a b) = true) :
    MergeIsBoundAt pol a b = true := by
  have hwa : wellFormed a = true := by
    simp only [concreteAt, Bool.and_eq_true] at hga
    exact hga.1
  have hwb : wellFormed b = true := by
    simp only [concreteAt, Bool.and_eq_true] at hgb
    exact hgb.1
  exact merge_is_a_bound_of_monotone pol a b hwa hwb
    (coalesce_monotone_at_of_monotone pol a (merge pol a b) hga hgm hda)
    (coalesce_monotone_at_of_monotone pol b (merge pol a b) hgb hgm hdb)

/-- **The merge is a bound in every theory.** Monotonicity holds in every theory `T`
(`coalesce_monotone`), and both operands are below the merge in the order the merge induces. -/
theorem merge_is_a_bound_in (T : Theory) (pol : Bool) (a b : CompactTy)
    (hga : concreteAt pol a = true) (hgb : concreteAt pol b = true)
    (hgm : concreteAt pol (merge pol a b) = true)
    (hda : DataAgree pol a (merge pol a b) = true) (hdb : DataAgree pol b (merge pol a b) = true)
    {ta tb tm : Ty} (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm)) :
    if pol then Subtyping T [] ta tm ∧ Subtyping T [] tb tm
    else Subtyping T [] tm ta ∧ Subtyping T [] tm tb := by
  have hwa : wellFormed a = true := by
    simp only [concreteAt, Bool.and_eq_true] at hga
    exact hga.1
  have hwb : wellFormed b = true := by
    simp only [concreteAt, Bool.and_eq_true] at hgb
    exact hgb.1
  have h1 := coalesce_monotone T (depth a + depth (merge pol a b) + 1) pol a (merge pol a b)
    (by omega) hga hgm hda (absorbedBy_merge_left pol a b hwa) ta tm ha hm
  have h2 := coalesce_monotone T (depth b + depth (merge pol a b) + 1) pol b (merge pol a b)
    (by omega) hgb hgm hdb (absorbedBy_merge_right pol a b hwb) tb tm hb hm
  cases pol <;> simp only [Bounded, if_true, Bool.false_eq_true, if_false] at h1 h2 ⊢ <;>
    exact ⟨h1.subtyping, h2.subtyping⟩

/-- **Leastness, among positions.** A position above both operands materializes to
a type above the merge's materialization, so the merge is the least of the bounds the representation
can express.

Stated over positions, and proved by transporting the merge's own order. The statement over every
well-formed `Ty` is `merge_is_least_type` (`MaterializedMergeIsTheLeastBound.lean`), which reaches it by a different route:
reflecting `Subtyping` into `absorbedBy` is false, so that proof never mentions the order and
inducts on the materializations
directly. -/
theorem merge_is_least_position (pol : Bool) (a b u : CompactTy) (hgu : concreteAt pol u = true)
    (hgm : concreteAt pol (merge pol a b) = true)
    (hdm : DataAgree pol (merge pol a b) u = true)
    (hau : absorbedBy pol a u) (hbu : absorbedBy pol b u)
    {tm tu : Ty} (hm : coalesce pol (merge pol a b) = .ok (some tm))
    (hu : coalesce pol u = .ok (some tu)) :
    (if pol then subtypeCheck freeAsk [] tm tu else subtypeCheck freeAsk [] tu tm) = true :=
  subtypeCheck_of_bounded (coalesce_monotone Theory.free (depth (merge pol a b) + depth u + 1)
    pol (merge pol a b) u (by omega) hgm hgu hdm (merge_absorbedBy pol hau hbu) tm tu hm hu)

/-! ## A bounded sample

Small enough to evaluate and wide enough to reach every arm of `merge`: each slot at its identity
(`none`), at its absorbing empty shape (`some []`), and populated; the refinement slot at both of
its `none` readings; a tuple at each width, closed and open; and a function slot at
each kind over domains that agree and domains that do not. -/

private def intPosition : CompactTy := .mk [.prim .int] none none none (some []) none
private def boolPosition : CompactTy := .mk [.prim .bool] none none none (some []) none

private def leaves : List CompactTy :=
  [ emptyPosition
  , .mk [] none none none (some []) none
  , intPosition
  , boolPosition
  , .mk [.uintRange 3] none none none (some []) none
  , .mk [.uintRange 4] none none none (some []) none
  , .mk [.source "s"] none none none (some []) none
  , .mk [.txn] none none none (some []) none
  , .mk [.prim .int] none none none (some [.elem]) none
  , .mk [] (some ([], [[]])) none none (some []) none
  , .mk [] (some ([(.name "a", intPosition)], [[]])) none none (some []) none
  , .mk [] (some ([(.name "a", intPosition), (.name "b", boolPosition)], [[]])) none none
      (some []) none
  , .mk [] (some ([(.idx 0, intPosition)], [[]])) none none (some []) (some (.exactly 1))
  , .mk [] (some ([(.idx 0, intPosition)], [[]])) none none (some []) (some (.atLeast 1 none))
  , .mk [] (some ([(.idx 0, intPosition), (.idx 1, boolPosition)], [[]])) none none (some [])
      (some (.exactly 2))
  , .mk [] (some ([(.idx 0, intPosition), (.idx 1, boolPosition)], [[]])) none none (some [])
      (some (.atLeast 2 none))
  , .mk [] (some ([(.idx 1, boolPosition), (.idx 0, intPosition)], [[]])) none none (some [])
      (some (.exactly 2))
  , .mk [] (some ([(.name "b", boolPosition), (.name "a", intPosition)], [[]])) none none
      (some []) none
  , .mk [] none (some [(.name "t1", boolPosition), (.name "t0", intPosition)]) none (some []) none
  , .mk [] none (some [(.name "t0", intPosition), (.name "t0", boolPosition)]) none (some []) none
  , .mk [] (some ([(.name "a", intPosition), (.name "a", boolPosition)], [[]])) none none
      (some []) none
  , .mk [] (some ([(.idx 0, intPosition), (.idx 0, boolPosition)], [[]])) none none (some [])
      (some (.exactly 1))
  , .mk [] none (some []) none (some []) none
  , .mk [] none (some [(.name "t0", intPosition)]) none (some []) none
  , .mk [] none (some [(.name "t0", intPosition), (.name "t1", boolPosition)]) none (some []) none
  ]

/-- A function position holding one operand, with codomain `Int`. -/
private def fnPosition (k : KindMerge) (d : CompactTy) : CompactTy :=
  .mk [] none none (some (k, .leaf (d, intPosition))) (some []) none

private def funs : List CompactTy :=
  let kinds : List KindMerge := [.data, .compute, .unknown]
  let doms : List CompactTy :=
    [ intPosition
    , .mk [.prim .int] none none none (some [.elem]) none
    , .mk [.uintRange 3] none none none (some []) none
    , .mk [.uintRange 4] none none none (some []) none
    , .mk [] (some ([(.name "a", intPosition)], [[]])) none none (some []) none
    , .mk [] (some ([(.name "a", intPosition), (.name "b", boolPosition)], [[]])) none none
        (some []) none
    ]
  kinds.flatMap fun k => doms.map fun d => fnPosition k d

private def sample : List CompactTy := leaves ++ funs

/-- Every pair of the sample that passes the gate at the pair's polarity, at both polarities. -/
def cases (gate : Bool → CompactTy → Bool) : List (Bool × CompactTy × CompactTy) :=
  [true, false].flatMap fun pol =>
    sample.flatMap fun a =>
      sample.filterMap fun b =>
        if gate pol a && gate pol b then some (pol, a, b) else none

/-- A pair the walk produces passes the gate, by construction. -/
theorem mem_cases {gate : Bool → CompactTy → Bool} {pol : Bool} {a b : CompactTy}
    (h : (pol, a, b) ∈ cases gate) : gate pol a = true ∧ gate pol b = true := by
  simp only [cases, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨p, hp, x, hx, y, hy, hxy⟩ := h
  by_cases hg : (gate p x && gate p y) = true
  · rw [if_pos hg] at hxy
    cases hxy
    exact ⟨(Bool.and_eq_true _ _).mp hg |>.1, (Bool.and_eq_true _ _).mp hg |>.2⟩
  · rw [if_neg hg] at hxy
    cases hxy

private def failures (gate : Bool → CompactTy → Bool) : List (Bool × CompactTy × CompactTy) :=
  (cases gate).filter fun (pol, a, b) => !MergeIsBoundAt pol a b

/-! ## The pool of candidate bounds

`Ty` is a partial order, not a lattice: a negative merge of two data functions over distinct domains
has *no* lower bound, because a data function's domain is invariant, so a type below both would need
one domain equal to two. Demanding soundness there demands the impossible, and the lossless answer
is the Σ over both domains that the Σ work adds. So the soundness half is guarded by the existence
of a bound, and leastness is stated against every candidate.

The pool is what the sample materializes to, which is finite and so decides the
guard only for the shapes it contains — enough to measure, not to prove. -/

def pool : List Ty :=
  ([true, false].flatMap fun pol =>
    sample.filterMap fun t =>
      if wellFormed t = true then
        match coalesce pol t with
        | .ok (some ty) => some ty
        | _ => none
      else none).eraseDups

/-- A candidate is some `wellFormed` position's materialization, which is what makes it a
well-formed type (`coalesce_wellFormed`, proved in `MaterializedMergeIsTheLeastBound.lean` over the same fact). -/
theorem mem_pool {u : Ty} (h : u ∈ pool) :
    ∃ pol t, wellFormed t = true ∧ coalesce pol t = .ok (some u) := by
  rw [pool, List.mem_eraseDups] at h
  obtain ⟨pol, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨t, -, h⟩ := List.mem_filterMap.mp h
  by_cases hwt : wellFormed t = true
  · rw [if_pos hwt] at h
    rcases hct : coalesce pol t with e | o <;> rw [hct] at h
    · cases h
    rcases o with _ | ty
    · cases h
    · cases h
      exact ⟨pol, t, hwt, hct⟩
  · rw [if_neg hwt] at h
    cases h

/-- Some candidate bounds both operands: above both at a positive position,
below both at a negative one. -/
private def hasBound (pol : Bool) (ta tb : Ty) : Bool :=
  pool.any fun t => if pol then subtypeCheck freeAsk [] ta t && subtypeCheck freeAsk [] tb t
                    else subtypeCheck freeAsk [] t ta && subtypeCheck freeAsk [] t tb

/-- The guarded soundness half: where a bound exists, the merge is one. -/
def MergeIsBoundGuarded (pol : Bool) (a b : CompactTy) : Bool :=
  match coalesce pol a, coalesce pol b, coalesce pol (merge pol a b) with
  | .ok (some ta), .ok (some tb), .ok (some tm) =>
      !hasBound pol ta tb ||
        (if pol then subtypeCheck freeAsk [] ta tm && subtypeCheck freeAsk [] tb tm
         else subtypeCheck freeAsk [] tm ta && subtypeCheck freeAsk [] tm tb)
  | _, _, _ => true

/-- Leastness against every candidate: a bound of both operands bounds the merge. It has no
existence guard, since the quantifier is over candidates that already bound both.
`merge_is_least_type` states it in general, under its hypotheses
(`MaterializedMergeIsTheLeastBound.lean`); over this sample it is evaluated. -/
def MergeIsLeastAt (pol : Bool) (a b : CompactTy) : Bool :=
  match coalesce pol a, coalesce pol b, coalesce pol (merge pol a b) with
  | .ok (some ta), .ok (some tb), .ok (some tm) =>
      pool.all fun t =>
        if pol then !(subtypeCheck freeAsk [] ta t && subtypeCheck freeAsk [] tb t) || subtypeCheck freeAsk [] tm t
        else !(subtypeCheck freeAsk [] t ta && subtypeCheck freeAsk [] t tb) || subtypeCheck freeAsk [] t tm
  | _, _, _ => true

private def guardedFailures : List (Bool × CompactTy × CompactTy) :=
  (cases concreteAt).filter fun (pol, a, b) => !MergeIsBoundGuarded pol a b

private def monotoneFailures (gate : Bool → CompactTy → Bool) : List (Bool × CompactTy × CompactTy) :=
  (cases gate).filter fun (pol, a, b) => !CoalesceMonotoneAt pol a b

/-! ## What the sample measures

Three statements, each `#guard`ed over the sample, and the two hypotheses each
pinned by the counterexample that forces it. -/

-- Coverage: a change that shrinks the sample shows up here rather than as a
-- silently easier check.
private def provedCovered : List (Bool × CompactTy × CompactTy) :=
  (cases concreteAt).filter fun (pol, a, b) =>
    concreteAt pol (merge pol a b) && DataAgree pol a (merge pol a b)
      && DataAgree pol b (merge pol a b)

-- These cases satisfy the theorem's concrete-merge and operand-to-merge
-- domain-agreement hypotheses. The remaining cases are outside that theorem.
#guard (provedCovered).length == 2108
#guard (provedCovered.filter fun (pol, a, b) => !MergeIsBoundAt pol a b).isEmpty

#guard (cases fun _ => wellFormed).length == 3200
#guard (cases concreteAt).length == 2312

-- Finite-pool guarded soundness, not an unrestricted existence theorem.
-- The sample's leastness assertion is evaluated in `MaterializedMergeIsTheLeastBound.lean`.
#guard guardedFailures.isEmpty

-- Unguarded data-domain disagreement fails at both polarities.
-- The guards below pin the sample's counts; they do not measure Rust reachability.
#guard (failures concreteAt).length == 16
-- Each function position of the sample holds one operand, so absorption between two of them
-- requires the same operand and no data domain moves. The pairs that break monotonicity hold a
-- merged operand list, below.
#guard (monotoneFailures concreteAt).isEmpty

private def elemPosition : CompactTy := .mk [.prim .int] none none none (some [.elem]) none

/-- A function position holding two operands, merged at polarity `pol`. -/
private def twoOps (pol : Bool) (k : KindMerge) (d₁ d₂ : CompactTy) : CompactTy :=
  merge pol (fnPosition k d₁) (fnPosition k d₂)

-- `DataAgree` is what monotonicity needs. A data function's domain is invariant, and a position
-- holding a second operand merges that operand's domain into its own. At a negative position the
-- domains join, so `{Int | __elem}` gains `Int`; at a positive one they meet, so `Int` loses
-- `__elem`. Either way the one-operand position is absorbed, concrete, and materializes to a
-- function no subtype of the other.
#guard concreteAt false (twoOps false .data elemPosition intPosition)
#guard equiv (merge false (fnPosition .data elemPosition) (twoOps false .data elemPosition intPosition))
  (twoOps false .data elemPosition intPosition)
#guard !DataAgree false (fnPosition .data elemPosition) (twoOps false .data elemPosition intPosition)
#guard !CoalesceMonotoneAt false (fnPosition .data elemPosition)
  (twoOps false .data elemPosition intPosition)
#guard equiv (merge true (fnPosition .data intPosition) (twoOps true .data intPosition elemPosition))
  (twoOps true .data intPosition elemPosition)
#guard !DataAgree true (fnPosition .data intPosition) (twoOps true .data intPosition elemPosition)
#guard !CoalesceMonotoneAt true (fnPosition .data intPosition)
  (twoOps true .data intPosition elemPosition)

private def eqPredicate (n : Int) : Predicate := .binop "==" .elem (.litInt n)
private def cmpPredicate (op : String) : Predicate := .binop op .elem (.litInt 0)

/-- A compute function from `{Int | __elem == n}` to `{Int | __elem op 0}`. -/
private def condFn (n : Int) (op : String) : CompactTy :=
  .mk [] none none
    (some (.compute, .leaf (.mk [.prim .int] none none none (some [eqPredicate n]) none,
      .mk [.prim .int] none none none (some [cmpPredicate op]) none)))
    (some [])
    none

private def materialized (pol : Bool) (t : CompactTy) : Option Ty :=
  match coalesce pol t with
  | .ok (some ty) => some ty
  | _ => none

private def bindingEq (n : Int) : Predicate := .binop "==" (.piBound 0) (.litInt n)

-- A negative compute-function merge conditions each operand's codomain on its own domain, read at
-- the binder. Over the domain `{Int | __elem == 1 or __elem == -1}` the codomain is `> 0` where
-- the argument is `1` and `< 0` where it is `-1`, not the empty `> 0 and < 0`.
#guard match materialized false (merge false (condFn 1 ">") (condFn (-1) "<")) with
  | some (.fn none .compute (.refined (.base .int) [.binop "or" p q]) (.refined (.base .int) cs)) =>
    p == eqPredicate 1 && q == eqPredicate (-1) &&
      cs == [.binop "or" (.unop "not" (bindingEq 1)) (cmpPredicate ">"),
        .binop "or" (.unop "not" (bindingEq (-1))) (cmpPredicate "<")]
  | _ => false
#guard MergeIsBoundAt false (condFn 1 ">") (condFn (-1) "<")

-- The conditioned codomain is strictly above the unconditioned meet.
private def plainMeet : Ty :=
  .fn none .compute (.refined (.base .int) [.binop "or" (eqPredicate 1) (eqPredicate (-1))])
    (.refined (.base .int) [cmpPredicate ">", cmpPredicate "<"])
#guard match materialized false (merge false (condFn 1 ">") (condFn (-1) "<")) with
  | some tm => subtypeCheck freeAsk [] plainMeet tm && !subtypeCheck freeAsk [] tm plainMeet
  | none => false

-- Where the merged domain's facts entail an operand's condition, `underFacts` discharges it:
-- over `{Int | __elem == 1}` both codomains apply unconditionally.
#guard match materialized false (merge false (condFn 1 ">") (condFn 1 "<")) with
  | some (.fn none .compute _ (.refined (.base .int) cs)) =>
    cs == [cmpPredicate ">", cmpPredicate "<"]
  | _ => false

#guard !MergeIsBoundAt false
  (fnPosition .data intPosition)
  (fnPosition .data (.mk [.prim .int] none none none (some [.elem]) none))
#guard MergeIsBoundGuarded false
  (fnPosition .data intPosition)
  (fnPosition .data (.mk [.prim .int] none none none (some [.elem]) none))

-- `Int` and ranges settle by `0..𝑚 <: 0..𝑛 <: Int`: a join keeps the greatest, a meet the
-- least, and the merge bounds both operands at either polarity.
private def rangePosition : CompactTy := .mk [.uintRange 3] none none none (some []) none
#guard match coalesce true (merge true intPosition rangePosition) with
  | .ok (some (.base .int)) => true
  | _ => false
#guard match coalesce false (merge false intPosition rangePosition) with
  | .ok (some (.uintRange 3)) => true
  | _ => false
private def widePosition : CompactTy := .mk [.uintRange 4] none none none (some []) none
#guard match coalesce true (merge true widePosition rangePosition) with
  | .ok (some (.uintRange 4)) => true
  | _ => false
#guard match coalesce false (merge false widePosition rangePosition) with
  | .ok (some (.uintRange 3)) => true
  | _ => false
#guard match coalesce false (.mk [.uintRange 4, .prim .int, .uintRange 3] none none none (some [])
    none) with
  | .ok (some (.uintRange 3)) => true
  | _ => false
#guard MergeIsBoundAt true intPosition rangePosition
#guard MergeIsBoundAt false intPosition rangePosition
#guard MergeIsBoundAt true widePosition rangePosition
#guard MergeIsBoundAt false widePosition rangePosition

-- Neither a duplicate key nor a content-bearing position without a refinement slot is
-- `wellFormed`, and each breaks soundness. A duplicate is invisible to `equiv`, which
-- compares by `lookup`, and visible in the type, which carries every entry.
#guard !wellFormed
  (.mk [] none (some [(.name "t0", intPosition), (.name "t0", boolPosition)]) none (some []) none)

-- A position with content and no refinement slot is not `wellFormed`, and this is the pair
-- that forces the invariant: at a positive position the merge keeps `__elem`,
-- because the `none` slot is the merge identity rather than a value that
-- guarantees nothing, so the join of `{Int | __elem}` and `Int` is not `Int`.
#guard !wellFormed (.mk [.prim .int] none none none none none)
#guard !MergeIsBoundAt true (.mk [.prim .int] none none none (some [.elem]) none)
  (.mk [.prim .int] none none none none none)

-- `kindResolved` is what excludes the artifact: an `unknown` slot materializes by
-- the compute-function default, and the merge that pins it to `data` contradicts that
-- default, so the operand's own type is not what the merge combined.
#guard !MergeIsBoundAt true
  (fnPosition .data intPosition)
  (fnPosition .unknown intPosition)

-- These invariant data domains have no shared lower bound in the candidate pool.
-- The model does not introduce a dependent sum to reconcile them.
#guard !MergeIsBoundAt false
  (fnPosition .data (.mk [] (some ([(.name "a", intPosition)], [[]])) none none (some []) none))
  (fnPosition .data
    (.mk [] (some ([(.name "a", intPosition), (.name "b", boolPosition)], [[]])) none none
      (some []) none))
#guard MergeIsBoundGuarded false
  (fnPosition .data (.mk [] (some ([(.name "a", intPosition)], [[]])) none none (some []) none))
  (fnPosition .data
    (.mk [] (some ([(.name "a", intPosition), (.name "b", boolPosition)], [[]])) none none
      (some []) none))

end CompactTy
end CclFormal
