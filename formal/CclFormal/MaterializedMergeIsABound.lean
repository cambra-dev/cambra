import CclFormal.Coalesce
import CclFormal.SubtypeCheckDecidesSubtyping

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
      if pol then subtypeCheck freeAsk ta tm && subtypeCheck freeAsk tb tm
      else subtypeCheck freeAsk tm ta && subtypeCheck freeAsk tm tb
  | _, _, _ => true

/-! ## Concrete positions

`concrete` combines `wellFormed` and recursive kind resolution. An `unknown` kind defaults
to compute but can merge to data, so separately defaulted operand types need not describe
the combined position.
-/

mutual

def kindResolved : CompactTy → Bool
  | .mk _ r v f _ _ =>
    (match r with
     | none => true
     | some (m, _) => kindResolvedKeys m (m.map Prod.fst))
      && (match v with
          | none => true
          | some m => kindResolvedKeys m (m.map Prod.fst))
      && (match f with
          | none => true
          | some (k, d, cod) =>
            (k == .data || k == .compute) && kindResolved d && kindResolved cod)
termination_by t => (sizeOf t, 0)

/-- All payloads of a map are `kindResolved` (worklist form, as `wellFormedKeys`). -/
def kindResolvedKeys (m : List (FieldKey × CompactTy)) : List FieldKey → Bool
  | [] => true
  | k :: ks =>
    (match h : m.lookup k with
     | some v => kindResolved v
     | none => true)
      && kindResolvedKeys m ks
termination_by ks => (sizeOf m, ks.length)
decreasing_by
  · have := lookup_sizeOf h
    apply Prod.Lex.left
    omega
  · apply Prod.Lex.right
    simp

end

/-- A *concrete position*: the input-bound invariant, plus a kind at every
function slot that is neither `unknown` nor `conflict`. The compact-form analogue of a concrete
`Ty`, and what `merge_is_a_bound` assumes of one
position. -/
def concrete (t : CompactTy) : Bool := wellFormed t && kindResolved t

/-- Pointwise reading of `kindResolvedKeys`, as `wfKeys_iff`. -/
theorem kindResolvedKeys_iff {m : List (FieldKey × CompactTy)} {ks : List FieldKey} :
    kindResolvedKeys m ks = true ↔
      ∀ k ∈ ks, ∀ v, m.lookup k = some v → kindResolved v = true := by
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
    | .ok (some ta), .ok (some tb) => if pol then subtypeCheck freeAsk ta tb else subtypeCheck freeAsk tb ta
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

theorem coalesce_fun_only (pol : Bool) (g : KindMerge × CompactTy × CompactTy)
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

`Subtyping T x y` reads the values of `x` at the root. A product's positions and fields are read at
their paths, so the proof carries the semantic part at every path (`Theory.WithinAt`): a
component's relation, read at its path, is part of its product's. `BelowIn` is the structural part
and the semantic part at every path; at the root it is `Subtyping` (`BelowIn.subtyping`). The proof
holds in every theory `T`.
-/

/-- Every point in `x`'s leaves at `π` satisfying `x`'s lifted refinements there is in `y`'s leaves
there and satisfies `y`'s. At the root this is `Theory.Within`. -/
def _root_.CclFormal.Theory.WithinAt (T : Theory) (π : Path) (x y : Ty) : Prop :=
  ∀ p, (∀ e ∈ x.leaves π, T.inLeaf p e.1 e.2) →
    Predicate.allHold (T.atom p) (x.liftedRefinements π) = true →
    (∀ e ∈ y.leaves π, T.inLeaf p e.1 e.2) ∧
      Predicate.allHold (T.atom p) (y.liftedRefinements π) = true

/-- `x` is structurally below `y`, and within it at every path. -/
def BelowIn (T : Theory) (x y : Ty) : Prop := StructurallyBelow T x y ∧ ∀ π, T.WithinAt π x y

theorem BelowIn.subtyping {T : Theory} {x y : Ty} (h : BelowIn T x y) : Subtyping T x y :=
  ⟨h.1, h.2 []⟩

/-- The polarity's direction: the lower operand's type below the upper's at a positive position,
above it at a negative one. -/
def Bounded (T : Theory) (pol : Bool) (x y : Ty) : Prop :=
  if pol then BelowIn T x y else BelowIn T y x

/-- A structural relation the product rules build: closed under the tuple and record rules, and
passing over refinement layers. `StructurallyBelow T` is one; `ShapeBelow`, which compares the trees
alone, is another. The product lemmas below are stated over any such relation, so the bound and the
semantic part alone share them. -/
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
  peel_iff : ∀ {x y : Ty}, S x y ↔ S x.peel.1 y.peel.1

/-- `x` is below `y` by `S`, and within it at every path. `BelowIn T` is `BelowBy
(StructurallyBelow T) T`. -/
def BelowBy (S : Ty → Ty → Prop) (T : Theory) (x y : Ty) : Prop := S x y ∧ ∀ π, T.WithinAt π x y

/-- `BelowBy` in the polarity's direction. -/
def BoundedBy (S : Ty → Ty → Prop) (T : Theory) (pol : Bool) (x y : Ty) : Prop :=
  if pol then BelowBy S T x y else BelowBy S T y x

theorem structurallyBelow_productRel (T : Theory) : ProductRel (StructurallyBelow T) :=
  ⟨.tuple, .tupleOpen, .openTuple, .record, StructurallyBelow.peel_iff⟩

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
  ⟨.tuple, .tupleOpen, .openTuple, .record,
    ⟨ShapeBelow.peel, fun h => .of_peel_left (.of_peel_right h)⟩⟩

/-- A structural edge relates the trees: its frames are what `ShapeBelow` leaves out. -/
theorem _root_.CclFormal.StructurallyBelow.toShape {T : Theory} {x y : Ty}
    (h : StructurallyBelow T x y) :
    ShapeBelow x y := by
  induction h with
  | base b => exact .base b
  | chain ha hb => exact .chain ha hb
  | dataSource s => exact .dataSource s
  | txn => exact .txn
  | fnCompute => exact .fn
  | fnData => exact .fn
  | tuple hlen _ ih => exact .tuple hlen ih
  | tupleOpen hlen _ ih => exact .tupleOpen hlen ih
  | openTuple hlen _ ih => exact .openTuple hlen ih
  | record hsome _ ih => exact .record hsome ih
  | variant => exact .variant
  | refinedL _ ih => exact .refinedL ih
  | refinedR _ ih => exact .refinedR ih

theorem BelowIn.toShape {T : Theory} {x y : Ty} (h : BelowIn T x y) : BelowBy ShapeBelow T x y :=
  ⟨h.1.toShape, h.2⟩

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

theorem leaves_attachRefinements (π : Path) (t : Ty) :
    (c : Option (List Predicate)) → (attachRefinements t c).leaves π = t.leaves π
  | none => rfl
  | some [] => rfl
  | some (_ :: _) => by cases t <;> simp [attachRefinements, Ty.leaves]

theorem liftedRefinements_attachRefinements (π : Path) {t : Ty} (ht : t.isRefined = false) :
    (c : Option (List Predicate)) →
      (attachRefinements t c).liftedRefinements π =
        (c.getD []).map (·.lift π) ++ t.liftedRefinements π
  | none => by simp [attachRefinements]
  | some [] => by simp [attachRefinements]
  | some (q :: qs) => by
    cases t <;> simp_all [attachRefinements, Ty.liftedRefinements, Ty.isRefined]

theorem peel_attachRefinements {t : Ty} (ht : t.isRefined = false) :
    (c : Option (List Predicate)) → (attachRefinements t c).peel.1 = t
  | none => by simp [attachRefinements, Ty.peel_of_not_refined ht]
  | some [] => by simp [attachRefinements, Ty.peel_of_not_refined ht]
  | some (q :: qs) => by
    cases t <;> simp_all [attachRefinements, Ty.peel, Ty.isRefined]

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
  refine ⟨hS.peel_iff.mpr ?_, fun π p hleaf hlift => ?_⟩
  · rw [peel_attachRefinements hx, peel_attachRefinements hy]
    exact h.1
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
theorem hasPath_seq {T : Theory} {a b : List Ty} (hlen : b.length ≤ a.length)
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

/-- A type structurally below another has every path the other has: a product below another has
its positions and fields, and every other type has only the root. -/
theorem Ty.hasPath_of_structurallyBelow {T : Theory} {x y : Ty} (h : StructurallyBelow T x y) :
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
      exact hasPath_seq (T := T) (by omega) ih i σ hσ
    · simp [Ty.hasPath] at hσ
  | tupleOpen hlen _ ih =>
    intro σ hσ
    rcases σ with _ | ⟨k, σ⟩
    · exact Ty.hasPath_nil _
    rcases k with i | n
    · rw [Ty.hasPath_openTuple] at hσ
      rw [Ty.hasPath_tuple]
      exact hasPath_seq (T := T) hlen ih i σ hσ
    · simp [Ty.hasPath] at hσ
  | openTuple hlen _ ih =>
    intro σ hσ
    rcases σ with _ | ⟨k, σ⟩
    · exact Ty.hasPath_nil _
    rcases k with i | n
    · rw [Ty.hasPath_openTuple] at hσ ⊢
      exact hasPath_seq (T := T) hlen ih i σ hσ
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

/-- The same of the trees alone. -/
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
      exact hasPath_seq (T := Theory.free) (by omega) ih i σ hσ
    · simp [Ty.hasPath] at hσ
  | tupleOpen hlen _ ih =>
    intro σ hσ
    rcases σ with _ | ⟨k, σ⟩
    · exact Ty.hasPath_nil _
    rcases k with i | n
    · rw [Ty.hasPath_openTuple] at hσ
      rw [Ty.hasPath_tuple]
      exact hasPath_seq (T := Theory.free) hlen ih i σ hσ
    · simp [Ty.hasPath] at hσ
  | openTuple hlen _ ih =>
    intro σ hσ
    rcases σ with _ | ⟨k, σ⟩
    · exact Ty.hasPath_nil _
    rcases k with i | n
    · rw [Ty.hasPath_openTuple] at hσ ⊢
      exact hasPath_seq (T := Theory.free) hlen ih i σ hσ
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
    (h : StructurallyBelow T (.fn n0 k0 d0 c0) (.fn n1 k1 d1 c1)) :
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
    refine ⟨.chain rfl rfl, fun π p hl _ => ?_⟩
    simp only [Ty.leaves, List.mem_singleton, forall_eq, Ty.liftedRefinements] at hl ⊢
    exact ⟨T.below_mono hl (by simpa using h), rfl⟩
  · refine ⟨.chain rfl rfl, fun π p hl _ => ?_⟩
    simp only [Ty.leaves, List.mem_singleton, forall_eq, Ty.liftedRefinements] at hl ⊢
    exact ⟨T.below_int hl, rfl⟩
  · exact ⟨.base .int, fun π => withinAt_refl π _⟩
  · cases h

/-- An atom's type is below itself. -/
theorem belowIn_atomTy_refl (T : Theory) (α : Atom) : BelowIn T (atomTy α) (atomTy α) := by
  refine ⟨?_, fun π => withinAt_refl π _⟩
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
      {f : Option (KindMerge × CompactTy × CompactTy)}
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
          | some (k₁, d₁, cod₁), some (_, d₂, cod₂) =>
            -- **At both polarities**, because the domain merges contravariantly at both:
            -- a positive merge meets the domains too, so the evidence that two `data`
            -- domains disagreed is erased either way.
            (if k₁ == KindMerge.data then equiv d₁ d₂ else true)
              -- Both orders, because the function case reads its hypothesis in
              -- both: a `data` slot needs the domain edge each way.
              && DataAgree (!pol) d₁ d₂ && DataAgree (!pol) d₂ d₁
              && DataAgree pol cod₁ cod₂
          | _, _ => true)
termination_by a b => (sizeOf a + sizeOf b, 0)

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
termination_by ks => (sizeOf m₁ + sizeOf m₂, ks.length)
decreasing_by
  · have h1 := lookup_sizeOf h₁
    have h2 := lookup_sizeOf h₂
    apply Prod.Lex.left
    omega
  · apply Prod.Lex.right
    simp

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
    {g : KindMerge × CompactTy × CompactTy}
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
  refine ⟨.variant (fun k t0 hk => ?_) (fun k t0 t1 hk hl => ?_) (fun k t0 t1 hk hl => ?_),
    fun π p _ _ => ⟨fun e he => ?_, by simp [Ty.liftedRefinements, Predicate.allHold]⟩⟩
  · obtain ⟨u, hu, -⟩ := h (k, t0) hk
    simp [lookupBy_eq_lookup, hu]
  · obtain ⟨u, hu, hb⟩ := h (k, t0) hk
    rw [lookupBy_eq_lookup] at hl
    simp only at hu
    rw [hu] at hl
    cases hl
    exact hb.1
  · obtain ⟨u, hu, hb⟩ := h (k, t0) hk
    rw [lookupBy_eq_lookup] at hl
    simp only at hu
    rw [hu] at hl
    cases hl
    exact hb.2 []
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
  -- The semantic part: each leaf and lifted refinement of the upper tuple is one of a position,
  -- and the lower tuple's position there holds the lower's part of it.
  have hwithin : ∀ π, T.WithinAt π (.tuple um) (.tuple us) := by
    intro π
    apply Theory.withinAt_of_parts
    intro e he
    have hpart : ∀ (j : Nat) (y : Ty), us[j]? = some y →
        ∃ x, um[j]? = some x ∧
          (∀ e' ∈ x.leaves (π ++ [.idx (0 + j)]), e' ∈ (Ty.tuple um).leaves π) ∧
          (∀ q ∈ x.liftedRefinements (π ++ [.idx (0 + j)]),
            q ∈ (Ty.tuple um).liftedRefinements π) := by
      intro j y hy
      have hj : j < us.length := by
        rcases Nat.lt_or_ge j us.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hy; cases hy
      obtain ⟨x, hx⟩ : ∃ x, um[j]? = some x :=
        ⟨um[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      refine ⟨x, hx, fun e' he' => ?_, fun q hq => ?_⟩
      · simp only [Ty.leaves]
        exact Ty.mem_leavesSeq.mpr ⟨j, x, hx, he'⟩
      · simp only [Ty.liftedRefinements]
        exact Ty.mem_liftedRefinementsSeq.mpr ⟨j, x, hx, hq⟩
    rcases e with e | q
    · simp only [Ty.leaves] at he
      obtain ⟨j, y, hy, hey⟩ := Ty.mem_leavesSeq.mp he
      obtain ⟨x, hx, hl, hq⟩ := hpart j y hy
      exact ⟨_, x, y, hl, hq, (hpos j x y hx hy).2 _, hey⟩
    · simp only [Ty.liftedRefinements] at he
      obtain ⟨j, y, hy, hqy⟩ := Ty.mem_liftedRefinementsSeq.mp he
      obtain ⟨x, hx, hl, hq⟩ := hpart j y hy
      exact ⟨_, x, y, hl, hq, (hpos j x y hx hy).2 _, hqy⟩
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
  coalesce_monotone_record_by (structurallyBelow_productRel T) Ty.hasPath_of_structurallyBelow T pol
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
    (if pol then subtypeCheck freeAsk ta tb else subtypeCheck freeAsk tb ta) = true := by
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

Under `wellFormed` a function slot carries one domain, so both readings coincide: a `data` slot's
single alternative survives dedup, and a `compute` slot's meet-fold over an
empty tail is that alternative. -/

/-- `coalesce` on a position whose only content is a `data` function slot. -/
theorem coalesce_fun_data_ok (pol : Bool) {d cod : CompactTy} {c : Option (List Predicate)}
    {ty : Ty} (h : coalesce pol (.mk [] none none (some (.data, d, cod)) c wd) = .ok (some ty)) :
    ∃ dt ct, coalesce (!pol) d = .ok (some dt) ∧ coalesce pol cod = .ok (some ct) ∧
      ty = attachRefinements (.fn none .data dt ct) c := by
  rcases hf : funShapes pol (.mk [] none none (some (KindMerge.data, d, cod)) c wd) with e | x <;>
    rw [coalesce_fun_only, hf] at h
  · cases h
  rcases x with _ | base
  · cases h
  cases h
  rw [funShapes] at hf
  -- A `data` domain denoting several alternatives is the domain join, so it did not
  -- materialize; the surviving branch is the single-domain one.
  by_cases hs : denotesSeveralDomains d = true
  · exfalso
    revert hf
    rcases hc : coalesce pol cod with e | oc <;> simp [hs, hc, Bind.bind, Except.bind]
  simp [hs] at hf
  rcases hc : coalesce pol cod with e | oc
  · simp [hc] at hf
    cases hf
  rcases hd : coalesce (!pol) d with e | od
  · simp [hc, hd] at hf
    cases hf
  rcases od with _ | dt
  · simp [hc, hd, funTy, Functor.map, Except.map, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop] at hf
    cases hf
  rcases oc with _ | ct
  · simp [hc, hd, funTy, Functor.map, Except.map, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop] at hf
    cases hf
  refine ⟨dt, ct, rfl, rfl, ?_⟩
  rw [hc, hd] at hf
  replace hf : (Except.ok (some (Ty.fn none FunKind.data dt ct)) : Except CoalesceError (Option Ty))
      = .ok (some base) := hf
  cases hf
  rfl

/-- `coalesce` on a position whose only content is a `compute` function slot. -/
theorem coalesce_fun_compute_ok (pol : Bool) {d cod : CompactTy} {c : Option (List Predicate)}
    {ty : Ty}
    (h : coalesce pol (.mk [] none none (some (.compute, d, cod)) c wd) = .ok (some ty)) :
    ∃ dt ct, coalesce (!pol) d = .ok (some dt) ∧ coalesce pol cod = .ok (some ct) ∧
      ty = attachRefinements (.fn none .compute dt ct) c := by
  rcases hf : funShapes pol (.mk [] none none (some (KindMerge.compute, d, cod)) c wd) with e | x <;>
    rw [coalesce_fun_only, hf] at h
  · cases h
  rcases x with _ | base
  · cases h
  cases h
  rw [funShapes] at hf
  -- A `compute` slot's guard is off whatever the domain denotes: only a `data` reading
  -- takes several atoms for alternatives.
  simp at hf
  rcases hc : coalesce pol cod with e | oc
  · simp [hc] at hf
    cases hf
  rcases hd : coalesce (!pol) d with e | od
  · simp [hc, hd] at hf
    cases hf
  rcases od with _ | dt
  · simp [hc, hd, funTy, Functor.map, Except.map] at hf
    cases hf
  rcases oc with _ | ct
  · simp [hc, hd, funTy, Functor.map, Except.map] at hf
    cases hf
  refine ⟨dt, ct, rfl, rfl, ?_⟩
  rw [hc, hd] at hf
  replace hf :
    (Except.ok (some (Ty.fn none FunKind.compute dt ct)) : Except CoalesceError (Option Ty))
      = .ok (some base) := hf
  cases hf
  rfl

/-- Equivalent positions are below each other, at either polarity. -/
theorem absorbedBy_of_equiv (p : Bool) {x y : CompactTy} (h : equiv x y = true)
    (hwy : wellFormed y = true) :
    absorbedBy p x y :=
  equiv_trans _ _ _ (merge_congr_left p x y y h) (merge_idem p y hwy)

/-- `absorbedBy` on a function-slot position, read off slot by slot. The kinds must agree,
because a mixed join is `conflict` and `wellFormed` excludes that; the codomains are related at the
outer polarity; and the domains are equivalent at a positive position, where they accumulate, and
related at the flipped polarity at a negative
one, where they meet. -/
theorem equiv_fun_slot {pol : Bool} {k₁ k₂ : KindMerge} {d₁ d₂ cod₁ cod₂ : CompactTy}
    {ca cb : Option (List Predicate)}
    (hk₁ : k₁ ≠ .conflict) (hk₂ : k₂ ≠ .conflict) (hu₁ : k₁ ≠ .unknown)
    (hle : absorbedBy pol (.mk [] none none (some (k₁, d₁, cod₁)) ca wda)
                  (.mk [] none none (some (k₂, d₂, cod₂)) cb wdb)) :
    k₁ = k₂ ∧ absorbedBy pol cod₁ cod₂ ∧ absorbedBy (!pol) d₁ d₂ := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, ⟨⟨hkind, hsd⟩, hcod⟩⟩, -⟩ := hle
  have hkk : k₁ = k₂ := by
    rcases k₁ <;> rcases k₂ <;> simp_all [joinKind, mergeFun]
  subst hkk
  simp only [mergeFun] at hsd hcod
  exact ⟨rfl, by simpa [absorbedBy] using hcod, by simpa [absorbedBy] using hsd⟩

/-- A function edge from its parts: the domain is contravariant, and invariant when
both sides are `data`, because a collection's domain is its data. -/
theorem belowIn_fn_of_parts (T : Theory) (kf : FunKind) {dt₁ dt₂ ct₁ ct₂ : Ty}
    (hdom : BelowIn T dt₂ dt₁) (hinv : kf = .data → BelowIn T dt₁ dt₂)
    (hcod : BelowIn T ct₁ ct₂) :
    BelowIn T (.fn none kf dt₁ ct₁) (.fn none kf dt₂ ct₂) := by
  refine belowIn_fn ?_
  cases kf
  · exact .fnCompute trivial (by simp) hdom.1 (hdom.2 []) hcod.1 (hcod.2 [])
  · exact .fnData hdom.1 (hdom.2 []) (hinv rfl).1 ((hinv rfl).2 []) hcod.1 (hcod.2 [])

/-- The function case of `CoalesceMonotoneAt`. The domains merge at the flipped polarity, so
the domain edge runs the other way — contravariance — and a `data` slot needs it in both directions,
because a data domain is invariant. A positive merge accumulates the
alternatives and `absorbedBy` collapses them to one, which supplies that agreement; a negative merge
takes their meet and supplies only one direction, so it is assumed (`hagree`), and the shape it
excludes is the one `Ty` gives no
bound for. -/
theorem coalesce_monotone_fun (T : Theory) (pol : Bool) {k₁ k₂ : KindMerge}
    {d₁ d₂ cod₁ cod₂ : CompactTy} {ca cb : Option (List Predicate)} {ta tb : Ty}
    (hwa : wellFormed (.mk [] none none (some (k₁, d₁, cod₁)) ca wda) = true)
    (hwb : wellFormed (.mk [] none none (some (k₂, d₂, cod₂)) cb wdb) = true)
    (hk₁ : k₁ = .data ∨ k₁ = .compute) (hk₂ : k₂ = .data ∨ k₂ = .compute)
    (hagree : k₁ = .data → equiv d₁ d₂ = true)
    (ihd : ∀ (x y : CompactTy) (tx ty' : Ty), ((x = d₁ ∧ y = d₂) ∨ (x = d₂ ∧ y = d₁)) →
      absorbedBy (!pol) x y → coalesce (!pol) x = .ok (some tx) →
      coalesce (!pol) y = .ok (some ty') → Bounded T (!pol) tx ty')
    (ihc : ∀ (tx ty' : Ty), absorbedBy pol cod₁ cod₂ →
      coalesce pol cod₁ = .ok (some tx) → coalesce pol cod₂ = .ok (some ty') →
      Bounded T pol tx ty')
    (hle : absorbedBy pol (.mk [] none none (some (k₁, d₁, cod₁)) ca wda)
                  (.mk [] none none (some (k₂, d₂, cod₂)) cb wdb))
    (ha : coalesce pol (.mk [] none none (some (k₁, d₁, cod₁)) ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] none none (some (k₂, d₂, cod₂)) cb wdb) = .ok (some tb)) :
    Bounded T pol ta tb := by
  rw [wellFormed.eq_def] at hwa hwb
  simp only [Bool.and_eq_true] at hwa hwb
  have hwd₁ : wellFormed d₁ = true := hwa.1.2.1.2
  have hwd₂ : wellFormed d₂ = true := hwb.1.2.1.2
  obtain ⟨rfl, hlec, hdom⟩ :=
    equiv_fun_slot (by rcases hk₁ with rfl | rfl <;> simp) (by rcases hk₂ with rfl | rfl <;> simp)
      (by rcases hk₁ with rfl | rfl <;> simp) hle
  -- A position with no atoms is off the `Int` chain, so `equiv` compares its slots
  -- propositionally, and the merge widens neither side.
  have hrefinements : refinementsEquiv false (mergeSlot pol true none ca true none cb) cb = true := by
    rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
    simp only [Bool.and_eq_true] at hle
    simpa [chainBesideOther, chainRank, widestRank, namesShape] using hle.2
  -- The two domains agree whenever the kind demands invariance.
  have heqd : k₁ = .data → equiv d₁ d₂ = true := hagree
  rcases ca with _ | p
  · exact absurd hwa.2 (by simp)
  rcases cb with _ | q
  · exact absurd hwb.2 (by simp)
  have hnr : ∀ (kf : FunKind) (x y : Ty), (Ty.fn none kf x y).isRefined = false := by
    intro kf x y
    simp [Ty.isRefined]
  rcases hk₁ with rfl | rfl
  · obtain ⟨dt₁, ct₁, hd₁, hc₁, rfl⟩ := coalesce_fun_data_ok pol ha
    obtain ⟨dt₂, ct₂, hd₂, hc₂, rfl⟩ := coalesce_fun_data_ok pol hb
    have hfwd := ihd d₁ d₂ dt₁ dt₂ (Or.inl ⟨rfl, rfl⟩)
      (absorbedBy_of_equiv _ (heqd rfl) hwd₂) hd₁ hd₂
    have hbwd := ihd d₂ d₁ dt₂ dt₁ (Or.inr ⟨rfl, rfl⟩)
      (absorbedBy_of_equiv _ (equiv_symm _ _ (heqd rfl)) hwd₁) hd₂ hd₁
    have hcc := ihc ct₁ ct₂ hlec hc₁ hc₂
    cases pol
    · simp only [Bounded, Bool.false_eq_true, if_false, Bool.not_false, if_true] at hfwd hbwd hcc ⊢
      refine BelowIn.attach (hnr _ _ _) (hnr _ _ _)
        (belowIn_fn_of_parts T .data hfwd (fun _ => hbwd) hcc) fun π pt _ _ hq => ?_
      exact CoherentEntails_of_absorbed_false hrefinements _ (T.atom_coherent pt π) hq
    · simp only [Bounded, if_true, Bool.not_true, Bool.false_eq_true, if_false] at hfwd hbwd hcc ⊢
      refine BelowIn.attach (hnr _ _ _) (hnr _ _ _)
        (belowIn_fn_of_parts T .data hfwd (fun _ => hbwd) hcc) fun π pt _ _ hp => ?_
      exact CoherentEntails_of_absorbed_true hrefinements _ (T.atom_coherent pt π) hp
  · obtain ⟨dt₁, ct₁, hd₁, hc₁, rfl⟩ := coalesce_fun_compute_ok pol ha
    obtain ⟨dt₂, ct₂, hd₂, hc₂, rfl⟩ := coalesce_fun_compute_ok pol hb
    have hcc := ihc ct₁ ct₂ hlec hc₁ hc₂
    cases pol
    · have hd := ihd d₁ d₂ dt₁ dt₂ (Or.inl ⟨rfl, rfl⟩) (by simpa using hdom) hd₁ hd₂
      simp only [Bounded, Bool.false_eq_true, if_false, Bool.not_false, if_true] at hd hcc ⊢
      refine BelowIn.attach (hnr _ _ _) (hnr _ _ _)
        (belowIn_fn_of_parts T .compute hd (fun h => absurd h (by simp)) hcc) fun π pt _ _ hq => ?_
      exact CoherentEntails_of_absorbed_false hrefinements _ (T.atom_coherent pt π) hq
    · have hd := ihd d₁ d₂ dt₁ dt₂ (Or.inl ⟨rfl, rfl⟩) hdom hd₁ hd₂
      simp only [Bounded, if_true, Bool.not_true, Bool.false_eq_true, if_false] at hd hcc ⊢
      refine BelowIn.attach (hnr _ _ _) (hnr _ _ _)
        (belowIn_fn_of_parts T .compute hd (fun h => absurd h (by simp)) hcc) fun π pt _ _ hp => ?_
      exact CoherentEntails_of_absorbed_true hrefinements _ (T.atom_coherent pt π) hp

/-- `concrete`, projected onto a record slot's key walk. -/
theorem concrete_record_keys {as : List Atom} {ma : List (FieldKey × CompactTy)} {L v f c}
    (h : concrete (.mk as (some (ma, L)) v f c wd) = true) :
    wellFormedKeys ma (ma.map Prod.fst) = true ∧ kindResolvedKeys ma (ma.map Prod.fst) = true := by
  simp only [concrete, Bool.and_eq_true] at h
  obtain ⟨hw, hk⟩ := h
  rw [wellFormed.eq_def] at hw
  rw [kindResolved.eq_def] at hk
  simp only [Bool.and_eq_true] at hw hk
  exact ⟨hw.1.1.1.1.1, hk.1.1⟩

/-- `concrete`, projected onto a variant slot's key walk. -/
theorem concrete_variant_keys {as : List Atom} {ma : List (FieldKey × CompactTy)} {r f c}
    (h : concrete (.mk as r (some ma) f c wd) = true) :
    wellFormedKeys ma (ma.map Prod.fst) = true ∧ kindResolvedKeys ma (ma.map Prod.fst) = true := by
  simp only [concrete, Bool.and_eq_true] at h
  obtain ⟨hw, hk⟩ := h
  rw [wellFormed.eq_def] at hw
  rw [kindResolved.eq_def] at hk
  simp only [Bool.and_eq_true] at hw hk
  exact ⟨hw.1.1.2.1, hk.1.2⟩

/-- `concrete`, projected onto a function slot. One domain is the slot's type now, so this only
splits the two invariants: `wellFormed` rules out `conflict`, `kindResolved` rules out `unknown`. -/
theorem concrete_fun {as : List Atom} {k : KindMerge} {d cod : CompactTy} {c}
    (h : concrete (.mk as none none (some (k, d, cod)) c wd) = true) :
    concrete d = true ∧ concrete cod = true ∧ (k = .data ∨ k = .compute) := by
  simp only [concrete, Bool.and_eq_true] at h
  obtain ⟨hw, hk⟩ := h
  rw [wellFormed.eq_def] at hw
  rw [kindResolved.eq_def] at hk
  simp only [Bool.and_eq_true] at hw hk
  obtain ⟨⟨-, hwf⟩, -⟩ := hw
  obtain ⟨-, hkf⟩ := hk
  simp only [bne_iff_ne, ne_eq] at hwf
  simp only [Bool.or_eq_true, beq_iff_eq] at hkf
  refine ⟨?_, ?_, hkf.1.1⟩
  · simp only [concrete, Bool.and_eq_true]
    exact ⟨hwf.1.2, hkf.1.2⟩
  · simp only [concrete, Bool.and_eq_true]
    exact ⟨hwf.2, hkf.2⟩

/-! ## The lemma, assembled

Fuel on the summed size, symmetric because the function case applies the hypothesis to its domains
in both directions. Materializing pins each position to one of four shapes (`coalesce_shape`), and
`absorbedBy` refutes every pairing of different
ones, so each surviving case is the matching slot's. -/

theorem coalesce_monotone (T : Theory) : ∀ (n : Nat) (pol : Bool) (a b : CompactTy),
    sizeOf a + sizeOf b < n →
    concrete a = true → concrete b = true → DataAgree pol a b = true → absorbedBy pol a b →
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
        kindResolvedKeys ma (ma.map Prod.fst) = true →
        kindResolvedKeys mb (mb.map Prod.fst) = true →
        DataAgreeKeys pol ma mb (ma.map Prod.fst) = true →
        sizeOf ma + sizeOf mb < n →
        ∀ k v w tv tw, ma.lookup k = some v → mb.lookup k = some w → absorbedBy pol v w →
          coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) →
          Bounded T pol tv tw := by
      intro ma mb hwa hwb hka hkb hda hsz k v w tv tw hv hw hlevw hcv hcw
      have hsv := lookup_sizeOf hv
      have hsw := lookup_sizeOf hw
      refine ih pol v w (by omega) ?_ ?_ ?_ hlevw tv tw hcv hcw
      · simp only [concrete, Bool.and_eq_true]
        exact ⟨wfKeys_iff.mp hwa k (mem_keys_of_lookup hv) v hv,
          kindResolvedKeys_iff.mp hka k (mem_keys_of_lookup hv) v hv⟩
      · simp only [concrete, Bool.and_eq_true]
        exact ⟨wfKeys_iff.mp hwb k (mem_keys_of_lookup hw) w hw,
          kindResolvedKeys_iff.mp hkb k (mem_keys_of_lookup hw) w hw⟩
      · exact DataAgreeKeys_iff.mp hda k (mem_keys_of_lookup hv) v w hv hw
    rcases coalesce_shape pol ha with
        ⟨hane, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨ma, La⟩, rfl⟩, rfl, rfl⟩ | ⟨rfl, rfl, ⟨ma, rfl⟩, rfl⟩
      | ⟨rfl, rfl, rfl, ⟨ga, rfl⟩⟩ <;>
      rcases coalesce_shape pol hb with
          ⟨hbne, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨mb, Lb⟩, rfl⟩, rfl, rfl⟩ | ⟨rfl, rfl, ⟨mb, rfl⟩, rfl⟩
        | ⟨rfl, rfl, rfl, ⟨gb, rfl⟩⟩
    · simp only [concrete, Bool.and_eq_true] at hga hgb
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
      have hsz : sizeOf ma + sizeOf mb < n := by
        simp at hfuel
        omega
      simp only [concrete, Bool.and_eq_true] at hga hgb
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
      have hsz : sizeOf ma + sizeOf mb < n := by
        simp at hfuel
        omega
      simp only [concrete, Bool.and_eq_true] at hga hgb
      exact coalesce_monotone_variant T pol hga.1 hgb.1
        (hkeyed ma mb hwka hwkb hkka hkkb hda hsz) hle ha hb
    · exact absurd hle (fun h => absorbedBy_variant_absurd h)
    · exact absurd hle (fun h => absorbedBy_fun_absurd h)
    · exact absurd hle (fun h => absorbedBy_fun_absurd h)
    · exact absurd hle (fun h => absorbedBy_fun_absurd h)
    · obtain ⟨k₁, d₁, cod₁⟩ := ga
      obtain ⟨k₂, d₂, cod₂⟩ := gb
      obtain ⟨hgd₁, hgc₁, hk₁⟩ := concrete_fun hga
      obtain ⟨hgd₂, hgc₂, hk₂⟩ := concrete_fun hgb
      simp only [DataAgree, Bool.and_eq_true] at hagree
      obtain ⟨-, ⟨⟨hkind, hdd⟩, hddrev⟩, hdc⟩ := hagree
      have ihd : ∀ (x y : CompactTy) (tx ty' : Ty), ((x = d₁ ∧ y = d₂) ∨ (x = d₂ ∧ y = d₁)) →
          absorbedBy (!pol) x y → coalesce (!pol) x = .ok (some tx) →
          coalesce (!pol) y = .ok (some ty') → Bounded T (!pol) tx ty' := by
        intro x y tx ty' hxy hlexy hcx hcy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ih (!pol) x y (by simp at hfuel; omega) hgd₁ hgd₂ hdd hlexy tx ty' hcx hcy
        · exact ih (!pol) x y (by simp at hfuel; omega) hgd₂ hgd₁ hddrev hlexy tx ty' hcx hcy
      have ihc : ∀ (tx ty' : Ty), absorbedBy pol cod₁ cod₂ →
          coalesce pol cod₁ = .ok (some tx) → coalesce pol cod₂ = .ok (some ty') →
          Bounded T pol tx ty' := by
        intro tx ty' hlec hcx hcy
        exact ih pol cod₁ cod₂ (by simp at hfuel; omega) hgc₁ hgc₂ hdc hlec tx ty' hcx hcy
      -- `DataAgree` states the domain edge at both polarities now, so the hypothesis is
      -- read straight off it.
      have hagr : k₁ = KindMerge.data → equiv d₁ d₂ = true := by
        intro hkd
        subst hkd
        simpa using hkind
      simp only [concrete, Bool.and_eq_true] at hga hgb
      exact coalesce_monotone_fun T pol hga.1 hgb.1 hk₁ hk₂ hagr ihd ihc hle ha hb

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

/-- A function slot materializes to a function type with the position's refinements attached. -/
theorem coalesce_fun_isFn (pol : Bool) {g : KindMerge × CompactTy × CompactTy}
    {c : Option (List Predicate)} {ty : Ty}
    (h : coalesce pol (.mk [] none none (some g) c wd) = .ok (some ty)) :
    ∃ kf dt ct, ty = attachRefinements (.fn none kf dt ct) c := by
  obtain ⟨k, d, cod⟩ := g
  cases k with
  | data =>
    obtain ⟨dt, ct, -, -, rfl⟩ := coalesce_fun_data_ok pol h
    exact ⟨_, _, _, rfl⟩
  | compute =>
    obtain ⟨dt, ct, -, -, rfl⟩ := coalesce_fun_compute_ok pol h
    exact ⟨_, _, _, rfl⟩
  | unknown =>
    obtain ⟨dt, ct, -, -, rfl⟩ := coalesce_fun_unknown_ok pol h
    exact ⟨_, _, _, rfl⟩
  | conflict =>
    rw [coalesce_fun_only, funShapes] at h
    rcases hc : coalesce pol cod with e | o <;> simp [hc, Bind.bind, Except.bind] at h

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
    sizeOf a + sizeOf b < n → wellFormed a = true → wellFormed b = true → absorbedBy pol a b →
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
      have hsz : sizeOf ma + sizeOf mb < n := by
        simp at hfuel
        omega
      refine coalesce_monotone_record_by shapeBelow_productRel Ty.hasPath_of_shapeBelow T pol
        hwa hwb (fun k v w tv tw hv hw hlevw hcv hcw => ?_) hle ha hb
      have hsv := lookup_sizeOf hv
      have hsw := lookup_sizeOf hw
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
theorem coalesce_monotone_at_of_monotone (pol : Bool) (a b : CompactTy) (hga : concrete a = true)
    (hgb : concrete b = true) (hda : DataAgree pol a b = true) : CoalesceMonotoneAt pol a b = true
      := by
  rw [CoalesceMonotoneAt]
  split
  · rename_i hle
    split
    · rename_i ta tb hca hcb
      exact subtypeCheck_of_bounded (coalesce_monotone Theory.free (sizeOf a + sizeOf b + 1) pol a b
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
theorem merge_is_a_bound (pol : Bool) (a b : CompactTy) (hga : concrete a = true)
    (hgb : concrete b = true)
    (hgm : concrete (merge pol a b) = true)
    (hda : DataAgree pol a (merge pol a b) = true)
    (hdb : DataAgree pol b (merge pol a b) = true) :
    MergeIsBoundAt pol a b = true := by
  have hwa : wellFormed a = true := by
    simp only [concrete, Bool.and_eq_true] at hga
    exact hga.1
  have hwb : wellFormed b = true := by
    simp only [concrete, Bool.and_eq_true] at hgb
    exact hgb.1
  exact merge_is_a_bound_of_monotone pol a b hwa hwb
    (coalesce_monotone_at_of_monotone pol a (merge pol a b) hga hgm hda)
    (coalesce_monotone_at_of_monotone pol b (merge pol a b) hgb hgm hdb)

/-- **The merge is a bound in every theory.** Monotonicity holds in every theory `T`
(`coalesce_monotone`), and both operands are below the merge in the order the merge induces. -/
theorem merge_is_a_bound_in (T : Theory) (pol : Bool) (a b : CompactTy)
    (hga : concrete a = true) (hgb : concrete b = true) (hgm : concrete (merge pol a b) = true)
    (hda : DataAgree pol a (merge pol a b) = true) (hdb : DataAgree pol b (merge pol a b) = true)
    {ta tb tm : Ty} (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm)) :
    if pol then Subtyping T ta tm ∧ Subtyping T tb tm
    else Subtyping T tm ta ∧ Subtyping T tm tb := by
  have hwa : wellFormed a = true := by
    simp only [concrete, Bool.and_eq_true] at hga
    exact hga.1
  have hwb : wellFormed b = true := by
    simp only [concrete, Bool.and_eq_true] at hgb
    exact hgb.1
  have h1 := coalesce_monotone T (sizeOf a + sizeOf (merge pol a b) + 1) pol a (merge pol a b)
    (by omega) hga hgm hda (absorbedBy_merge_left pol a b hwa) ta tm ha hm
  have h2 := coalesce_monotone T (sizeOf b + sizeOf (merge pol a b) + 1) pol b (merge pol a b)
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
theorem merge_is_least_position (pol : Bool) (a b u : CompactTy) (hgu : concrete u = true)
    (hgm : concrete (merge pol a b) = true)
    (hdm : DataAgree pol (merge pol a b) u = true)
    (hau : absorbedBy pol a u) (hbu : absorbedBy pol b u)
    {tm tu : Ty} (hm : coalesce pol (merge pol a b) = .ok (some tm))
    (hu : coalesce pol u = .ok (some tu)) :
    (if pol then subtypeCheck freeAsk tm tu else subtypeCheck freeAsk tu tm) = true :=
  subtypeCheck_of_bounded (coalesce_monotone Theory.free (sizeOf (merge pol a b) + sizeOf u + 1)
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
  kinds.flatMap fun k => doms.map fun d => .mk [] none none (some (k, d, intPosition)) (some []) none

private def sample : List CompactTy := leaves ++ funs

/-- Every gated pair of the sample, at both polarities. -/
def cases (gate : CompactTy → Bool) : List (Bool × CompactTy × CompactTy) :=
  [true, false].flatMap fun pol =>
    sample.flatMap fun a =>
      sample.filterMap fun b =>
        if gate a && gate b then some (pol, a, b) else none

/-- A pair the walk produces passes the gate, by construction. -/
theorem mem_cases {gate : CompactTy → Bool} {pol : Bool} {a b : CompactTy}
    (h : (pol, a, b) ∈ cases gate) : gate a = true ∧ gate b = true := by
  simp only [cases, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨p, hp, x, hx, y, hy, hxy⟩ := h
  by_cases hg : (gate x && gate y) = true
  · rw [if_pos hg] at hxy
    cases hxy
    exact ⟨(Bool.and_eq_true _ _).mp hg |>.1, (Bool.and_eq_true _ _).mp hg |>.2⟩
  · rw [if_neg hg] at hxy
    cases hxy

private def failures (gate : CompactTy → Bool) : List (Bool × CompactTy × CompactTy) :=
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
  pool.any fun t => if pol then subtypeCheck freeAsk ta t && subtypeCheck freeAsk tb t
                    else subtypeCheck freeAsk t ta && subtypeCheck freeAsk t tb

/-- The guarded soundness half: where a bound exists, the merge is one. -/
def MergeIsBoundGuarded (pol : Bool) (a b : CompactTy) : Bool :=
  match coalesce pol a, coalesce pol b, coalesce pol (merge pol a b) with
  | .ok (some ta), .ok (some tb), .ok (some tm) =>
      !hasBound pol ta tb ||
        (if pol then subtypeCheck freeAsk ta tm && subtypeCheck freeAsk tb tm
         else subtypeCheck freeAsk tm ta && subtypeCheck freeAsk tm tb)
  | _, _, _ => true

/-- Leastness against every candidate: a bound of both operands bounds the merge. It has no
existence guard, since the quantifier is over candidates that already bound both.
`merge_is_least_type` states it in general, under its hypotheses
(`MaterializedMergeIsTheLeastBound.lean`); over this sample it is evaluated. -/
def MergeIsLeastAt (pol : Bool) (a b : CompactTy) : Bool :=
  match coalesce pol a, coalesce pol b, coalesce pol (merge pol a b) with
  | .ok (some ta), .ok (some tb), .ok (some tm) =>
      pool.all fun t =>
        if pol then !(subtypeCheck freeAsk ta t && subtypeCheck freeAsk tb t) || subtypeCheck freeAsk tm t
        else !(subtypeCheck freeAsk t ta && subtypeCheck freeAsk t tb) || subtypeCheck freeAsk t tm
  | _, _, _ => true

private def guardedFailures : List (Bool × CompactTy × CompactTy) :=
  (cases concrete).filter fun (pol, a, b) => !MergeIsBoundGuarded pol a b

private def monotoneFailures (gate : CompactTy → Bool) : List (Bool × CompactTy × CompactTy) :=
  (cases gate).filter fun (pol, a, b) => !CoalesceMonotoneAt pol a b

/-! ## What the sample measures

Three statements, each `#guard`ed over the sample, and the two hypotheses each
pinned by the counterexample that forces it. -/

-- Coverage: a change that shrinks the sample shows up here rather than as a
-- silently easier check.
private def provedCovered : List (Bool × CompactTy × CompactTy) :=
  (cases concrete).filter fun (pol, a, b) =>
    concrete (merge pol a b) && DataAgree pol a (merge pol a b)
      && DataAgree pol b (merge pol a b)

-- These cases satisfy the theorem's concrete-merge and operand-to-merge
-- domain-agreement hypotheses. The remaining cases are outside that theorem.
#guard (provedCovered).length == 2108
#guard (provedCovered.filter fun (pol, a, b) => !MergeIsBoundAt pol a b).isEmpty

#guard (cases wellFormed).length == 3200
#guard (cases concrete).length == 2312

-- Finite-pool guarded soundness, not an unrestricted existence theorem.
-- The sample's leastness assertion is evaluated in `MaterializedMergeIsTheLeastBound.lean`.
#guard guardedFailures.isEmpty

-- Unguarded data-domain disagreement fails at both polarities.
-- The guards below pin the sample's counts; they do not measure Rust reachability.
#guard (failures concrete).length == 8
#guard (monotoneFailures concrete).length == 4
#guard !MergeIsBoundAt false
  (.mk [] none none (some (.data, .mk [.prim .int] none none none (some []) none, intPosition))
    (some []) none)
  (.mk [] none none
    (some (.data, .mk [.prim .int] none none none (some [.elem]) none, intPosition)) (some []) none)
#guard MergeIsBoundGuarded false
  (.mk [] none none (some (.data, .mk [.prim .int] none none none (some []) none, intPosition))
    (some []) none)
  (.mk [] none none
    (some (.data, .mk [.prim .int] none none none (some [.elem]) none, intPosition)) (some []) none)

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
  (.mk [] none none (some (.data, intPosition, intPosition)) (some []) none)
  (.mk [] none none (some (.unknown, intPosition, intPosition)) (some []) none)

-- These invariant data domains have no shared lower bound in the candidate pool.
-- The model does not introduce a dependent sum to reconcile them.
#guard !MergeIsBoundAt false
  (.mk [] none none
    (some (.data, .mk [] (some ([(.name "a", intPosition)], [[]])) none none (some []) none,
      intPosition))
    (some []) none)
  (.mk [] none none
    (some (.data,
      .mk [] (some ([(.name "a", intPosition), (.name "b", boolPosition)], [[]])) none none
        (some []) none,
        intPosition))
    (some []) none)
#guard MergeIsBoundGuarded false
  (.mk [] none none
    (some (.data, .mk [] (some ([(.name "a", intPosition)], [[]])) none none (some []) none,
      intPosition))
    (some []) none)
  (.mk [] none none
    (some (.data,
      .mk [] (some ([(.name "a", intPosition), (.name "b", boolPosition)], [[]])) none none
        (some []) none,
        intPosition))
    (some []) none)

end CompactTy
end CclFormal
