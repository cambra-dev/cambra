import CclFormal.Subtyping

/-!
# The executable concrete subtype checker

`subtypeCheck ask Δ` is the Bool-valued decision procedure for `Subtyping Δ`, and the executable
half of the subtype differential oracle (`subtypeCheck` vs `constrain_subtype` on concrete pairs).
`structCheck` mirrors `constrain_go`'s concrete control flow. `withinCheck` asks one question per
frame: whether the lhs's lifted refinements entail what the deficit leaves of the rhs's lifted
refinements and range demands, at the lhs's leaves. `ask` answers it (`Ask`), as the solver answers
it for the Rust. Soundness against `Subtyping T`, for an `ask` that answers `true` only where `T`
entails, and completeness, for one that decides `T`, are proved in
`CclFormal/SubtypeCheckDecidesSubtyping.lean`, so the relation is decidable in every theory a check
can ask. The `#guard`s below ask the free theory (`freeAsk`), so each is a fact about
`Subtyping Theory.free`.
-/

namespace CclFormal

/-- Bool form of `kindOk`. -/
def kindOkBool : FunKind → FunKind → Bool
  | .compute, .compute => true
  | .data, .data => true
  | _, _ => false

/-- The demand the leaf `0..𝑛` at `π` puts on a wider leaf: `range_bound 𝑛` read at `π`. -/
def rangeBoundAt (π : Path) (n : Nat) : List Predicate := (rangeBound n).map (·.lift π)

mutual

/-- The range demands of `rhs` on `lhs`, both at the path `π`: the bound of each rhs range leaf
whose lhs leaf is wider, read at the root. -/
def rangeDemandsAt (π : Path) (lhs rhs : Ty) : List Predicate :=
  match lhs, rhs with
  | .refined b _, r => rangeDemandsAt π b r
  | l, .refined b _ => rangeDemandsAt π l b
  | .base .int, .uintRange n => rangeBoundAt π n
  | .uintRange m, .uintRange n => if n < m then rangeBoundAt π n else []
  | .tuple a, .tuple b => rangeDemandsSeq π 0 a b
  | .tuple a, .openTuple b => rangeDemandsSeq π 0 a b
  | .openTuple a, .openTuple b => rangeDemandsSeq π 0 a b
  | .record a, .record b => rangeDemandsFields π a b
  | _, _ => []
termination_by sizeOf lhs + sizeOf rhs

/-- The range demands of the positions `b` on `a`, the first at position `i`. -/
def rangeDemandsSeq (π : Path) (i : Nat) (a b : List Ty) : List Predicate :=
  match a, b with
  | t0 :: a', t1 :: b' => rangeDemandsAt (π ++ [.idx i]) t0 t1 ++ rangeDemandsSeq π (i + 1) a' b'
  | _, _ => []
termination_by sizeOf a + sizeOf b

/-- The range demands of the fields `b` on the fields of `a` it names. -/
def rangeDemandsFields (π : Path) (a b : List (String × Ty)) : List Predicate :=
  match b with
  | [] => []
  | (n, t1) :: rest =>
      (match _h : lookupBy a n with
        | some t0 => rangeDemandsAt (π ++ [.name n]) t0 t1
        | none => []) ++
      rangeDemandsFields π a rest
termination_by sizeOf a + sizeOf b
decreasing_by
  all_goals simp_wf
  · have := lookupBy_sizeOf _h
    omega
  · omega

end

/-- A range bound reads no binder. -/
theorem rangeBoundAt_relocate (ρ : Nat → Loc) (π : Path) (n : Nat) :
    (rangeBoundAt π n).map (·.relocate ρ) = rangeBoundAt π n := by
  simp [rangeBoundAt, rangeBound, geZero, ltBound, Predicate.lift, Predicate.relocate,
    Predicate.relocate_atPath]

mutual

/-- A range demand reads no binder, so every context reads it as it is. -/
theorem rangeDemandsAt_relocate (ρ : Nat → Loc) (π : Path) (lhs rhs : Ty) :
    (rangeDemandsAt π lhs rhs).map (·.relocate ρ) = rangeDemandsAt π lhs rhs := by
  rw [rangeDemandsAt.eq_def]
  split
  · exact rangeDemandsAt_relocate ρ π _ _
  · exact rangeDemandsAt_relocate ρ π _ _
  · exact rangeBoundAt_relocate ρ π _
  · split
    · exact rangeBoundAt_relocate ρ π _
    · rfl
  · exact rangeDemandsSeq_relocate ρ π 0 _ _
  · exact rangeDemandsSeq_relocate ρ π 0 _ _
  · exact rangeDemandsSeq_relocate ρ π 0 _ _
  · exact rangeDemandsFields_relocate ρ π _ _
  · rfl
termination_by sizeOf lhs + sizeOf rhs
decreasing_by
  all_goals try subst_vars
  all_goals simp_wf
  all_goals omega

theorem rangeDemandsSeq_relocate (ρ : Nat → Loc) (π : Path) (i : Nat) (a b : List Ty) :
    (rangeDemandsSeq π i a b).map (·.relocate ρ) = rangeDemandsSeq π i a b := by
  rw [rangeDemandsSeq.eq_def]
  split
  · rw [List.map_append, rangeDemandsAt_relocate ρ _ _ _, rangeDemandsSeq_relocate ρ π _ _ _]
  · rfl
termination_by sizeOf a + sizeOf b
decreasing_by
  all_goals try subst_vars
  all_goals simp_wf
  all_goals omega

theorem rangeDemandsFields_relocate (ρ : Nat → Loc) (π : Path) (a b : List (String × Ty)) :
    (rangeDemandsFields π a b).map (·.relocate ρ) = rangeDemandsFields π a b := by
  rw [rangeDemandsFields.eq_def]
  split
  · rfl
  · rename_i n t1 rest
    rw [List.map_append, rangeDemandsFields_relocate ρ π a rest]
    split
    · rename_i t0 hlk
      have := lookupBy_sizeOf hlk
      rw [rangeDemandsAt_relocate ρ _ _ _]
    · rfl
termination_by sizeOf a + sizeOf b
decreasing_by
  all_goals try subst_vars
  all_goals simp_wf
  all_goals omega

end
/-- What the deficit leaves out is entailed, so entailing the deficit is entailing every demand. -/
theorem Theory.entails_deficit_iff {T : Theory} {Δ : List Binder} {t : Ty}
    {H D : List Predicate} : T.Entails Δ t H (deficit H D) ↔ T.Entails Δ t H D := by
  constructor
  · intro h p hΔ hp hH
    have hd := h p hΔ hp hH
    rw [Predicate.allHold_relocate, Predicate.allHold_iff] at hH hd ⊢
    intro r hr
    by_cases hrd : r ∈ deficit H D
    · exact hd r hrd
    · have hsup : deficit H [r] = [] := by
        simp only [deficit, List.filter_cons, List.filter_nil]
        have : ¬ (!(H.contains r || entailsStructurally H r)) = true := by
          intro hc
          exact hrd (List.mem_filter.mpr ⟨hr, hc⟩)
        simp only [this, Bool.false_eq_true, ite_false]
      have := CoherentEntails_of_deficit_eq_nil hsup _ (T.coherent_relocate p _)
        ((Predicate.allHold_iff _ _).mpr hH)
      simpa [Predicate.allHold] using this
  · intro h p hΔ hp hH
    have hd := h p hΔ hp hH
    rw [Predicate.allHold_relocate, Predicate.allHold_iff] at hd ⊢
    intro r hr
    exact hd r (List.mem_filter.mp hr).1

variable (ask : Ask)

/-- The semantic part of an edge, in the context `Δ`: the lhs's whole lifted description entails
the rhs's lifted refinements and its range demands. The deficit under that whole description
decides first (`constrain.rs :: supplied`), and the theory only where it leaves a demand. -/
def withinCheck (Δ : List Binder) (lhs rhs : Ty) : Bool :=
  let H := lhs.liftedRefinements []
  let d := deficit H (rhs.liftedRefinements [] ++ rangeDemandsAt [] lhs rhs)
  d.isEmpty || ask Δ lhs H d

mutual

/-- Decide `Subtyping Δ lhs rhs`: the structural walk as an edge of its own, and the edge's semantic
question. -/
def subtypeCheck (Δ : List Binder) (lhs rhs : Ty) : Bool :=
  structCheck Δ none lhs rhs && withinCheck ask Δ lhs rhs
termination_by (sizeOf lhs + sizeOf rhs, 3)

/-- Decide `StructurallyBelow Δ m lhs rhs`: `constrain_go`'s concrete fragment, on the two sides
with their refinement layers peeled. A product's parts are judged in its context (`productCheck`),
whose root is the lhs with its layers; every other pair is compared by `leafCheck`. -/
def structCheck (Δ : List Binder) (m : Option Path) (lhs rhs : Ty) : Bool :=
  if lhs.peel.1.isProduct then productCheck Δ m lhs lhs.peel.1 rhs.peel.1
  else leafCheck Δ lhs.peel.1 rhs.peel.1
termination_by (sizeOf lhs + sizeOf rhs, 2)
decreasing_by
  all_goals
    simp_wf
    have h1 := Ty.peel_fst_sizeOf_le lhs
    have h2 := Ty.peel_fst_sizeOf_le rhs
    omega

/-- The product arms of `structCheck`, on the peeled sides `a` and `b` of the lhs `x`: widths, keys,
and each part in the product's context. -/
def productCheck (Δ : List Binder) (m : Option Path) (x : Ty) (a b : Ty) : Bool :=
  match a, b with
  | .tuple as, .tuple bs => as.length == bs.length && structSeq Δ m x 0 as bs
  | .tuple as, .openTuple bs => structSeq Δ m x 0 as bs
  | .openTuple as, .openTuple bs => structSeq Δ m x 0 as bs
  | .record as, .record bs => structFields Δ m x as bs
  | _, _ => false
termination_by (sizeOf a + sizeOf b, 1)

/-- The arms of `structCheck` on peeled sides other than products. Concrete types are closed, so
there are no morphisms to thread: codomains compare directly, with the binder in the rhs's domain. -/
def leafCheck (Δ : List Binder) (a b : Ty) : Bool :=
  match a, b with
  | .base a, .base b => a == b
  | .uintRange _, .uintRange _ => true
  | .uintRange _, .base .int => true
  | .base .int, .uintRange _ => true
  | .dataSource a, .dataSource b => a == b
  | .txn, .txn => true
  | .fn _ k0 d0 c0, .fn _ k1 d1 c1 =>
      kindOkBool k0 k1 &&
      (if k0 == .data && k1 == .data then
        subtypeCheck Δ d1 d0 && subtypeCheck Δ d0 d1
      else
        subtypeCheck Δ d1 d0) &&
      subtypeCheck (.dom d1 :: Δ) c0 c1
  | .variant as, .variant bs => subtypeTags Δ bs as
  | _, _ => false
termination_by (sizeOf a + sizeOf b, 1)

/-- Tuple positions from `𝑖` on, in demand (rhs) order: every position `b` lists exists in `a` and
is below it, judged with its earlier positions bound. The closed-tuple arm adds the equal-width
check. -/
def structSeq (Δ : List Binder) (m : Option Path) (x : Ty) (i : Nat) (a b : List Ty) : Bool :=
  match a, b with
  | _, [] => true
  | [], _ :: _ => false
  | t0 :: a', t1 :: b' =>
      structCheck (positionContext Δ x m i) (partMode m (.idx i)) t0 t1 &&
      structSeq Δ m x (i + 1) a' b'
termination_by (sizeOf a + sizeOf b, 0)

/-- Record fields the rhs demands, looked up find-first in the lhs. -/
def structFields (Δ : List Binder) (m : Option Path) (x : Ty) (a : List (String × Ty))
    (b : List (String × Ty)) : Bool :=
  match b with
  | [] => true
  | (n, t1) :: rest =>
      (match _h : lookupBy a n with
        | some t0 => structCheck (partsContext Δ x m) (partMode m (.name n)) t0 t1
        | none => false) &&
      structFields Δ m x a rest
termination_by (sizeOf a + sizeOf b, 0)
decreasing_by
  all_goals simp_wf
  · have := lookupBy_sizeOf _h
    left
    omega
  · left
    omega

/-- Variant tags the lhs may produce, looked up find-first in the rhs: each payload below the rhs
one as an edge of its own. -/
def subtypeTags (Δ : List Binder) (b a : List (FieldKey × Ty)) : Bool :=
  match a with
  | [] => true
  | (k, t0) :: rest =>
      (match _h : lookupBy b k with
        | some t1 => subtypeCheck Δ t0 t1
        | none => false) &&
      subtypeTags Δ b rest
termination_by (sizeOf b + sizeOf a, 0)
decreasing_by
  all_goals simp_wf
  · have := lookupBy_sizeOf _h
    left
    omega
  · left
    omega

end

/-!
## Executable spec examples

One `#guard` per adjudicated behavior (see `formal/design.md`, "The declarative subtype relation") —
the checker refusing to build is the cheapest regression net for the rules' shape.
-/

/- `{Int | p} <: Int` — dropping a refinement is subsumption. -/
#guard subtypeCheck freeAsk [] (.refined (.base .int) [.elem]) (.base .int) = true

/- `Int ⊀ {Int | p}` — a refinement the theory does not prove of every `Int` cannot be conjured
(that is `Restrict`). -/
#guard subtypeCheck freeAsk [] (.base .int) (.refined (.base .int) [.elem]) = false

/- A disjunction is entailed by each disjunct, and entails neither: `{Int | a} <: {Int | a or b}`,
`{Int | a or b} ⊀ {Int | a}`. -/
#guard subtypeCheck freeAsk [] (.refined (.base .int) [.var "a"])
  (.refined (.base .int) [.binop "or" (.var "a") (.var "b")]) = true
#guard subtypeCheck freeAsk [] (.refined (.base .int) [.binop "or" (.var "a") (.var "b")])
  (.refined (.base .int) [.var "a"]) = false
/- A conjunction entails each conjunct, and an `or` distributes over it: `{Int | a and (b or c)}`
is below `{Int | (a and b) or (a and c)}`, which the deficit reads in disjunctive normal form. -/
#guard subtypeCheck freeAsk [] (.refined (.base .int) [.binop "and" (.var "a") (.var "b")])
  (.refined (.base .int) [.var "b"]) = true
#guard (deficit [.binop "and" (.var "a") (.binop "or" (.var "b") (.var "c"))]
  [.binop "or" (.binop "and" (.var "a") (.var "b")) (.binop "and" (.var "a") (.var "c"))]) = []
/- The deficit reads the bounds `__elem < 𝑛` by their order, at every base: `__elem < 1` supplies
`__elem < 2`, also spelled `2 > __elem`. -/
#guard (deficit [.binop "lt" .elem (.litInt 1)] [.binop "lt" .elem (.litInt 2)]) = []
#guard (deficit [.binop "lt" .elem (.litInt 1)] [.binop "gt" (.litInt 2) .elem]) = []
#guard (deficit [.binop "lt" .elem (.litInt 2)] [.binop "lt" .elem (.litInt 1)]).length = 1
#guard subtypeCheck freeAsk [] (.refined (.base .string) [.binop "lt" .elem (.litInt 1)])
  (.refined (.base .string) [.binop "lt" .elem (.litInt 2)]) = true
/- A held disjunct that requires `__elem` to equal two different literals holds of no value, so it
supplies every demand. -/
#guard (deficit [.binop "eq" .elem (.litStr "no"), .binop "eq" .elem (.litStr "yes")] [.var "a"])
  = []
#guard (deficit [.binop "or" (.binop "eq" .elem (.litInt 1)) (.var "b"),
  .binop "eq" .elem (.litInt 2)] [.var "b"]) = []
#guard subtypeCheck freeAsk []
  (.refined (.base .int) [.binop "and" (.var "a") (.binop "or" (.var "b") (.var "c"))])
  (.refined (.base .int)
    [.binop "or" (.binop "and" (.var "a") (.var "b")) (.binop "and" (.var "a") (.var "c"))]) = true

/- `{T | p} <: {U | p}` iff `T <: U` — the refined base is covariant:
`{{a, b} | p} <: {{a} | p}` by record width under the shared predicate. -/
#guard subtypeCheck freeAsk []
  (.refined (.record [("a", .base .int), ("b", .base .bool)]) [.elem])
  (.refined (.record [("a", .base .int)]) [.elem]) = true

/- A range is below every range including it: `[0,3) <: [0,4)` and not the reverse. -/
#guard subtypeCheck freeAsk [] (.uintRange 3) (.uintRange 4) = true
#guard subtypeCheck freeAsk [] (.uintRange 4) (.uintRange 3) = false
#guard subtypeCheck freeAsk [] (.uintRange 3) (.uintRange 3) = true
/- Every range is below `Int`, and `Int` is below no range. Refined, `Int` is below a range
only where the theory puts every value satisfying its refinements in the range, which the free
theory never does. -/
#guard subtypeCheck freeAsk [] (.uintRange 3) (.base .int) = true
#guard subtypeCheck freeAsk [] (.base .int) (.uintRange 3) = false
#guard subtypeCheck freeAsk [] (.refined (.base .int) [.elem]) (.uintRange 3) = false
/- An empty range has no value, so every refinement holds of it. -/
#guard subtypeCheck freeAsk [] (.uintRange 0) (.refined (.uintRange 0) [.elem]) = true

/- A refinement reads a product through paths, and a position's refinement is a fact about the
whole value: `({Int | __elem >= 1}, Int) <: {(Int, Int) | __elem.0 >= 0}`, and the reverse
direction with the refinement on the product. A bound on one position says nothing of another. -/
#guard subtypeCheck freeAsk []
  (.tuple [.refined (.base .int) [.binop "ge" .elem (.litInt 1)], .base .int])
  (.refined (.tuple [.base .int, .base .int]) [.binop "ge" (.proj .elem (.idx 0)) (.litInt 0)])
  = true
#guard subtypeCheck freeAsk []
  (.refined (.tuple [.base .int, .base .int]) [.binop "ge" (.proj .elem (.idx 0)) (.litInt 1)])
  (.tuple [.refined (.base .int) [.binop "ge" .elem (.litInt 0)], .base .int]) = true
#guard subtypeCheck freeAsk []
  (.refined (.tuple [.base .int, .base .int]) [.binop "ge" (.proj .elem (.idx 0)) (.litInt 1)])
  (.tuple [.base .int, .refined (.base .int) [.binop "ge" .elem (.litInt 0)]]) = false
/- A range position bounds the value at its path, and a product refinement bounding a position is
below the range there: `(0..3, Int) <: {(Int, Int) | __elem.0 < 3}`, and
`{(Int, Int) | __elem.0 >= 0 and __elem.0 < 3} <: (0..3, Int)` but not without the upper bound. -/
#guard subtypeCheck freeAsk []
  (.tuple [.uintRange 3, .base .int])
  (.refined (.tuple [.base .int, .base .int]) [.binop "lt" (.proj .elem (.idx 0)) (.litInt 3)])
  = true
#guard subtypeCheck freeAsk []
  (.refined (.tuple [.base .int, .base .int])
    [.binop "ge" (.proj .elem (.idx 0)) (.litInt 0),
      .binop "lt" (.proj .elem (.idx 0)) (.litInt 3)])
  (.tuple [.uintRange 3, .base .int]) = true
#guard subtypeCheck freeAsk []
  (.refined (.tuple [.base .int, .base .int]) [.binop "ge" (.proj .elem (.idx 0)) (.litInt 0)])
  (.tuple [.uintRange 3, .base .int]) = false
/- A position reads the positions before it as binders, nearest first: position 1 of
`(Int, {Int | #0 < __elem})` reads position 0 as `#0`, the dependent tuple `(𝑎: Int) × {Int | 𝑎 < __elem}`.
Read at the root, its refinement relates the two positions, so it is the product refinement
`__elem.0 < __elem.1` in either direction, and a plain pair is below neither. -/
#guard subtypeCheck freeAsk []
  (.refined (.tuple [.base .int, .base .int])
    [.binop "lt" (.proj .elem (.idx 0)) (.proj .elem (.idx 1))])
  (.tuple [.base .int, .refined (.base .int) [.binop "lt" (.piBound 0) .elem]]) = true
#guard subtypeCheck freeAsk []
  (.tuple [.base .int, .refined (.base .int) [.binop "lt" (.piBound 0) .elem]])
  (.refined (.tuple [.base .int, .base .int])
    [.binop "lt" (.proj .elem (.idx 0)) (.proj .elem (.idx 1))]) = true
#guard subtypeCheck freeAsk []
  (.tuple [.base .int, .base .int])
  (.tuple [.base .int, .refined (.base .int) [.binop "lt" (.piBound 0) .elem]]) = false
/- A nested tuple's positions read its own earlier positions: `((Int, {Int | #0 < __elem}), Int)`
reads position `.0.0` from position `.0.1`. -/
#guard subtypeCheck freeAsk []
  (.refined (.tuple [.tuple [.base .int, .base .int], .base .int])
    [.binop "lt" (.proj (.proj .elem (.idx 0)) (.idx 0)) (.proj (.proj .elem (.idx 0)) (.idx 1))])
  (.tuple [.tuple [.base .int, .refined (.base .int) [.binop "lt" (.piBound 0) .elem]],
    .base .int]) = true
/- A function in a position reads the earlier positions of the lhs tuple, refinement layers
included, one binder further out than its own: in `(Int, Int ⇒ {Int | #1 >= 0})` the codomain's
`#1` is position 0, which `({Int | __elem >= 1}, Int ⇒ Int)` bounds and `(Int, Int ⇒ Int)` does
not. -/
#guard subtypeCheck freeAsk []
  (.tuple [.refined (.base .int) [.binop "ge" .elem (.litInt 1)],
    .fn none .compute (.base .int) (.base .int)])
  (.tuple [.base .int, .fn none .compute (.base .int)
    (.refined (.base .int) [.binop "ge" (.piBound 1) (.litInt 0)])]) = true
#guard subtypeCheck freeAsk []
  (.refined (.tuple [.base .int, .fn none .compute (.base .int) (.base .int)])
    [.binop "ge" (.proj .elem (.idx 0)) (.litInt 1)])
  (.tuple [.base .int, .fn none .compute (.base .int)
    (.refined (.base .int) [.binop "ge" (.piBound 1) (.litInt 0)])]) = true
#guard subtypeCheck freeAsk []
  (.tuple [.base .int, .fn none .compute (.base .int) (.base .int)])
  (.tuple [.base .int, .fn none .compute (.base .int)
    (.refined (.base .int) [.binop "ge" (.piBound 1) (.litInt 0)])]) = false

/- Record fields read by name: `{a: {Int | __elem >= 2}, b: Int} <: {{a: Int} | __elem.a >= 1}`. -/
#guard subtypeCheck freeAsk []
  (.record [("a", .refined (.base .int) [.binop "ge" .elem (.litInt 2)]), ("b", .base .int)])
  (.refined (.record [("a", .base .int)]) [.binop "ge" (.proj .elem (.name "a")) (.litInt 1)])
  = true

/- Record width: more fields flow to fewer, never the reverse. -/
#guard subtypeCheck freeAsk []
  (.record [("a", .base .int), ("b", .base .bool)])
  (.record [("a", .base .int)]) = true
#guard subtypeCheck freeAsk []
  (.record [("a", .base .int)])
  (.record [("a", .base .int), ("b", .base .bool)]) = false

/- A tuple's width is part of its type: neither a wider nor a narrower closed tuple is below
another. -/
#guard subtypeCheck freeAsk [] (.tuple [.base .int, .base .bool]) (.tuple [.base .int]) = false
#guard subtypeCheck freeAsk [] (.tuple [.base .int]) (.tuple [.base .int, .base .bool]) = false
#guard subtypeCheck freeAsk [] (.tuple [.base .int, .base .bool]) (.tuple [.base .int, .base .bool]) = true

/- An open tuple is above every tuple listing at least its positions, open or closed, and below no
closed tuple. -/
#guard subtypeCheck freeAsk [] (.tuple [.base .int, .base .bool]) (.openTuple [.base .int]) = true
#guard subtypeCheck freeAsk [] (.openTuple [.base .int, .base .bool]) (.openTuple [.base .int]) = true
#guard subtypeCheck freeAsk [] (.openTuple [.base .int]) (.openTuple [.base .int, .base .bool]) = false
#guard subtypeCheck freeAsk [] (.openTuple [.base .int]) (.tuple [.base .int]) = false

/- Variant width is the dual: fewer tags flow to more. -/
#guard subtypeCheck freeAsk []
  (.variant [(.name "some", .base .int)])
  (.variant [(.name "some", .base .int), (.name "none", .base .unit)]) = true

/- The kinds relate by equality: neither a collection where a compute function is
demanded nor a compute function where a collection is demanded. -/
#guard subtypeCheck freeAsk []
  (.fn none .data (.uintRange 2) (.base .int))
  (.fn none .compute (.uintRange 2) (.base .int)) = false
#guard subtypeCheck freeAsk []
  (.fn none .compute (.uintRange 2) (.base .int))
  (.fn none .data (.uintRange 2) (.base .int)) = false
#guard subtypeCheck freeAsk []
  (.fn none .data (.uintRange 2) (.base .int))
  (.fn none .data (.uintRange 2) (.base .int)) = true

/- Compute domains are contravariant; **data-data domains are invariant**
(the domain *is* the data), so the same domain widening data-to-data fails. -/
#guard subtypeCheck freeAsk []
  (.fn none .compute (.record [("a", .base .int)]) (.base .int))
  (.fn none .compute (.record [("a", .base .int), ("b", .base .bool)])
    (.base .int)) = true
#guard subtypeCheck freeAsk []
  (.fn none .data (.record [("a", .base .int)]) (.base .int))
  (.fn none .data (.record [("a", .base .int), ("b", .base .bool)])
    (.base .int)) = false

/- Indices make α-canonicity structural: two α-variant
dependent function types are the *same* term — `(x: [0,3)) ⤇ {Int | __elem == #0}` and its `y`-spelt
twin both close to `piBound 0`, whatever the display
binder says. -/
#guard subtypeCheck freeAsk []
  (.fn (some "x") .data (.uintRange 3)
    (.refined (.base .int) [(.binop "eq" .elem (.piBound 0))]))
  (.fn (some "y") .data (.uintRange 3)
    (.refined (.base .int) [(.binop "eq" .elem (.piBound 0))])) = true

/- Injectivity: a reference to a *different* frame is a different index and
does not match — the silent specialization sharing indices exist to rule
out. -/
#guard subtypeCheck freeAsk []
  (.fn (some "x") .data (.uintRange 3)
    (.refined (.base .int) [(.binop "eq" .elem (.piBound 0))]))
  (.fn (some "y") .data (.uintRange 3)
    (.refined (.base .int) [(.binop "eq" .elem (.piBound 1))])) = false

/- A codomain is judged with its binder's value in the rhs's domain, so a codomain refinement
reading the binder holds where that domain makes it hold: under `(x: {Int | __elem >= 1})`,
`Int` is below `{Int | #0 >= 0}`. The rhs's domain decides, being the arguments both functions
accept, and with no bound on the binder the demand fails. -/
#guard subtypeCheck freeAsk []
  (.fn (some "x") .compute (.base .int) (.base .int))
  (.fn (some "x") .compute (.refined (.base .int) [.binop "ge" .elem (.litInt 1)])
    (.refined (.base .int) [.binop "ge" (.piBound 0) (.litInt 0)])) = true
#guard subtypeCheck freeAsk []
  (.fn (some "x") .compute (.base .int) (.base .int))
  (.fn (some "x") .compute (.base .int)
    (.refined (.base .int) [.binop "ge" (.piBound 0) (.litInt 0)])) = false
/- The binder's value is read through its positions as the element's is: under
`(x: ({Int | __elem < 5}, Int))`, `Int` is below `{Int | #0.0 < 6}`. An outer binder is one further
out inside a nested codomain. -/
#guard subtypeCheck freeAsk []
  (.fn (some "x") .compute (.tuple [.base .int, .base .int]) (.base .int))
  (.fn (some "x") .compute
    (.tuple [.refined (.base .int) [.binop "lt" .elem (.litInt 5)], .base .int])
    (.refined (.base .int) [.binop "lt" (.proj (.piBound 0) (.idx 0)) (.litInt 6)])) = true
#guard subtypeCheck freeAsk []
  (.fn (some "x") .compute (.refined (.base .int) [.binop "ge" .elem (.litInt 1)])
    (.fn (some "y") .compute (.base .int) (.base .int)))
  (.fn (some "x") .compute (.refined (.base .int) [.binop "ge" .elem (.litInt 1)])
    (.fn (some "y") .compute (.base .int)
      (.refined (.base .int) [.binop "ge" (.piBound 1) (.litInt 0)]))) = true
#guard subtypeCheck freeAsk []
  (.fn (some "x") .compute (.refined (.base .int) [.binop "ge" .elem (.litInt 1)])
    (.fn (some "y") .compute (.base .int) (.base .int)))
  (.fn (some "x") .compute (.refined (.base .int) [.binop "ge" .elem (.litInt 1)])
    (.fn (some "y") .compute (.base .int)
      (.refined (.base .int) [.binop "ge" (.piBound 0) (.litInt 0)]))) = false

/- A *free* reference (a `let`-bound name a refinement may keep) is a globally
unique name and compares structurally: same name matches, distinct names do
not. -/
#guard subtypeCheck freeAsk []
  (.fn (some "x") .data (.uintRange 3)
    (.refined (.base .int) [(.binop "eq" .elem (.var "n"))]))
  (.fn (some "y") .data (.uintRange 3)
    (.refined (.base .int) [(.binop "eq" .elem (.var "n"))])) = true
#guard subtypeCheck freeAsk []
  (.fn (some "x") .data (.uintRange 3)
    (.refined (.base .int) [(.binop "eq" .elem (.var "n"))]))
  (.fn (some "y") .data (.uintRange 3)
    (.refined (.base .int) [(.binop "eq" .elem (.var "m"))])) = false

/- No partition collapse: a `Variant` domain is below only a `Variant`
domain, so a fan-out-shaped supplier does not satisfy a plain-domain demand. The fan-out never
presents this pair — it is a `DisjointJoin` over the one
domain its arms share — so the relation needs no arm for it. -/
#guard subtypeCheck freeAsk []
  (.fn none .data
    (.variant [(.idx 0, .refined (.uintRange 3) [(.litInt 0)]),
               (.idx 1, .refined (.uintRange 3) [(.litInt 1)])])
    (.base .int))
  (.fn none .data (.uintRange 3) (.base .int)) = false

/- A chain whose two hops use different rules — contravariant record width at
each — composes: the executable face of `subtyping_trans_id`. The kind cannot be one
of the hops any more; it is fixed across the whole chain. -/
#guard subtypeCheck freeAsk []
  (.fn none .compute (.record [("a", .base .int)]) (.base .int))
  (.fn none .compute (.record [("a", .base .int), ("b", .base .bool)])
    (.base .int)) = true
#guard subtypeCheck freeAsk []
  (.fn none .compute (.record [("a", .base .int), ("b", .base .bool)])
    (.base .int))
  (.fn none .compute
    (.record [("a", .base .int), ("b", .base .bool), ("c", .base .unit)])
    (.base .int)) = true
#guard subtypeCheck freeAsk []
  (.fn none .compute (.record [("a", .base .int)]) (.base .int))
  (.fn none .compute
    (.record [("a", .base .int), ("b", .base .bool), ("c", .base .unit)])
    (.base .int)) = true

end CclFormal
