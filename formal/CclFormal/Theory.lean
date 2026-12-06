import CclFormal.Formula

/-!
# Theories: what a refinement predicate means

The subtype relation decides a refinement demand by entailment in a theory of the predicates. In
the Rust the theory is the SMT solver's: `constrain_refined` asks `smt_sub` whether the held
refinements entail the demanded ones and the bounds of the ranges a wider leaf meets. The model
leaves the theory a parameter, so the relation and its metatheory hold for every theory, and the
differential oracle supplies the answers the Rust's solver gave.

A theory reads a value through its paths: the tuple positions and record fields reached from the
root (`Path`, `Formula.lean`). A point gives a value at every path, to every binder of the context,
and to every free name a predicate reads. At each point an atomic predicate is true or false, and
`and` and `or` are interpreted as `Predicate.holds` reads them. Each point's atoms are coherent at
every path (`PathCoherent`): of the atoms about the value at a path, at most one `==` with a literal
holds, and a bound below `𝑚` that holds makes every wider bound hold. Each point carries an integer
at each path, `num`. At a path whose value is an `Int`, the atoms comparing the value there with an
integer literal read `num` as `Predicate.boundAt` does (`atom_boundAt`). The value at a path belongs
to a primitive base or not (`prim`), and to a range `0..𝑛` where it is an `Int` from 0 below `𝑛`
(`below`). Each point has a point reading its first binder's value as its element
(`Theory.binder`), where every atom holds as it does at the binder (`atom_binder`).

A type's **leaves** are the bases the theory reads, at their paths: a product's are its positions'
and fields', a refinement's are its base's, and every other type is one (`Ty.leaves`). A function, a
variant, a data source and `Txn` are leaves the theory reads nothing of. A type's **lifted
refinements** are its own and its positions' and fields' refinements, each read at the root
(`Ty.liftedRefinements`). A point is in a type where the value at each leaf's path belongs to the
leaf (`Theory.inBase`), and is a value of the type where it also satisfies the type's lifted
refinements (`Theory.inType`).

A relation is judged in a context `Δ` of binders, innermost first (`Binder`): a function's codomain
with its binder's value in the domain, a product's parts with the product edge's lhs, and a tuple's
position with its earlier positions. A point is in the context where each binder's value is a value
of its type (`Theory.inBinders`), and reads a type's refinements with each binder reference at the
location the context holds it (`Theory.inTypeIn`). `Within Δ x y` holds where every point in `Δ`
that is a value of `x` is a value of `y`. Rereading a point through binder locations
(`Theory.reread`) reads every atom as the point reads it with its binder references relocated
(`atom_reread`), so a relation judged in one context holds in another that reads it
(`Within.reread`).

Coherent entailment holds in every theory (`Theory.Entails.of_coherent`). `Theory.free` assigns
every atom freely within coherence except the comparisons read at integers, and entails least: a
derivation in it is one in every theory (`Theory.Entails.of_free`). It reads a binder's comparisons
at integers as it reads the element's, at the binder's locations (`Loc`), and its points are
coherent at every location (`LocCoherent`).
-/

namespace CclFormal

/-! ## Leaves and lifted refinements -/

mutual

/-- The leaves of `t`, which sits at the path `π`: each base the theory reads, at its path. A
product's leaves are its positions' and fields', a refinement's are its base's, and every other
type is a leaf. -/
def Ty.leaves (π : Path) : Ty → List (Path × Ty)
  | .refined b _ => Ty.leaves π b
  | .tuple ts => Ty.leavesSeq π 0 ts
  | .openTuple ts => Ty.leavesSeq π 0 ts
  | .record fs => Ty.leavesFields π fs
  | .base b => [(π, .base b)]
  | .uintRange n => [(π, .uintRange n)]
  | .dataSource s => [(π, .dataSource s)]
  | .txn => [(π, .txn)]
  | .fn n k d c => [(π, .fn n k d c)]
  | .variant ts => [(π, .variant ts)]

/-- The leaves of the positions `ts`, the first at position `i`. -/
def Ty.leavesSeq (π : Path) (i : Nat) : List Ty → List (Path × Ty)
  | [] => []
  | t :: ts => Ty.leaves (π ++ [.idx i]) t ++ Ty.leavesSeq π (i + 1) ts

/-- The leaves of the fields `fs`. -/
def Ty.leavesFields (π : Path) : List (String × Ty) → List (Path × Ty)
  | [] => []
  | (n, t) :: fs => Ty.leaves (π ++ [.name n]) t ++ Ty.leavesFields π fs

end

mutual

/-- The refinements of `t`, which sits at the path `π`, read at the root: its own, outermost layer
first, then its positions' and fields'. A function's, a variant's and a data source's components
are not paths, so their refinements are not among them. -/
def Ty.liftedRefinements (π : Path) : Ty → List Predicate
  | .refined b ps => ps.map (·.lift π) ++ Ty.liftedRefinements π b
  | .tuple ts => Ty.liftedRefinementsSeq π 0 ts
  | .openTuple ts => Ty.liftedRefinementsSeq π 0 ts
  | .record fs => Ty.liftedRefinementsFields π fs
  | .base _ | .uintRange _ | .dataSource _ | .txn | .fn .. | .variant _ => []

/-- The lifted refinements of the positions `ts` of the tuple at `π`, the first at position `i`.
Position `𝑖` reads its earlier positions at their paths (`Predicate.telescopeAt`). -/
def Ty.liftedRefinementsSeq (π : Path) (i : Nat) : List Ty → List Predicate
  | [] => []
  | t :: ts =>
      (Ty.liftedRefinements (π ++ [.idx i]) t).map (·.telescopeAt π i) ++
        Ty.liftedRefinementsSeq π (i + 1) ts

/-- The lifted refinements of the fields `fs`. -/
def Ty.liftedRefinementsFields (π : Path) : List (String × Ty) → List Predicate
  | [] => []
  | (n, t) :: fs => Ty.liftedRefinements (π ++ [.name n]) t ++ Ty.liftedRefinementsFields π fs

end

/-! ### Re-rooting

A type's leaves and lifted refinements at `π ++ σ` are those at `σ`, re-rooted at `π`: a component
reads at its own root what its product reads at the component's path. -/

mutual

theorem Ty.leaves_append (π σ : Path) : (t : Ty) →
    t.leaves (π ++ σ) = (t.leaves σ).map fun e => (π ++ e.1, e.2)
  | .refined b _ => by simp only [Ty.leaves]; exact Ty.leaves_append π σ b
  | .tuple ts => by simp only [Ty.leaves]; exact Ty.leavesSeq_append π σ 0 ts
  | .openTuple ts => by simp only [Ty.leaves]; exact Ty.leavesSeq_append π σ 0 ts
  | .record fs => by simp only [Ty.leaves]; exact Ty.leavesFields_append π σ fs
  | .base _ | .uintRange _ | .dataSource _ | .txn | .fn .. | .variant _ => by simp [Ty.leaves]

theorem Ty.leavesSeq_append (π σ : Path) (i : Nat) : (ts : List Ty) →
    Ty.leavesSeq (π ++ σ) i ts = (Ty.leavesSeq σ i ts).map fun e => (π ++ e.1, e.2)
  | [] => rfl
  | t :: ts => by
      have h := Ty.leaves_append π (σ ++ [.idx i]) t
      rw [← List.append_assoc] at h
      simp only [Ty.leavesSeq, List.map_append, h, Ty.leavesSeq_append π σ (i + 1) ts]

theorem Ty.leavesFields_append (π σ : Path) : (fs : List (String × Ty)) →
    Ty.leavesFields (π ++ σ) fs = (Ty.leavesFields σ fs).map fun e => (π ++ e.1, e.2)
  | [] => rfl
  | (n, t) :: fs => by
      have h := Ty.leaves_append π (σ ++ [.name n]) t
      rw [← List.append_assoc] at h
      simp only [Ty.leavesFields, List.map_append, h, Ty.leavesFields_append π σ fs]

end

mutual

theorem Ty.liftedRefinements_append (π σ : Path) : (t : Ty) →
    t.liftedRefinements (π ++ σ) = (t.liftedRefinements σ).map (·.lift π)
  | .refined b ps => by
      simp only [Ty.liftedRefinements, List.map_append, List.map_map,
        Ty.liftedRefinements_append π σ b]
      congr 1
      exact List.map_congr_left fun q _ => (Predicate.lift_lift π σ q).symm
  | .tuple ts => by
      simp only [Ty.liftedRefinements]; exact Ty.liftedRefinementsSeq_append π σ 0 ts
  | .openTuple ts => by
      simp only [Ty.liftedRefinements]; exact Ty.liftedRefinementsSeq_append π σ 0 ts
  | .record fs => by
      simp only [Ty.liftedRefinements]; exact Ty.liftedRefinementsFields_append π σ fs
  | .base _ | .uintRange _ | .dataSource _ | .txn | .fn .. | .variant _ => by
      simp [Ty.liftedRefinements]

theorem Ty.liftedRefinementsSeq_append (π σ : Path) (i : Nat) : (ts : List Ty) →
    Ty.liftedRefinementsSeq (π ++ σ) i ts = (Ty.liftedRefinementsSeq σ i ts).map (·.lift π)
  | [] => rfl
  | t :: ts => by
      have h := Ty.liftedRefinements_append π (σ ++ [.idx i]) t
      rw [← List.append_assoc] at h
      simp only [Ty.liftedRefinementsSeq, List.map_append, h,
        Ty.liftedRefinementsSeq_append π σ (i + 1) ts, List.map_map]
      congr 1
      exact List.map_congr_left fun q _ => (Predicate.lift_telescopeAt π σ i q).symm

theorem Ty.liftedRefinementsFields_append (π σ : Path) : (fs : List (String × Ty)) →
    Ty.liftedRefinementsFields (π ++ σ) fs = (Ty.liftedRefinementsFields σ fs).map (·.lift π)
  | [] => rfl
  | (n, t) :: fs => by
      have h := Ty.liftedRefinements_append π (σ ++ [.name n]) t
      rw [← List.append_assoc] at h
      simp only [Ty.liftedRefinementsFields, List.map_append, h,
        Ty.liftedRefinementsFields_append π σ fs]

end

theorem Ty.liftedRefinements_refined_nil (b : Ty) (ps : List Predicate) :
    (Ty.refined b ps).liftedRefinements [] = ps ++ b.liftedRefinements [] := by
  simp [Ty.liftedRefinements, Predicate.lift_nil]

/-- A leaf of positions is a leaf of one of them, at its position's path. -/
theorem Ty.mem_leavesSeq {σ : Path} {e : Path × Ty} : {i : Nat} → {ts : List Ty} →
    (e ∈ Ty.leavesSeq σ i ts ↔
      ∃ (j : Nat) (t : Ty), ts[j]? = some t ∧ e ∈ t.leaves (σ ++ [.idx (i + j)]))
  | _, [] => by simp [Ty.leavesSeq]
  | i, t :: ts => by
      simp only [Ty.leavesSeq, List.mem_append, Ty.mem_leavesSeq (i := i + 1) (ts := ts)]
      constructor
      · rintro (h | ⟨j, u, hu, he⟩)
        · exact ⟨0, t, rfl, by simpa using h⟩
        · exact ⟨j + 1, u, by simpa using hu, by rwa [show i + (j + 1) = i + 1 + j by omega]⟩
      · rintro ⟨j, u, hu, he⟩
        match j, hu with
        | 0, hu =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
            subst hu
            exact .inl (by simpa using he)
        | j + 1, hu =>
            exact .inr ⟨j, u, by simpa using hu, by rwa [show i + 1 + j = i + (j + 1) by omega]⟩

/-- A lifted refinement of positions is one of one of them, at its position's path, read at the
tuple's root. -/
theorem Ty.mem_liftedRefinementsSeq {σ : Path} {q : Predicate} : {i : Nat} → {ts : List Ty} →
    (q ∈ Ty.liftedRefinementsSeq σ i ts ↔
      ∃ (j : Nat) (t : Ty), ts[j]? = some t ∧
        q ∈ (t.liftedRefinements (σ ++ [.idx (i + j)])).map (·.telescopeAt σ (i + j)))
  | _, [] => by simp [Ty.liftedRefinementsSeq]
  | i, t :: ts => by
      simp only [Ty.liftedRefinementsSeq, List.mem_append,
        Ty.mem_liftedRefinementsSeq (i := i + 1) (ts := ts)]
      constructor
      · rintro (h | ⟨j, u, hu, he⟩)
        · exact ⟨0, t, rfl, by simpa using h⟩
        · exact ⟨j + 1, u, by simpa using hu, by rwa [show i + (j + 1) = i + 1 + j by omega]⟩
      · rintro ⟨j, u, hu, he⟩
        match j, hu with
        | 0, hu =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
            subst hu
            exact .inl (by simpa using he)
        | j + 1, hu =>
            exact .inr ⟨j, u, by simpa using hu, by rwa [show i + 1 + j = i + (j + 1) by omega]⟩

/-- The paths of `t`'s leaves on the `Int` chain: where a value of `t` holds an `Int`. -/
def Ty.intLeafPaths (t : Ty) : List Path :=
  (t.leaves []).filterMap fun e => if inIntChain e.2 then some e.1 else none

/-- The bounds of `t`'s range leaves, each read at the root: `range_bound 𝑛` at the path of a
`0..𝑛`. -/
def Ty.leafBounds (t : Ty) : List Predicate :=
  (t.leaves []).flatMap fun e => match e.2 with
    | .uintRange n => (rangeBound n).map (·.lift e.1)
    | _ => []

/-! ## Binder contexts

The relation is judged in a context of entries, innermost first (`Binder`). A function's codomain is
judged with the function's binder. A product's positions and fields are judged with the product
edge's lhs, the **root**. A tuple's position is judged with its earlier positions too, which
telescope numbering makes its nearest binders (`Predicate.telescopeAt`). An earlier position is a
path of the root, so the context names it as an **alias** of the root at that path. A point gives a
value to each function binder and each root, innermost first, and `ctxLoc` sends each binder
reference to the location of the point that holds its value.
-/

/-- An entry of the relation's context. -/
inductive Binder where
  /-- A function's binder, whose value is a value of the domain `d`. -/
  | dom (d : Ty)
  /-- The lhs of the product edge whose parts are judged, a value of `x` with its refinement
  layers. No binder reference reads it; the aliases after it read its paths. -/
  | root (x : Ty)
  /-- An earlier position of a tuple: the nearest root's value at `σ`. -/
  | alias (σ : Path)

/-- The point's binder holding the context's nearest root: one past the function binders between,
and the first binder past the context where the context has no root. -/
def rootRoot : List Binder → Nat
  | [] => 1
  | .dom _ :: Δ => rootRoot Δ + 1
  | .root _ :: _ => 1
  | .alias _ :: Δ => rootRoot Δ

/-- The location of a point at which the context reads the binder reference `piBound 𝑗`. A
function binder and a root are the point's binders, innermost first. An alias is a path of the
nearest root. A reference past the context reads the point's binders past the context's. -/
def ctxLoc : List Binder → Nat → Loc
  | [], j => (j + 1, [])
  | .dom _ :: _, 0 => (1, [])
  | .dom _ :: Δ, j + 1 => (ctxLoc Δ j).outer
  | .root _ :: Δ, j => (ctxLoc Δ j).outer
  | .alias σ :: Δ, 0 => (rootRoot Δ, σ)
  | .alias _ :: Δ, j + 1 => ctxLoc Δ j

/-- `t`'s lifted refinements, their binder references read where the context `Δ` holds them. -/
def Ty.refinementsIn (Δ : List Binder) (t : Ty) : List Predicate :=
  (t.liftedRefinements []).map (·.relocate (ctxLoc Δ))

theorem rootRoot_ne_zero : (Δ : List Binder) → rootRoot Δ ≠ 0
  | [] => by simp [rootRoot]
  | .dom _ :: _ => by simp [rootRoot]
  | .root _ :: _ => by simp [rootRoot]
  | .alias _ :: Δ => rootRoot_ne_zero Δ

/-- A context reads every binder reference at a binder's location. -/
theorem ctxLoc_atBinders : (Δ : List Binder) → Loc.AtBinders (ctxLoc Δ)
  | [] => fun j => by simp [ctxLoc]
  | .dom _ :: _ => fun j => by cases j <;> simp [ctxLoc, Loc.outer]
  | .root _ :: _ => fun j => by simp [ctxLoc, Loc.outer]
  | .alias _ :: Δ => fun j => by
      cases j with
      | zero => exact rootRoot_ne_zero Δ
      | succ j => exact ctxLoc_atBinders Δ j

theorem ctxLoc_nil : ctxLoc [] = Loc.binders := rfl

theorem ctxLoc_dom (d : Ty) (Δ : List Binder) : ctxLoc (.dom d :: Δ) = Loc.cons (ctxLoc Δ) := by
  funext j
  cases j <;> rfl

theorem Ty.refinementsIn_nil (t : Ty) : t.refinementsIn [] = t.liftedRefinements [] := by
  simp [Ty.refinementsIn, ctxLoc_nil, Predicate.relocate_binders]

/-- Two contexts whose binder references read the same locations and whose nearest roots are the
same binder: a context and one with narrower types. -/
def Binder.SameShape (Δ Δ' : List Binder) : Prop := ctxLoc Δ = ctxLoc Δ' ∧ rootRoot Δ = rootRoot Δ'

theorem Binder.SameShape.refl (Δ : List Binder) : Binder.SameShape Δ Δ := ⟨rfl, rfl⟩

theorem Binder.SameShape.dom {Δ Δ' : List Binder} (h : Binder.SameShape Δ Δ') (d d' : Ty) :
    Binder.SameShape (.dom d :: Δ) (.dom d' :: Δ') := by
  refine ⟨?_, by simp [rootRoot, h.2]⟩
  funext j
  cases j <;> simp [ctxLoc, h.1]

theorem Binder.SameShape.root {Δ Δ' : List Binder} (h : Binder.SameShape Δ Δ') (x x' : Ty) :
    Binder.SameShape (.root x :: Δ) (.root x' :: Δ') := by
  refine ⟨?_, rfl⟩
  funext j
  simp [ctxLoc, h.1]

theorem Binder.SameShape.alias {Δ Δ' : List Binder} (h : Binder.SameShape Δ Δ') (σ : Path) :
    Binder.SameShape (.alias σ :: Δ) (.alias σ :: Δ') := by
  refine ⟨?_, by simp [rootRoot, h.2]⟩
  funext j
  cases j <;> simp [ctxLoc, h.1, h.2]

/-! ## Theories -/

/-- `f` applied `r` times: the point reading a point's binder `piBound (𝑟 - 1)` as its element, for
`f` a theory's `binder`. -/
def iterBinder {P : Type} (f : P → P) : Nat → P → P
  | 0, p => p
  | r + 1, p => iterBinder f r (f p)

/-- A theory of refinement predicates: its points, the truth of an atom at each, the integer each
point's comparison atoms read at each path, the primitive bases the value at each path belongs to,
and the point reading a point's first binder as its element. -/
structure Theory where
  /-- A value at every path of the root, for every enclosing binder, and for every free name. -/
  Point : Type
  /-- The truth of an atomic predicate at a point. -/
  atom : Point → Predicate → Bool
  /-- Whether the point's value at the path is a value of a primitive base. -/
  prim : Point → Path → BaseTy → Prop
  /-- The integer the point's comparison atoms read at the path. -/
  num : Point → Path → Int
  /-- Where the value at `π` is an `Int`, an atom comparing it with an integer literal holds as it
  does of `num` there. -/
  atom_boundAt : ∀ (p : Point) (π : Path) (a : Predicate) (b : Bool), prim p π .int →
    a.boundAt (num p π) = some b → atom p (a.lift π) = b
  /-- Every integer is some point's at each path, at a point holding an `Int` there. -/
  num_onto : ∀ π (m : Int), ∃ p, prim p π .int ∧ num p π = m
  /-- The value at each path equals at most one literal, and is below every `𝑛 ≥ 𝑚` where it is
  below `𝑚`. -/
  atom_coherent : ∀ p, PathCoherent (atom p)
  /-- The point whose element is the value of `p`'s binder `piBound 0`, and whose binder `𝑘` is
  `p`'s binder `𝑘 + 1`. -/
  binder : Point → Point
  /-- An atom holds at `binder p` as it does at `p`, read at the binder. -/
  atom_binder : ∀ (p : Point) (a : Predicate), atom (binder p) a = atom p a.atBinder
  /-- The point whose element is `p`'s and whose binder `piBound 𝑗` is `p`'s value at the location
  `ρ 𝑗`. A point is an environment: its binders' values are independent of its element. -/
  reread : Point → (Nat → Loc) → Point
  /-- An atom holds at `reread p ρ` as it does at `p`, its binder references read at their
  locations. A cast's target keeps a reference that `ρ` sends to the element
  (`Predicate.relocate`). No theory the model stands for reads a cast's target: the SMT encoding
  abstracts a cast atom to a fresh constant (`src/ccl/infer/solver/smt.rs`, `claim`), and evaluation
  gives a cast no value (`Predicate.evalIn`). -/
  atom_reread : ∀ (p : Point) (ρ : Nat → Loc) (a : Predicate),
    atom (reread p ρ) a = atom p (a.relocate ρ)
  /-- The value at a location of `reread p ρ` belongs to a primitive base as `p`'s value at the
  relocated location does. -/
  prim_reread : ∀ (p : Point) (ρ : Nat → Loc) (l : Loc) (b : BaseTy),
    prim (iterBinder binder l.1 (reread p ρ)) l.2 b ↔
      prim (iterBinder binder (l.relocate ρ).1 p) (l.relocate ρ).2 b
  /-- The integer at a location of `reread p ρ` is `p`'s at the relocated location. -/
  num_reread : ∀ (p : Point) (ρ : Nat → Loc) (l : Loc),
    num (iterBinder binder l.1 (reread p ρ)) l.2 =
      num (iterBinder binder (l.relocate ρ).1 p) (l.relocate ρ).2
  /-- `not 𝑥` holds exactly where `𝑥` does not. -/
  atom_not : ∀ (p : Point) (x : Predicate), atom p (.unop "not" x) = !(x.holds (atom p))

namespace Theory

variable (T : Theory)

/-- Whether the point's value at `π` is an `Int` from 0 below `𝑛`: a value of `0..𝑛`. -/
def below (p : T.Point) (π : Path) (n : Nat) : Prop :=
  T.prim p π .int ∧ 0 ≤ T.num p π ∧ T.num p π < n

theorem below_mono {p : T.Point} {π : Path} {m n : Nat} (h : T.below p π m) (hmn : m ≤ n) :
    T.below p π n :=
  ⟨h.1, h.2.1, by have := h.2.2; omega⟩

theorem below_int {p : T.Point} {π : Path} {n : Nat} (h : T.below p π n) : T.prim p π .int := h.1

/-- `0..0` has no element. -/
theorem below_zero (p : T.Point) (π : Path) : ¬ T.below p π 0 := fun h => by have := h.2; omega

/-- Every natural number is some point's value at `π`: one below `𝑚 + 1` and not below `𝑚`. -/
theorem below_succ (π : Path) (m : Nat) : ∃ p, T.below p π (m + 1) ∧ ¬ T.below p π m := by
  obtain ⟨p, hp, hm⟩ := T.num_onto π m
  exact ⟨p, ⟨hp, by omega, by omega⟩, fun h => by have := h.2.2; omega⟩

theorem exists_not_below (π : Path) {m n : Nat} (h : m < n) :
    ∃ p, T.below p π n ∧ ¬ T.below p π m := by
  obtain ⟨p, hp, hnp⟩ := T.below_succ π m
  exact ⟨p, T.below_mono hp h, hnp⟩

/-- Where the value at `π` is an `Int`, the atoms about it read at the root are the reading of its
comparison atoms at its integer. -/
theorem atom_lift_eq_readAt (p : T.Point) {π : Path} (hp : T.prim p π .int) :
    (fun a => T.atom p (a.lift π)) =
      Predicate.readAt (fun a => T.atom p (a.lift π)) (T.num p π) := by
  funext a
  unfold Predicate.readAt
  cases h : a.boundAt (T.num p π) with
  | none => rfl
  | some b => exact T.atom_boundAt p π a b hp h

/-- Where the value at `π` is an `Int`, `range_bound 𝑛` read at `π` holds exactly where the value is
in `0..𝑛`. -/
theorem allHold_rangeBound_iff (p : T.Point) {π : Path} (hp : T.prim p π .int) (n : Nat) :
    Predicate.allHold (T.atom p) ((rangeBound n).map (·.lift π)) = true ↔ T.below p π n := by
  rw [Predicate.allHold_lift, T.atom_lift_eq_readAt p hp, allHold_rangeBound]
  simp only [Bool.and_eq_true, decide_eq_true_eq, below]
  exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩

/-- Whether the point's value at `π` belongs to the leaf `l`. The theory reads a primitive and a
range; every point is in any other leaf. -/
def inLeaf (p : T.Point) (π : Path) : Ty → Prop
  | .base b => T.prim p π b
  | .uintRange n => T.below p π n
  | _ => True

/-- Whether the point's value at each leaf's path belongs to the leaf. -/
def inBase (p : T.Point) (t : Ty) : Prop := ∀ e ∈ t.leaves [], T.inLeaf p e.1 e.2

/-- Whether the point is a value of `t`: in its base, and satisfying its lifted refinements. -/
def inType (p : T.Point) (t : Ty) : Prop :=
  T.inBase p t ∧ Predicate.allHold (T.atom p) (t.liftedRefinements []) = true

/-- Whether the point is a value of `t` read in the context `Δ`: in its base, and satisfying its
lifted refinements with their binder references read where `Δ` holds them. -/
def inTypeIn (p : T.Point) (Δ : List Binder) (t : Ty) : Prop :=
  T.inBase p t ∧ Predicate.allHold (T.atom p) (t.refinementsIn Δ) = true

/-- Whether the point's binders hold values of the context's entries. A function binder's and a
root's value is the element of the point reading that binder, and is a value of its type read in
the context outside it. An alias holds no value of its own. -/
def inBinders : T.Point → List Binder → Prop
  | _, [] => True
  | p, .dom d :: Δ => T.inTypeIn (T.binder p) Δ d ∧ inBinders (T.binder p) Δ
  | p, .root x :: Δ => T.inTypeIn (T.binder p) Δ x ∧ inBinders (T.binder p) Δ
  | p, .alias _ :: Δ => inBinders p Δ

/-- The point reading `p`'s binder `𝑟 - 1` as its element, and `p` itself where `𝑟` is 0. -/
def binders (p : T.Point) : Nat → T.Point
  | 0 => p
  | r + 1 => binders (T.binder p) r

/-- At every point in the context `Δ` and in `t` where `H` holds, `D` holds, both read in `Δ`:
`smt_sub`'s question, with the value's leaves as its sorts. -/
def Entails (Δ : List Binder) (t : Ty) (H D : List Predicate) : Prop :=
  ∀ p, T.inBinders p Δ → T.inBase p t →
    Predicate.allHold (T.atom p) (H.map (·.relocate (ctxLoc Δ))) = true →
    Predicate.allHold (T.atom p) (D.map (·.relocate (ctxLoc Δ))) = true

/-- Every point in the context `Δ` that is in `x` and satisfies `x`'s lifted refinements is in `y`
and satisfies `y`'s, each read in `Δ`. -/
def Within (Δ : List Binder) (x y : Ty) : Prop :=
  ∀ p, T.inBinders p Δ → T.inBase p x →
    Predicate.allHold (T.atom p) (x.refinementsIn Δ) = true →
    T.inBase p y ∧ Predicate.allHold (T.atom p) (y.refinementsIn Δ) = true

variable {T}

/-- An atom holds at the point reading `p`'s binder `𝑟 - 1` as it does at `p`, read there. -/
theorem atom_binders (p : T.Point) (r : Nat) (a : Predicate) :
    T.atom (T.binders p r) a = T.atom p (Predicate.atBinders r a) := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [binders, Predicate.atBinders, ih, T.atom_binder]

/-- A point's atoms are coherent at every location: the value at a binder's path is the value at
that path at the point reading the binder. -/
theorem locCoherent (p : T.Point) : LocCoherent (T.atom p) := fun l => by
  have h := T.atom_coherent (T.binders p l.1) l.2
  simp only [T.atom_binders] at h
  exact h

/-- A point's atoms read relocated are coherent. -/
theorem coherent_relocate (p : T.Point) (ρ : Nat → Loc) :
    Coherent fun a => T.atom p (a.relocate ρ) :=
  ((T.locCoherent p).relocate ρ).pathCoherent.coherent

theorem binders_eq_iterBinder (p : T.Point) (r : Nat) : T.binders p r = iterBinder T.binder r p := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => exact ih (T.binder p)

theorem binders_binder (p : T.Point) (r : Nat) : T.binders (T.binder p) r = T.binders p (r + 1) :=
  rfl

theorem Within.refl {Δ : List Binder} (x : Ty) : T.Within Δ x x := fun _ _ h1 h2 => ⟨h1, h2⟩

theorem Within.trans {Δ : List Binder} {x y z : Ty} (h1 : T.Within Δ x y) (h2 : T.Within Δ y z) :
    T.Within Δ x z :=
  fun p hΔ hp hx => let ⟨hy, hyr⟩ := h1 p hΔ hp hx; h2 p hΔ hy hyr

theorem Ty.refinementsIn_of_sameShape {Δ Δ' : List Binder} (h : Binder.SameShape Δ Δ') (t : Ty) :
    t.refinementsIn Δ = t.refinementsIn Δ' := by
  simp only [Ty.refinementsIn, h.1]

theorem inTypeIn_of_sameShape {Δ Δ' : List Binder} (h : Binder.SameShape Δ Δ') {p : T.Point}
    {t : Ty} : T.inTypeIn p Δ t ↔ T.inTypeIn p Δ' t := by
  simp only [inTypeIn, Ty.refinementsIn_of_sameShape h]

/-- A relation holding wherever the binders hold values of `Δ` holds wherever they hold values of a
context `Δ'` of the same shape whose every point is in `Δ`. -/
theorem Within.narrow {Δ Δ' : List Binder} (hs : Binder.SameShape Δ Δ')
    (hΔ : ∀ p, T.inBinders p Δ' → T.inBinders p Δ) {x y : Ty} (h : T.Within Δ x y) :
    T.Within Δ' x y := by
  intro p hp
  rw [← Ty.refinementsIn_of_sameShape hs, ← Ty.refinementsIn_of_sameShape hs]
  exact h p (hΔ p hp)

/-- Narrowing the entries outside narrows a context with one more entry. -/
theorem inBinders_cons_narrow {Δ Δ' : List Binder} (hs : Binder.SameShape Δ Δ')
    (hΔ : ∀ p, T.inBinders p Δ' → T.inBinders p Δ) :
    (b : Binder) → ∀ p, T.inBinders p (b :: Δ') → T.inBinders p (b :: Δ)
  | .dom _, _, h => ⟨(inTypeIn_of_sameShape hs).mpr h.1, hΔ _ h.2⟩
  | .root _, _, h => ⟨(inTypeIn_of_sameShape hs).mpr h.1, hΔ _ h.2⟩
  | .alias _, _, h => hΔ _ h

/-- A function binder's domain narrowed to a type within it narrows the context. -/
theorem inBinders_dom_of_within {Δ : List Binder} {d d' : Ty} (hw : T.Within Δ d' d) :
    ∀ p, T.inBinders p (.dom d' :: Δ) → T.inBinders p (.dom d :: Δ) :=
  fun p h => ⟨hw (T.binder p) h.2 h.1.1 h.1.2, h.2⟩

/-- A root narrowed to a type within it narrows the context. -/
theorem inBinders_root_of_within {Δ : List Binder} {x x' : Ty} (hw : T.Within Δ x' x) :
    ∀ p, T.inBinders p (.root x' :: Δ) → T.inBinders p (.root x :: Δ) :=
  fun p h => ⟨hw (T.binder p) h.2 h.1.1 h.1.2, h.2⟩

/-- Coherent entailment holds in every theory. -/
theorem Entails.of_coherent {Δ : List Binder} {t : Ty} {H D : List Predicate}
    (h : CoherentEntails H D) : T.Entails Δ t H D :=
  fun p _ _ hH => by
    rw [Predicate.allHold_relocate] at hH ⊢
    exact h _ (T.coherent_relocate p _) hH

theorem Entails.of_prop {Δ : List Binder} {t : Ty} {H D : List Predicate} (h : PropEntails H D) :
    T.Entails Δ t H D :=
  Entails.of_coherent h.coherent

theorem Entails.refl {Δ : List Binder} (t : Ty) (H : List Predicate) : T.Entails Δ t H H :=
  fun _ _ _ h => h

theorem Entails.nil {Δ : List Binder} (t : Ty) (H : List Predicate) : T.Entails Δ t H [] :=
  fun _ _ _ _ => rfl

/-- Two entailments compose through a middle type holding every point of the first. -/
theorem Entails.trans {Δ : List Binder} {t t' : Ty} {H M D : List Predicate}
    (h1 : T.Entails Δ t H M) (ht : ∀ p, T.inBase p t → T.inBase p t')
    (h2 : T.Entails Δ t' M D) : T.Entails Δ t H D :=
  fun p hΔ hp hH => h2 p hΔ (ht p hp) (h1 p hΔ hp hH)

/-! ### Points that read alike -/

/-- Two points reading every atom alike, and every location's base and integer alike. -/
def Agree (p q : T.Point) : Prop :=
  (∀ a, T.atom p a = T.atom q a) ∧
    ∀ (r : Nat) (π : Path), (∀ b, T.prim (T.binders p r) π b ↔ T.prim (T.binders q r) π b) ∧
      T.num (T.binders p r) π = T.num (T.binders q r) π

theorem Agree.binder {p q : T.Point} (h : T.Agree p q) : T.Agree (T.binder p) (T.binder q) :=
  ⟨fun a => by rw [T.atom_binder, T.atom_binder, h.1], fun r π => h.2 (r + 1) π⟩

theorem Agree.inLeaf {p q : T.Point} (h : T.Agree p q) (π : Path) (l : Ty) :
    T.inLeaf p π l ↔ T.inLeaf q π l := by
  obtain ⟨hp, hn⟩ := h.2 0 π
  cases l with
  | base b => exact hp b
  | uintRange n =>
      simp only [Theory.inLeaf, Theory.below, binders] at hp hn ⊢
      rw [hp, hn]
  | _ => exact Iff.rfl

theorem Agree.inBase {p q : T.Point} (h : T.Agree p q) (t : Ty) : T.inBase p t ↔ T.inBase q t :=
  forall₂_congr fun e _ => h.inLeaf e.1 e.2

theorem Agree.inTypeIn {p q : T.Point} (h : T.Agree p q) (Δ : List Binder) (t : Ty) :
    T.inTypeIn p Δ t ↔ T.inTypeIn q Δ t := by
  simp only [Theory.inTypeIn, h.inBase t, funext h.1]

theorem Agree.inBinders {p q : T.Point} (h : T.Agree p q) :
    (Δ : List Binder) → (T.inBinders p Δ ↔ T.inBinders q Δ)
  | [] => Iff.rfl
  | .dom d :: Δ => by
      simp only [Theory.inBinders, h.binder.inTypeIn Δ d, h.binder.inBinders Δ]
  | .root x :: Δ => by
      simp only [Theory.inBinders, h.binder.inTypeIn Δ x, h.binder.inBinders Δ]
  | .alias _ :: Δ => h.inBinders Δ

/-! ### Reading a context in another

`ρ` reads a context `Δ` in `Δ'` where every point of `Δ'`, reread through `ρ`, is a point of `Δ`,
and each binder reference reads in `Δ'` what it reads in `Δ` (`ReadsIn`). A relation judged in `Δ`
then holds in `Δ'` (`Within.reread`). A judgment with no context, or with one function binder, is
read in any context this way.
-/

/-- `ρ` reads the context `Δ` in `Δ'`. -/
structure ReadsIn (T : Theory) (ρ : Nat → Loc) (Δ Δ' : List Binder) : Prop where
  atBinders : Loc.AtBinders ρ
  inBinders : ∀ p, T.inBinders p Δ' → T.inBinders (T.reread p ρ) Δ
  loc : ∀ j, (ctxLoc Δ j).relocate ρ = ctxLoc Δ' j

theorem inLeaf_reread (p : T.Point) (ρ : Nat → Loc) (π : Path) (l : Ty) :
    T.inLeaf (T.reread p ρ) π l ↔ T.inLeaf p π l := by
  have hp := fun b => T.prim_reread p ρ (0, π) b
  have hn := T.num_reread p ρ (0, π)
  simp only [iterBinder, Loc.relocate] at hp hn
  cases l with
  | base b => exact hp b
  | uintRange n => simp only [inLeaf, below]; rw [hp, hn]
  | _ => exact Iff.rfl

theorem inBase_reread (p : T.Point) (ρ : Nat → Loc) (t : Ty) :
    T.inBase (T.reread p ρ) t ↔ T.inBase p t :=
  forall₂_congr fun e _ => inLeaf_reread p ρ e.1 e.2

theorem allHold_reread (p : T.Point) (ρ : Nat → Loc) (qs : List Predicate) :
    Predicate.allHold (T.atom (T.reread p ρ)) qs =
      Predicate.allHold (T.atom p) (qs.map (·.relocate ρ)) := by
  rw [Predicate.allHold_relocate]
  congr 1
  funext a
  exact T.atom_reread p ρ a

/-- A type read in `Δ` at a point reread through `ρ` is the type read in `Δ'` at the point. -/
theorem ReadsIn.allHold {ρ : Nat → Loc} {Δ Δ' : List Binder} (h : ReadsIn T ρ Δ Δ') (p : T.Point)
    (t : Ty) :
    Predicate.allHold (T.atom (T.reread p ρ)) (t.refinementsIn Δ) =
      Predicate.allHold (T.atom p) (t.refinementsIn Δ') := by
  have hloc : (fun j => Loc.relocate ρ (ctxLoc Δ j)) = ctxLoc Δ' := funext h.loc
  rw [allHold_reread, Ty.refinementsIn, Predicate.relocate_relocateSeq (ctxLoc_atBinders Δ)
    h.atBinders, hloc]
  rfl

theorem ReadsIn.inTypeIn {ρ : Nat → Loc} {Δ Δ' : List Binder} (h : ReadsIn T ρ Δ Δ') (p : T.Point)
    (t : Ty) : T.inTypeIn (T.reread p ρ) Δ t ↔ T.inTypeIn p Δ' t := by
  simp only [Theory.inTypeIn, inBase_reread, h.allHold]

/-- A relation judged in `Δ` holds in a context `Δ'` that `Δ` is read in. -/
theorem Within.reread {ρ : Nat → Loc} {Δ Δ' : List Binder} (h : ReadsIn T ρ Δ Δ') {x y : Ty}
    (hw : T.Within Δ x y) : T.Within Δ' x y := by
  intro p hp hx hxr
  obtain ⟨hy, hyr⟩ := hw (T.reread p ρ) (h.inBinders p hp) ((inBase_reread p ρ x).mpr hx)
    (by rw [h.allHold]; exact hxr)
  exact ⟨(inBase_reread p ρ y).mp hy, by rw [← h.allHold]; exact hyr⟩

/-- The empty context is read in any context. -/
theorem ReadsIn.nil (Δ : List Binder) : ReadsIn T (ctxLoc Δ) [] Δ where
  atBinders := ctxLoc_atBinders Δ
  inBinders _ _ := trivial
  loc j := by simp [ctxLoc, Loc.relocate]

/-- A relation with no context holds in any. -/
theorem Within.of_nil {Δ : List Binder} {x y : Ty} (h : T.Within [] x y) : T.Within Δ x y :=
  Within.reread (ReadsIn.nil Δ) h

/-- The point reading a reread point's first binder reads as the point's first binder reread. -/
theorem agree_binder_reread {ρ : Nat → Loc} (hρ : Loc.AtBinders ρ) (p : T.Point) :
    T.Agree (T.binder (T.reread p (Loc.cons ρ))) (T.reread (T.binder p) ρ) := by
  refine ⟨fun a => ?_, fun r π => ?_⟩
  · rw [T.atom_binder, T.atom_reread, T.atom_reread, T.atom_binder, Predicate.atBinder_relocate hρ]
  · rw [binders_binder, binders_eq_iterBinder, binders_eq_iterBinder]
    have hp := fun b => T.prim_reread p (Loc.cons ρ) (r + 1, π) b
    have hp' := fun b => T.prim_reread (T.binder p) ρ (r, π) b
    have hn := T.num_reread p (Loc.cons ρ) (r + 1, π)
    have hn' := T.num_reread (T.binder p) ρ (r, π)
    have hl : Loc.relocate (Loc.cons ρ) (r + 1, π) = Loc.outer (Loc.relocate ρ (r, π)) := by
      cases r <;> simp [Loc.relocate, Loc.cons, Loc.outer]
    rw [hl] at hp hn
    refine ⟨fun b => (hp b).trans (hp' b).symm, hn.trans hn'.symm⟩

/-- Reading a context in another extends under a function binder. -/
theorem ReadsIn.dom {ρ : Nat → Loc} {Δ Δ' : List Binder} (h : ReadsIn T ρ Δ Δ') (d : Ty) :
    ReadsIn T (Loc.cons ρ) (.dom d :: Δ) (.dom d :: Δ') where
  atBinders := Loc.atBinders_cons ρ
  inBinders p hp := by
    have ha := agree_binder_reread h.atBinders p
    exact ⟨(ha.inTypeIn Δ d).mpr ((h.inTypeIn (T.binder p) d).mpr hp.1),
      (ha.inBinders Δ).mpr (h.inBinders _ hp.2)⟩
  loc j := by
    cases j with
    | zero => rfl
    | succ j =>
        simp only [ctxLoc, ← h.loc j]
        obtain ⟨r, σ⟩ := ctxLoc Δ j
        rcases r with _ | r <;> rfl

/-- Reading a context in another extends under a root. -/
theorem ReadsIn.root {ρ : Nat → Loc} {Δ Δ' : List Binder} (h : ReadsIn T ρ Δ Δ') (x : Ty) :
    ReadsIn T (Loc.cons ρ) (.root x :: Δ) (.root x :: Δ') where
  atBinders := Loc.atBinders_cons ρ
  inBinders p hp := by
    have ha := agree_binder_reread h.atBinders p
    exact ⟨(ha.inTypeIn Δ x).mpr ((h.inTypeIn (T.binder p) x).mpr hp.1),
      (ha.inBinders Δ).mpr (h.inBinders _ hp.2)⟩
  loc j := by
    simp only [ctxLoc, ← h.loc j]
    obtain ⟨r, σ⟩ := ctxLoc Δ j
    rcases r with _ | r <;> rfl

/-- Reading a context in another extends under an alias, where `ρ` reads the nearest root at the
other's nearest root. -/
theorem ReadsIn.alias {ρ : Nat → Loc} {Δ Δ' : List Binder} (h : ReadsIn T ρ Δ Δ')
    (hroot : Loc.relocate ρ (rootRoot Δ, []) = (rootRoot Δ', [])) (σ : Path) :
    ReadsIn T ρ (.alias σ :: Δ) (.alias σ :: Δ') where
  atBinders := h.atBinders
  inBinders p hp := h.inBinders p hp
  loc j := by
    cases j with
    | zero =>
        simp only [ctxLoc]
        have hr := rootRoot_ne_zero Δ
        obtain ⟨k, hk⟩ : ∃ k, rootRoot Δ = k + 1 := ⟨rootRoot Δ - 1, by omega⟩
        rw [hk] at hroot ⊢
        simp only [Loc.relocate, List.append_nil, Prod.mk.injEq] at hroot ⊢
        exact ⟨hroot.1, by rw [hroot.2]; rfl⟩
    | succ j => exact h.loc j

theorem ReadsIn.dom_root {ρ : Nat → Loc} {Δ Δ' : List Binder}
    (hroot : Loc.relocate ρ (rootRoot Δ, []) = (rootRoot Δ', [])) (d : Ty) :
    Loc.relocate (Loc.cons ρ) (rootRoot (.dom d :: Δ), []) = (rootRoot (.dom d :: Δ'), []) := by
  have hr := rootRoot_ne_zero Δ
  obtain ⟨k, hk⟩ : ∃ k, rootRoot Δ = k + 1 := ⟨rootRoot Δ - 1, by omega⟩
  simp only [rootRoot] at hroot ⊢
  rw [hk] at hroot ⊢
  simp only [Loc.relocate, List.append_nil, Loc.cons, Prod.mk.injEq] at hroot ⊢
  simp [Loc.outer, hroot.1, hroot.2]

theorem ReadsIn.root_root {ρ : Nat → Loc} {Δ Δ' : List Binder} (x x' : Ty) :
    Loc.relocate (Loc.cons ρ) (rootRoot (.root x :: Δ), []) = (rootRoot (.root x' :: Δ'), []) :=
  rfl

end Theory

/-! ## Reading a theory's point as integers at locations -/

/-- The integers a point gives the locations holding an `Int`: a binder's paths at the point
reading the binder as its element. -/
noncomputable def Theory.numsOf (T : Theory) (p : T.Point) (l : Loc) : Option Int :=
  haveI := Classical.propDecidable (T.prim (T.binders p l.1) l.2 .int)
  if T.prim (T.binders p l.1) l.2 .int then some (T.num (T.binders p l.1) l.2) else none

/-- A comparison atom names a location, and is a comparison of the element with an integer literal
read at that location. -/
theorem Predicate.eq_liftLoc_of_boundLoc {a : Predicate} {l : Loc} {n : Int}
    (h : a.boundLoc = some (l, n)) :
    ∃ e : Predicate, a = e.liftLoc l ∧ ∀ m, ∃ b, e.boundAt m = some b := by
  match a, h with
  | .binop op x y, h =>
      dsimp only [Predicate.boundLoc] at h
      by_cases hlg : op = "lt" ∨ op = "ge"
      · rw [if_pos hlg] at h
        obtain ⟨k, rfl⟩ : ∃ k, y = .litInt k := by
          cases y <;> first | exact ⟨_, rfl⟩ | exact nomatch h
        cases hx : x.asLoc with
        | none => rw [hx] at h; exact nomatch h
        | some σ =>
            rw [hx] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨.binop op .elem (.litInt k), ?_, fun m => ?_⟩
            · rw [Predicate.liftLoc_binop, Predicate.liftLoc_elem,
                Predicate.liftLoc_of_isLit (l := .litInt k) rfl, Predicate.eq_atLoc_of_asLoc hx]
            · dsimp only [Predicate.boundAt]
              by_cases hl : op = "lt"
              · exact ⟨_, if_pos hl⟩
              · rw [if_neg hl]
                exact ⟨_, if_pos (hlg.resolve_left hl)⟩
      · rw [if_neg hlg] at h
        by_cases hg : op = "gt"
        · rw [if_pos hg] at h
          obtain ⟨k, rfl⟩ : ∃ k, x = .litInt k := by
            cases x <;> first | exact ⟨_, rfl⟩ | exact nomatch h
          cases hy : y.asLoc with
          | none => rw [hy] at h; exact nomatch h
          | some σ =>
              rw [hy] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨.binop op (.litInt k) .elem, ?_, fun m => ?_⟩
              · rw [Predicate.liftLoc_binop, Predicate.liftLoc_elem,
                  Predicate.liftLoc_of_isLit (l := .litInt k) rfl, Predicate.eq_atLoc_of_asLoc hy]
              · dsimp only [Predicate.boundAt]
                exact ⟨_, if_pos hg⟩
        · rw [if_neg hg] at h
          exact nomatch h

/-- Every point's atoms are the reading of its comparison atoms at the integers it gives the
locations holding an `Int`. -/
theorem Theory.atom_eq_readIn (T : Theory) (p : T.Point) :
    T.atom p = Predicate.readIn (T.atom p) (T.numsOf p) := by
  funext a
  unfold Predicate.readIn
  cases hb : a.boundIn (T.numsOf p) with
  | none => rfl
  | some b =>
      simp only [Option.getD_some]
      have hb' := hb
      unfold Predicate.boundIn at hb'
      cases hp : a.boundLoc with
      | none => rw [hp] at hb'; cases hb'
      | some ln =>
          obtain ⟨l, n⟩ := ln
          rw [hp] at hb'
          obtain ⟨e, rfl, he⟩ := Predicate.eq_liftLoc_of_boundLoc hp
          by_cases hi : T.prim (T.binders p l.1) l.2 .int
          · obtain ⟨b', hb'e⟩ := he (T.num (T.binders p l.1) l.2)
            have hnum : T.numsOf p l = some (T.num (T.binders p l.1) l.2) := by
              simp [Theory.numsOf, hi]
            rw [Predicate.boundIn_liftLoc hnum hb'e] at hb
            cases hb
            rw [Predicate.liftLoc, ← Theory.atom_binders]
            exact T.atom_boundAt (T.binders p l.1) l.2 e _ hi hb'e
          · simp [Theory.numsOf, hi] at hb'

/-! ## Asking a theory -/

/-- `smt_sub`'s question: whether the refinements `H` entail `D` at the points of a type, read in a
context. -/
abbrev Ask := List Binder → Ty → List Predicate → List Predicate → Bool

/-- `ask` answers as `T` does. -/
def Theory.Decides (T : Theory) (ask : Ask) : Prop :=
  ∀ Δ t H D, ask Δ t H D = true ↔ T.Entails Δ t H D

/-- `ask` answers `true` only where `T` entails: the half of `Decides` a check's acceptance rests
on. -/
def Theory.Answers (T : Theory) (ask : Ask) : Prop :=
  ∀ Δ t H D, ask Δ t H D = true → T.Entails Δ t H D

theorem Theory.Decides.answers {T : Theory} {ask : Ask} (h : T.Decides ask) : T.Answers ask :=
  fun Δ t H D => (h Δ t H D).mp

/-! ## What every theory's answers share

Two facts hold of any theory's answers, so a table of answers that breaks one is no theory's: an
entailment survives a narrower type, a stronger held set and a weaker demanded set
(`Theory.Entails.mono`), and every theory entails what the free theory does
(`Theory.entails_of_freeAsk`, below it). -/

/-- Whether the theory reads anything of the leaf `l`: a primitive base or a range. -/
def Ty.isReadLeaf : Ty → Bool
  | .base _ | .uintRange _ => true
  | _ => false

theorem Theory.inLeaf_of_not_read {T : Theory} {l : Ty} (h : l.isReadLeaf = false) (p : T.Point)
    (π : Path) : T.inLeaf p π l := by
  cases l <;> simp_all [Ty.isReadLeaf, Theory.inLeaf]

/-- Every value of the leaf `l'` at a path is one of the leaf `l` there, in every theory: the two
are one base, or `l'` is a range inside a wider range or `Int`. -/
def leafWithin : Ty → Ty → Bool
  | .uintRange m, .uintRange n => decide (m ≤ n)
  | .uintRange _, .base .int => true
  | l', l => l' == l

theorem leafWithin_sound {T : Theory} {l' l : Ty} (h : leafWithin l' l = true) (p : T.Point)
    (π : Path) (hp : T.inLeaf p π l') : T.inLeaf p π l := by
  unfold leafWithin at h
  split at h
  · exact T.below_mono hp (of_decide_eq_true h)
  · exact T.below_int hp
  · rwa [← (Ty.beq_iff _ _).mp h]

/-- Every point in `b'` is one in `b`, in every theory: a leaf of `b'` is the empty range, which
holds no point, or each leaf of `b` the theory reads has a leaf of `b'` at its path within it
(`leafWithin`). -/
def baseWithin (b' b : Ty) : Bool :=
  (b'.leaves []).any (·.2 == .uintRange 0) ||
    (b.leaves []).all fun e =>
      !e.2.isReadLeaf || (b'.leaves []).any fun e' => e'.1 == e.1 && leafWithin e'.2 e.2

theorem baseWithin_sound {T : Theory} {b' b : Ty} (h : baseWithin b' b = true) (p : T.Point)
    (hp : T.inBase p b') : T.inBase p b := by
  simp only [baseWithin, Bool.or_eq_true, List.any_eq_true, List.all_eq_true] at h
  rcases h with ⟨e, he, h0⟩ | h
  · have hl := hp e he
    rw [(Ty.beq_iff _ _).mp h0] at hl
    exact absurd hl (T.below_zero p e.1)
  · intro e he
    have he' := h e he
    simp only [Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at he'
    rcases he' with hr | ⟨e', he', hpath, hw⟩
    · exact Theory.inLeaf_of_not_read hr p e.1
    · have hl := hp e' he'
      rw [hpath] at hl
      exact leafWithin_sound hw p e.1 hl

namespace Theory

variable {T : Theory}

/-- An entailment survives a narrower type, a stronger held set and a weaker demanded set. -/
theorem Entails.mono {Δ : List Binder} {t t' : Ty} {H H' D D' : List Predicate}
    (h : T.Entails Δ t H D) (ht : ∀ p, T.inBase p t' → T.inBase p t) (hH : PropEntails H' H)
    (hD : PropEntails D D') : T.Entails Δ t' H' D' := by
  intro p hΔ hp hH'
  rw [Predicate.allHold_relocate] at hH' ⊢
  have hd := h p hΔ (ht p hp) (by rw [Predicate.allHold_relocate]; exact hH _ hH')
  rw [Predicate.allHold_relocate] at hd
  exact hD _ hd

end Theory

/-! ## The free theory -/

/-- A point of the free theory: an assignment of truth to the atoms, an optional integer at each
location, and the primitive bases other than `Int` the value at each location belongs to, whose
reading is coherent at every location. -/
abbrev FreePoint :=
  {q : (Predicate → Bool) × (Loc → Option Int) × (Loc → BaseTy → Bool) //
    LocCoherent (Predicate.readIn q.1 q.2.1)}

/-- A free point's first binder: the point reading every location one root further out. -/
def freeBinder (p : FreePoint) : FreePoint :=
  ⟨(fun a => p.1.1 a.atBinder, fun (l : Loc) => p.1.2.1 (l.1 + 1, l.2),
    fun (l : Loc) => p.1.2.2 (l.1 + 1, l.2)), p.2.binder⟩

/-- The free point reading `p`'s binder `𝑟 - 1` reads each location `𝑟` roots further out. -/
theorem iterBinder_freeBinder (p : FreePoint) (r : Nat) :
    (iterBinder freeBinder r p).1.2.1 = (fun (l : Loc) => p.1.2.1 (l.1 + r, l.2)) ∧
      (iterBinder freeBinder r p).1.2.2 = (fun (l : Loc) => p.1.2.2 (l.1 + r, l.2)) := by
  induction r generalizing p with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
      obtain ⟨h1, h2⟩ := ih (freeBinder p)
      refine ⟨?_, ?_⟩
      · rw [iterBinder, h1]
        funext l
        simp only [freeBinder, Nat.add_assoc, Nat.add_comm r 1]
      · rw [iterBinder, h2]
        funext l
        simp only [freeBinder, Nat.add_assoc, Nat.add_comm r 1]

/-- A free point reread: its atoms read relocated, and each location's integer and bases at the
relocated location. Its reading is the point's read relocated, coherent at every location. -/
def freeReread (p : FreePoint) (ρ : Nat → Loc) : FreePoint :=
  ⟨(fun a => p.1.1 (a.relocate ρ), fun (l : Loc) => p.1.2.1 (l.relocate ρ),
    fun (l : Loc) => p.1.2.2 (l.relocate ρ)), by
    have hr : (Predicate.readIn (fun a => p.1.1 (a.relocate ρ)) fun (l : Loc) =>
        p.1.2.1 (l.relocate ρ)) = fun q => Predicate.readIn p.1.1 p.1.2.1 (q.relocate ρ) :=
      funext fun q => (Predicate.readIn_relocate p.1.1 p.1.2.1 ρ q).symm
    show LocCoherent (Predicate.readIn (fun a => p.1.1 (a.relocate ρ)) fun (l : Loc) =>
      p.1.2.1 (l.relocate ρ))
    rw [hr]
    exact p.2.relocate ρ⟩

theorem freeReread_ints (p : FreePoint) (ρ : Nat → Loc) (l : Loc) :
    (iterBinder freeBinder l.1 (freeReread p ρ)).1.2.1 (0, l.2) =
      (iterBinder freeBinder (l.relocate ρ).1 p).1.2.1 (0, (l.relocate ρ).2) := by
  rw [(iterBinder_freeBinder _ _).1, (iterBinder_freeBinder _ _).1]
  simp [freeReread]

theorem freeReread_bases (p : FreePoint) (ρ : Nat → Loc) (l : Loc) :
    (iterBinder freeBinder l.1 (freeReread p ρ)).1.2.2 (0, l.2) =
      (iterBinder freeBinder (l.relocate ρ).1 p).1.2.2 (0, (l.relocate ρ).2) := by
  rw [(iterBinder_freeBinder _ _).2, (iterBinder_freeBinder _ _).2]
  simp [freeReread]

/-- The theory that assigns atoms freely within coherence at every location. A location with an
integer holds an `Int` and reads the comparison atoms about it at that integer, and every other atom
reads by the assignment. -/
def Theory.free : Theory where
  Point := FreePoint
  atom p := Predicate.classical (Predicate.readIn p.1.1 p.1.2.1)
  prim p π b := if b = .int then (p.1.2.1 (0, π)).isSome = true else p.1.2.2 (0, π) b = true
  num p π := (p.1.2.1 (0, π)).getD 0
  atom_boundAt p π a b hp h := by
    rcases p with ⟨⟨v, ns, ps⟩, _⟩
    have hs : ns (0, π) = some ((ns (0, π)).getD 0) := by
      simp only at hp
      cases hn : ns (0, π) with
      | none => rw [hn] at hp; cases hp
      | some m => rfl
    rw [Predicate.classical_lift_of_boundAt _ h]
    simp only [Predicate.readIn, Predicate.boundIn_lift hs h, Option.getD_some]
  num_onto π m :=
    ⟨⟨(fun _ => false, fun _ => some m, fun _ _ => true), LocCoherent.allFalse.readIn _⟩, by simp,
      rfl⟩
  atom_coherent p := fun π => (p.2 (0, π)).congr fun a ha =>
    Predicate.classical_of_coherenceAtom _ ha π
  binder := freeBinder
  atom_binder p a := by
    show Predicate.classical (Predicate.readIn (fun a => p.1.1 a.atBinder)
      fun (l : Loc) => p.1.2.1 (l.1 + 1, l.2)) a =
        Predicate.classical (Predicate.readIn p.1.1 p.1.2.1) a.atBinder
    rw [Predicate.classical_atBinder]
    congr 1
    funext x
    exact (Predicate.readIn_atBinder p.1.1 p.1.2.1 x).symm
  reread := freeReread
  atom_reread p ρ a := by
    show Predicate.classical (Predicate.readIn (fun a => p.1.1 (a.relocate ρ))
      fun (l : Loc) => p.1.2.1 (l.relocate ρ)) a =
        Predicate.classical (Predicate.readIn p.1.1 p.1.2.1) (a.relocate ρ)
    rw [Predicate.classical_relocate]
    congr 1
    funext x
    exact (Predicate.readIn_relocate p.1.1 p.1.2.1 ρ x).symm
  prim_reread p ρ l b := by
    show (if b = .int then _ else _) ↔ (if b = .int then _ else _)
    rw [freeReread_ints, freeReread_bases]
  num_reread p ρ l := by
    show Option.getD _ 0 = Option.getD _ 0
    rw [freeReread_ints]
  atom_not p x := by
    simp only [Predicate.classical, if_true, Predicate.holds_classical]

/-- Where the value at `π` is the integer `m`, `range_bound 𝑛` read at `π` holds exactly where
`0 ≤ m < 𝑛`. -/
theorem allHold_readIn_rangeBound (v : Predicate → Bool) {ns : Loc → Option Int} {π : Path}
    {m : Int} (hm : ns (0, π) = some m) (n : Nat) :
    Predicate.allHold (Predicate.classical (Predicate.readIn v ns)) ((rangeBound n).map (·.lift π)) =
      (decide (0 ≤ m) && decide (m < n)) := by
  simp only [rangeBound, List.map_cons, List.map_nil, Predicate.allHold, List.all_cons,
    List.all_nil, Bool.and_true]
  have hge : (geZero.lift π).holds (Predicate.classical (Predicate.readIn v ns)) =
      decide (0 ≤ m) := by
    rw [Predicate.holds_lift]
    show Predicate.classical (Predicate.readIn v ns) (geZero.lift π) = _
    rw [Predicate.classical_lift_of_boundAt _ (Predicate.boundAt_geZero m)]
    simp only [Predicate.readIn, Predicate.boundIn_lift hm (Predicate.boundAt_geZero m),
      Option.getD_some]
  have hlt : ((ltBound n).lift π).holds (Predicate.classical (Predicate.readIn v ns)) =
      decide (m < n) := by
    rw [Predicate.holds_lift]
    show Predicate.classical (Predicate.readIn v ns) ((ltBound n).lift π) = _
    rw [Predicate.classical_lift_of_boundAt _ (Predicate.boundAt_ltBound m n)]
    simp only [Predicate.readIn, Predicate.boundIn_lift hm (Predicate.boundAt_ltBound m n),
      Option.getD_some]
  rw [hge, hlt]

/-- A free point in a type has an integer at each path of an `Int` leaf, and the leaves' range
bounds hold there. -/
theorem free_inBase_to {v : Predicate → Bool} {ns : Loc → Option Int} {ps : Loc → BaseTy → Bool}
    {hc : LocCoherent (Predicate.readIn v ns)} {t : Ty}
    (h : Theory.free.inBase ⟨(v, ns, ps), hc⟩ t) :
    (∀ π ∈ t.intLeafPaths, (ns (0, π)).isSome) ∧
      Predicate.allHold (Predicate.classical (Predicate.readIn v ns)) t.leafBounds = true := by
  constructor
  · intro π hπ
    obtain ⟨e, he, hπe⟩ := List.mem_filterMap.mp hπ
    have hl := h e he
    obtain ⟨σ, l⟩ := e
    by_cases hc : inIntChain l = true
    · simp only [hc, if_true, Option.some.injEq] at hπe
      subst hπe
      match l, hc with
      | .base .int, _ => simpa [Theory.inLeaf, Theory.free] using hl
      | .uintRange _, _ => simpa [Theory.inLeaf, Theory.below, Theory.free] using hl.1
    · simp [hc] at hπe
  · rw [Predicate.allHold_iff]
    intro q hq
    obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp hq
    have hl := h e he
    obtain ⟨σ, l⟩ := e
    cases l with
    | uintRange n =>
        obtain ⟨hi, h0, hn⟩ := hl
        have hs : ns (0, σ) = some ((ns (0, σ)).getD 0) := by
          simp only [Theory.free] at hi
          cases hm : ns (0, σ) with
          | none => rw [hm] at hi; cases hi
          | some m => rfl
        have hall := allHold_readIn_rangeBound v hs n
        have h0' : (decide (0 ≤ (ns (0, σ)).getD 0) && decide ((ns (0, σ)).getD 0 < n)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨h0, hn⟩
        rw [h0'] at hall
        exact (Predicate.allHold_iff _ _).mp hall q hqe
    | _ => simp at hqe

/-- A free point with an integer at each path of an `Int` leaf, where the leaves' range bounds
hold, and in every other primitive base, is in the type. -/
theorem free_inBase_of {v : Predicate → Bool} {ns : Loc → Option Int} {t : Ty}
    (hc : LocCoherent (Predicate.readIn v ns))
    (hR : ∀ π ∈ t.intLeafPaths, (ns (0, π)).isSome)
    (hb : Predicate.allHold (Predicate.classical (Predicate.readIn v ns)) t.leafBounds = true) :
    Theory.free.inBase ⟨(v, ns, fun _ _ => true), hc⟩ t := by
  intro e he
  obtain ⟨σ, l⟩ := e
  have hint : inIntChain l = true → (ns (0, σ)).isSome := fun hc =>
    hR σ (List.mem_filterMap.mpr ⟨(σ, l), he, by simp [hc]⟩)
  cases l with
  | base b =>
      by_cases hbi : b = .int
      · subst hbi
        simpa [Theory.inLeaf, Theory.free] using hint rfl
      · simp [Theory.inLeaf, Theory.free, hbi]
  | uintRange n =>
      have hs := hint rfl
      cases hm : ns (0, σ) with
      | none => rw [hm] at hs; cases hs
      | some m =>
          have hall : Predicate.allHold (Predicate.classical (Predicate.readIn v ns))
              ((rangeBound n).map (·.lift σ)) = true := by
            rw [Predicate.allHold_iff] at hb ⊢
            exact fun q hq => hb q (List.mem_flatMap.mpr ⟨(σ, .uintRange n), he, hq⟩)
          rw [allHold_readIn_rangeBound v hm n] at hall
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
          simp [Theory.inLeaf, Theory.below, Theory.free, hm, hall]
  | _ => trivial

/-! ### The context's facts, read at the root -/

/-- What the context `Δ` states, read at the root: each function binder's and root's range bounds
and lifted refinements, read at its binder in the context outside it. -/
def binderFacts : List Binder → List Predicate
  | [] => []
  | .dom d :: Δ => (d.leafBounds ++ d.refinementsIn Δ ++ binderFacts Δ).map Predicate.atBinder
  | .root x :: Δ => (x.leafBounds ++ x.refinementsIn Δ ++ binderFacts Δ).map Predicate.atBinder
  | .alias _ :: Δ => binderFacts Δ

/-- The locations of the `Int` leaves of the context's function binders and roots, each from its
binder. -/
def binderIntLocs : List Binder → List Loc
  | [] => []
  | .dom d :: Δ => (d.intLeafPaths.map (0, ·) ++ binderIntLocs Δ).map Loc.outer
  | .root x :: Δ => (x.intLeafPaths.map (0, ·) ++ binderIntLocs Δ).map Loc.outer
  | .alias _ :: Δ => binderIntLocs Δ

/-- A free point's first binder reads its atoms and integers one root further out. -/
theorem free_binder (v : Predicate → Bool) (ns : Loc → Option Int) (ps : Loc → BaseTy → Bool)
    (hc : LocCoherent (Predicate.readIn v ns)) :
    Theory.free.binder ⟨(v, ns, ps), hc⟩ =
      ⟨(fun a => v a.atBinder, fun (l : Loc) => ns (l.1 + 1, l.2),
        fun (l : Loc) => ps (l.1 + 1, l.2)), hc.binder⟩ := rfl

/-- A free point read through `atBinder` is read at its first binder. -/
theorem allHold_free_binder (v : Predicate → Bool) (ns : Loc → Option Int) (qs : List Predicate) :
    Predicate.allHold
        (Predicate.classical (Predicate.readIn (fun a => v a.atBinder) fun l => ns (l.1 + 1, l.2)))
        qs =
      Predicate.allHold (Predicate.classical (Predicate.readIn v ns)) (qs.map Predicate.atBinder) := by
  rw [Predicate.allHold_atBinder]
  congr 1
  funext a
  rw [Predicate.classical_atBinder]
  congr 1
  funext x
  exact (Predicate.readIn_atBinder v ns x).symm

/-- A free point whose binder holds a value of `t` read in `Δ`, and holds values of `Δ`'s entries,
has an integer at each of their `Int` leaves, and their facts hold. -/
theorem free_inBinders_held {Δ : List Binder} {t : Ty} {v : Predicate → Bool}
    {ns : Loc → Option Int} {ps : Loc → BaseTy → Bool} {hc : LocCoherent (Predicate.readIn v ns)}
    (ht : Theory.free.inTypeIn (Theory.free.binder ⟨(v, ns, ps), hc⟩) Δ t)
    (hΔ : (∀ l ∈ binderIntLocs Δ, (ns l.outer).isSome) ∧
      Predicate.allHold (Predicate.classical (Predicate.readIn v ns))
        ((binderFacts Δ).map Predicate.atBinder) = true) :
    (∀ l ∈ (t.intLeafPaths.map (0, ·) ++ binderIntLocs Δ).map Loc.outer, (ns l).isSome) ∧
      Predicate.allHold (Predicate.classical (Predicate.readIn v ns))
        ((t.leafBounds ++ t.refinementsIn Δ ++ binderFacts Δ).map Predicate.atBinder) = true := by
  obtain ⟨hb, hr⟩ := ht
  rw [free_binder] at hb hr
  obtain ⟨hR, hB⟩ := free_inBase_to hb
  refine ⟨fun l hl => ?_, ?_⟩
  · simp only [List.map_append, List.map_map, List.mem_append, List.mem_map,
      Function.comp_def] at hl
    rcases hl with ⟨π, hπ, rfl⟩ | ⟨l', hl', rfl⟩
    · exact hR π hπ
    · exact hΔ.1 l' hl'
  · rw [List.map_append, List.map_append, Predicate.allHold_append, Predicate.allHold_append,
      ← allHold_free_binder, ← allHold_free_binder, hB, hΔ.2, Bool.true_and, Bool.and_true]
    exact hr

/-- A free point holding values of the context's entries has an integer at each of their `Int`
leaves, and their facts hold. -/
theorem free_inBinders_to : {Δ : List Binder} → {v : Predicate → Bool} → {ns : Loc → Option Int} →
    {ps : Loc → BaseTy → Bool} → {hc : LocCoherent (Predicate.readIn v ns)} →
    Theory.free.inBinders ⟨(v, ns, ps), hc⟩ Δ →
    (∀ l ∈ binderIntLocs Δ, (ns l).isSome) ∧
      Predicate.allHold (Predicate.classical (Predicate.readIn v ns)) (binderFacts Δ) = true
  | [], _, _, _, _, _ => ⟨fun _ h => (by simp [binderIntLocs] at h), rfl⟩
  | .dom _ :: Δ, v, ns, ps, hc, h | .root _ :: Δ, v, ns, ps, hc, h => by
      obtain ⟨ht, hΔ⟩ := h
      rw [free_binder] at hΔ
      obtain ⟨hRΔ, hBΔ⟩ := free_inBinders_to hΔ
      exact free_inBinders_held ht ⟨hRΔ, by rw [← allHold_free_binder]; exact hBΔ⟩
  | .alias _ :: Δ, _, _, _, _, h => free_inBinders_to (Δ := Δ) h

/-- A free point with an integer at each `Int` leaf of a function binder or a root and the binders
outside it, where their facts hold, and in every other primitive base, holds a value of the entry's
type at its binder. -/
theorem free_held_of {Δ : List Binder} {t : Ty} {v : Predicate → Bool} {ns : Loc → Option Int}
    (hc : LocCoherent (Predicate.readIn v ns))
    (hR : ∀ l ∈ (t.intLeafPaths.map (0, ·) ++ binderIntLocs Δ).map Loc.outer, (ns l).isSome)
    (hB : Predicate.allHold (Predicate.classical (Predicate.readIn v ns))
        ((t.leafBounds ++ t.refinementsIn Δ ++ binderFacts Δ).map Predicate.atBinder) = true) :
    Theory.free.inTypeIn (Theory.free.binder ⟨(v, ns, fun _ _ => true), hc⟩) Δ t ∧
      (∀ l ∈ binderIntLocs Δ, (ns l.outer).isSome) ∧
      Predicate.allHold (Predicate.classical (Predicate.readIn (fun a => v a.atBinder)
        fun l => ns (l.1 + 1, l.2))) (binderFacts Δ) = true := by
  rw [List.map_append, List.map_append, Predicate.allHold_append, Predicate.allHold_append,
    Bool.and_eq_true, Bool.and_eq_true, ← allHold_free_binder, ← allHold_free_binder,
    ← allHold_free_binder] at hB
  obtain ⟨⟨hb, hr⟩, hBΔ⟩ := hB
  have hRt : ∀ π ∈ t.intLeafPaths, (ns (1, π)).isSome := fun π hπ =>
    hR (1, π) (List.mem_map.mpr ⟨(0, π), List.mem_append_left _ (List.mem_map_of_mem hπ), rfl⟩)
  have hRΔ : ∀ l ∈ binderIntLocs Δ, (ns l.outer).isSome := fun l hl =>
    hR l.outer (List.mem_map.mpr ⟨l, List.mem_append_right _ hl, rfl⟩)
  refine ⟨?_, hRΔ, hBΔ⟩
  rw [free_binder]
  exact ⟨free_inBase_of hc.binder hRt hb, hr⟩

/-- A free point with an integer at each `Int` leaf of the context's function binders and roots,
where their facts hold, and in every other primitive base, holds values of the context's entries. -/
theorem free_inBinders_of : {Δ : List Binder} → {v : Predicate → Bool} → {ns : Loc → Option Int} →
    (hc : LocCoherent (Predicate.readIn v ns)) →
    (∀ l ∈ binderIntLocs Δ, (ns l).isSome) →
    Predicate.allHold (Predicate.classical (Predicate.readIn v ns)) (binderFacts Δ) = true →
    Theory.free.inBinders ⟨(v, ns, fun _ _ => true), hc⟩ Δ
  | [], _, _, _, _, _ => trivial
  | .dom _ :: Δ, v, ns, hc, hR, hB | .root _ :: Δ, v, ns, hc, hR, hB => by
      obtain ⟨ht, hRΔ, hBΔ⟩ := free_held_of (Δ := Δ) hc hR hB
      refine ⟨ht, ?_⟩
      rw [free_binder]
      exact free_inBinders_of hc.binder hRΔ hBΔ
  | .alias _ :: Δ, _, _, hc, hR, hB => free_inBinders_of (Δ := Δ) hc hR hB

/-- The locations a free entailment gives an integer: the paths of the type's `Int` leaves, and
the context's. -/
def entailsIntLocs (Δ : List Binder) (t : Ty) : List Loc :=
  t.intLeafPaths.map (0, ·) ++ binderIntLocs Δ

/-- The free theory entails where the held set, the leaves' bounds, and the context's facts entail
under every reading at integers that gives each `Int` leaf one, the held and demanded sets read in
the context. -/
theorem free_entails_iff {Δ : List Binder} {t : Ty} {H D : List Predicate} :
    Theory.free.Entails Δ t H D ↔
      LocBoundEntails (entailsIntLocs Δ t)
        (binderFacts Δ ++ t.leafBounds ++ H.map (·.relocate (ctxLoc Δ)))
        (D.map (·.relocate (ctxLoc Δ))) := by
  constructor
  · intro h v ns hc hR hbH
    rw [Predicate.allHold_append, Predicate.allHold_append, Bool.and_eq_true,
      Bool.and_eq_true] at hbH
    obtain ⟨⟨hΔ, hb⟩, hH⟩ := hbH
    refine h ⟨(v, ns, fun _ _ => true), hc⟩
      (free_inBinders_of hc (fun l hl => hR l (List.mem_append_right _ hl)) hΔ)
      (free_inBase_of hc
        (fun π hπ => hR (0, π) (List.mem_append_left _ (List.mem_map_of_mem hπ))) hb) hH
  · intro h p hΔ hp hH
    rcases p with ⟨⟨v, ns, ps⟩, hc⟩
    obtain ⟨hR, hb⟩ := free_inBase_to hp
    obtain ⟨hRΔ, hbΔ⟩ := free_inBinders_to hΔ
    refine h v ns hc (fun l hl => ?_) ?_
    · rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hl
        exact hR π hπ
      · exact hRΔ l hl
    · rw [Predicate.allHold_append, Predicate.allHold_append, hbΔ, hb]
      exact hH

/-- The free theory's answers. -/
def freeAsk : Ask := fun Δ t H D =>
  locBoundEntails (entailsIntLocs Δ t)
    (binderFacts Δ ++ t.leafBounds ++ H.map (·.relocate (ctxLoc Δ))) (D.map (·.relocate (ctxLoc Δ)))

theorem freeAsk_decides : Theory.free.Decides freeAsk := fun Δ t H D => by
  rw [freeAsk, locBoundEntails_iff, free_entails_iff]

/-! ## The free theory entails least -/

/-- The free point reading as `p` does: its atoms, the integers at the locations holding an `Int`,
and the other primitive bases. -/
noncomputable def Theory.freePoint (T : Theory) (p : T.Point) : Theory.free.Point :=
  haveI := fun (l : Loc) b => Classical.propDecidable (T.prim (T.binders p l.1) l.2 b)
  ⟨(T.atom p, T.numsOf p, fun l b => decide (T.prim (T.binders p l.1) l.2 b)), by
    show LocCoherent (Predicate.readIn (T.atom p) (T.numsOf p))
    rw [← T.atom_eq_readIn p]
    exact T.locCoherent p⟩

/-- A theory's atoms read `not` classically. -/
theorem Theory.classical_atom (T : Theory) (p : T.Point) (a : Predicate) :
    Predicate.classical (T.atom p) a = T.atom p a := by
  cases a with
  | unop op x =>
      by_cases hop : op = "not"
      · subst hop
        simp only [Predicate.classical, if_true, T.atom_not,
          Predicate.holds_eq_truth (T.atom_not p)]
      · simp only [Predicate.classical, if_neg hop]
  | _ => rfl

theorem Theory.free_atom_freePoint (T : Theory) (p : T.Point) :
    Theory.free.atom (T.freePoint p) = T.atom p := by
  funext a
  show Predicate.classical (Predicate.readIn (T.atom p) (T.numsOf p)) a = T.atom p a
  rw [← T.atom_eq_readIn p]
  exact T.classical_atom p a

/-- `p`'s free point's first binder is the free point of `p`'s first binder. -/
theorem Theory.free_binder_freePoint (T : Theory) (p : T.Point) :
    Theory.free.binder (T.freePoint p) = T.freePoint (T.binder p) := by
  apply Subtype.ext
  show (fun a => T.atom p a.atBinder, _, _) = (T.atom (T.binder p), _, _)
  congr 1
  · funext a
    exact (T.atom_binder p a).symm

/-- `p`'s free point is in a leaf exactly where `p` is. -/
theorem Theory.free_inLeaf_freePoint (T : Theory) (p : T.Point) (π : Path) (l : Ty) :
    Theory.free.inLeaf (T.freePoint p) π l ↔ T.inLeaf p π l := by
  have hnum : T.prim p π .int → T.numsOf p (0, π) = some (T.num p π) := fun hi => by
    simp [Theory.numsOf, Theory.binders, hi]
  have hnone : ¬ T.prim p π .int → T.numsOf p (0, π) = none := fun hi => by
    simp [Theory.numsOf, Theory.binders, hi]
  cases l with
  | base b =>
      by_cases hb : b = .int
      · subst hb
        simp only [Theory.inLeaf, Theory.free, Theory.freePoint]
        by_cases hi : T.prim p π .int
        · simp [hnum hi, hi]
        · simp [hnone hi, hi]
      · simp [Theory.inLeaf, Theory.free, Theory.freePoint, Theory.binders, hb]
  | uintRange n =>
      simp only [Theory.inLeaf, Theory.below, Theory.free, Theory.freePoint]
      by_cases hi : T.prim p π .int
      · simp [hnum hi, hi]
      · simp [hnone hi, hi]
  | _ => exact Iff.rfl

theorem Theory.free_inBase_freePoint (T : Theory) (p : T.Point) (t : Ty) :
    Theory.free.inBase (T.freePoint p) t ↔ T.inBase p t :=
  forall₂_congr fun e _ => T.free_inLeaf_freePoint p e.1 e.2

theorem Theory.free_inType_freePoint (T : Theory) (p : T.Point) (t : Ty) :
    Theory.free.inType (T.freePoint p) t ↔ T.inType p t := by
  simp only [Theory.inType, T.free_inBase_freePoint, T.free_atom_freePoint]

theorem Theory.free_inTypeIn_freePoint (T : Theory) (p : T.Point) (Δ : List Binder) (t : Ty) :
    Theory.free.inTypeIn (T.freePoint p) Δ t ↔ T.inTypeIn p Δ t := by
  simp only [Theory.inTypeIn, T.free_inBase_freePoint, T.free_atom_freePoint]

theorem Theory.free_inBinders_freePoint (T : Theory) :
    (Δ : List Binder) → (p : T.Point) → (Theory.free.inBinders (T.freePoint p) Δ ↔ T.inBinders p Δ)
  | [], _ => Iff.rfl
  | .dom _ :: Δ, p | .root _ :: Δ, p => by
      simp only [Theory.inBinders, T.free_binder_freePoint, T.free_inTypeIn_freePoint,
        T.free_inBinders_freePoint Δ (T.binder p)]
  | .alias _ :: Δ, p => T.free_inBinders_freePoint Δ p

/-- The free theory entails least: a free entailment holds in every theory. -/
theorem Theory.Entails.of_free {T : Theory} {Δ : List Binder} {t : Ty} {H D : List Predicate}
    (h : Theory.free.Entails Δ t H D) : T.Entails Δ t H D := by
  intro p hΔ hp hH
  rw [← T.free_atom_freePoint p] at hH ⊢
  exact h _ ((T.free_inBinders_freePoint Δ p).mpr hΔ) ((T.free_inBase_freePoint p t).mpr hp) hH

/-- A free `Within` holds in every theory. -/
theorem Theory.Within.of_free {T : Theory} {Δ : List Binder} {x y : Ty}
    (h : Theory.free.Within Δ x y) : T.Within Δ x y := by
  intro p hΔ hp hx
  rw [← T.free_atom_freePoint p] at hx ⊢
  obtain ⟨hy, hyr⟩ := h _ ((T.free_inBinders_freePoint Δ p).mpr hΔ)
    ((T.free_inBase_freePoint p x).mpr hp) hx
  exact ⟨(T.free_inBase_freePoint p y).mp hy, hyr⟩

/-- Every theory entails what the free theory does (`Theory.Entails.of_free`). -/
theorem Theory.entails_of_freeAsk {T : Theory} {Δ : List Binder} {t : Ty} {H D : List Predicate}
    (h : freeAsk Δ t H D = true) : T.Entails Δ t H D :=
  Theory.Entails.of_free ((freeAsk_decides Δ t H D).mp h)

end CclFormal
