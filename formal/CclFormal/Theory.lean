import CclFormal.Formula

/-!
# Theories: what a refinement predicate means

The subtype relation decides a refinement demand by entailment in a theory of the predicates. In
the Rust the theory is the SMT solver's: `constrain_refined` asks `smt_sub_guarded` whether the
held refinements entail the demanded ones, and `smt_sub_at` whether they also put the value in a
range target. The model leaves the theory a parameter, so the relation and its metatheory hold for
every theory, and the differential oracle supplies the answers the Rust's solver gave.

A theory reads a value through its paths: the tuple positions and record fields reached from the
root (`Path`, `Formula.lean`). A point gives a value at every path and to every free name a
predicate reads. At each point an atomic predicate is true or false, and `and` and `or` are
interpreted as `Predicate.holds` reads them. Each point's atoms are coherent at every path
(`PathCoherent`): of the atoms about the value at a path, at most one `==` with a literal holds, and
a bound below `𝑚` that holds makes every wider bound hold. Each point carries an integer at each
path, `num`. At a path whose value is an `Int`, the atoms comparing the value there with an integer
literal read `num` as `Predicate.boundAt` does (`atom_boundAt`). The value at a path belongs to a
primitive base or not (`prim`), and to a range `0..𝑛` where it is an `Int` from 0 below `𝑛`
(`below`).

A type's **leaves** are the bases the theory reads, at their paths: a product's are its positions'
and fields', a refinement's are its base's, and every other type is one (`Ty.leaves`). A function, a
variant, a data source and `Txn` are leaves the theory reads nothing of. A type's **lifted
refinements** are its own and its positions' and fields' refinements, each read at the root
(`Ty.liftedRefinements`). A point is in a type where the value at each leaf's path belongs to the
leaf (`Theory.inBase`), and `Within x y` holds where every point in `x` satisfying `x`'s lifted
refinements is in `y` and satisfies `y`'s.

Coherent entailment holds in every theory (`Theory.Entails.of_coherent`). `Theory.free` assigns
every atom freely within coherence except the comparisons read at integers, and entails least: a
derivation in it is one in every theory (`Theory.Entails.of_free`).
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

/-- The lifted refinements of the positions `ts`, the first at position `i`. -/
def Ty.liftedRefinementsSeq (π : Path) (i : Nat) : List Ty → List Predicate
  | [] => []
  | t :: ts => Ty.liftedRefinements (π ++ [.idx i]) t ++ Ty.liftedRefinementsSeq π (i + 1) ts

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
        Ty.liftedRefinementsSeq_append π σ (i + 1) ts]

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

/-- A lifted refinement of positions is one of one of them, at its position's path. -/
theorem Ty.mem_liftedRefinementsSeq {σ : Path} {q : Predicate} : {i : Nat} → {ts : List Ty} →
    (q ∈ Ty.liftedRefinementsSeq σ i ts ↔
      ∃ (j : Nat) (t : Ty), ts[j]? = some t ∧ q ∈ t.liftedRefinements (σ ++ [.idx (i + j)]))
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

/-! ## Theories -/

/-- A theory of refinement predicates: its points, the truth of an atom at each, the integer each
point's comparison atoms read at each path, and the primitive bases the value at each path belongs
to. -/
structure Theory where
  /-- A value at every path of the root and for every free name. -/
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

/-- At every point in `t` where `H` holds, `D` holds: `smt_sub`'s question, with the value's
leaves as its sorts. -/
def Entails (t : Ty) (H D : List Predicate) : Prop :=
  ∀ p, T.inBase p t → Predicate.allHold (T.atom p) H = true →
    Predicate.allHold (T.atom p) D = true

/-- Every point in `x` satisfying `x`'s lifted refinements is in `y` and satisfies `y`'s. -/
def Within (x y : Ty) : Prop :=
  ∀ p, T.inBase p x → Predicate.allHold (T.atom p) (x.liftedRefinements []) = true →
    T.inBase p y ∧ Predicate.allHold (T.atom p) (y.liftedRefinements []) = true

variable {T}

theorem Within.refl (x : Ty) : T.Within x x := fun _ h1 h2 => ⟨h1, h2⟩

theorem Within.trans {x y z : Ty} (h1 : T.Within x y) (h2 : T.Within y z) : T.Within x z :=
  fun p hp hx => let ⟨hy, hyr⟩ := h1 p hp hx; h2 p hy hyr

/-- Coherent entailment holds in every theory. -/
theorem Entails.of_coherent {t : Ty} {H D : List Predicate} (h : CoherentEntails H D) :
    T.Entails t H D :=
  fun p _ hH => h (T.atom p) (T.atom_coherent p).coherent hH

theorem Entails.of_prop {t : Ty} {H D : List Predicate} (h : PropEntails H D) : T.Entails t H D :=
  Entails.of_coherent h.coherent

theorem Entails.refl (t : Ty) (H : List Predicate) : T.Entails t H H :=
  fun _ _ h => h

theorem Entails.nil (t : Ty) (H : List Predicate) : T.Entails t H [] :=
  fun _ _ _ => rfl

/-- Two entailments compose through a middle type holding every point of the first. -/
theorem Entails.trans {t t' : Ty} {H M D : List Predicate} (h1 : T.Entails t H M)
    (ht : ∀ p, T.inBase p t → T.inBase p t') (h2 : T.Entails t' M D) : T.Entails t H D :=
  fun p hp hH => h2 p (ht p hp) (h1 p hp hH)

end Theory

/-! ## Reading a theory's point as integers at paths -/

/-- The integers a point gives the paths holding an `Int`. -/
noncomputable def Theory.numsOf (T : Theory) (p : T.Point) (π : Path) : Option Int :=
  haveI := Classical.propDecidable (T.prim p π .int)
  if T.prim p π .int then some (T.num p π) else none

/-- A comparison atom names a path, and is a comparison of the element with an integer literal
lifted to that path. -/
theorem Predicate.eq_lift_of_boundPath {a : Predicate} {π : Path} {n : Int}
    (h : a.boundPath = some (π, n)) :
    ∃ e : Predicate, a = e.lift π ∧ ∀ m, ∃ b, e.boundAt m = some b := by
  match a, h with
  | .binop op x y, h =>
      dsimp only [Predicate.boundPath] at h
      by_cases hlg : op = "lt" ∨ op = "ge"
      · rw [if_pos hlg] at h
        obtain ⟨k, rfl⟩ : ∃ k, y = .litInt k := by
          cases y <;> first | exact ⟨_, rfl⟩ | exact nomatch h
        cases hx : x.asPath with
        | none => rw [hx] at h; exact nomatch h
        | some σ =>
            rw [hx] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨.binop op .elem (.litInt k), ?_, fun m => ?_⟩
            · simp only [Predicate.lift, Predicate.eq_atPath_of_asPath hx]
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
          cases hy : y.asPath with
          | none => rw [hy] at h; exact nomatch h
          | some σ =>
              rw [hy] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨.binop op (.litInt k) .elem, ?_, fun m => ?_⟩
              · simp only [Predicate.lift, Predicate.eq_atPath_of_asPath hy]
              · dsimp only [Predicate.boundAt]
                exact ⟨_, if_pos hg⟩
        · rw [if_neg hg] at h
          exact nomatch h

/-- Every point's atoms are the reading of its comparison atoms at the integers it gives the paths
holding an `Int`. -/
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
      cases hp : a.boundPath with
      | none => rw [hp] at hb'; cases hb'
      | some pn =>
          obtain ⟨π, n⟩ := pn
          rw [hp] at hb'
          obtain ⟨e, rfl, he⟩ := Predicate.eq_lift_of_boundPath hp
          by_cases hi : T.prim p π .int
          · obtain ⟨b', hb'e⟩ := he (T.num p π)
            have hnum : T.numsOf p π = some (T.num p π) := by simp [Theory.numsOf, hi]
            rw [Predicate.boundIn_lift hnum hb'e] at hb
            cases hb
            exact T.atom_boundAt p π e _ hi hb'e
          · simp [Theory.numsOf, hi] at hb'

/-! ## Asking a theory -/

/-- `smt_sub`'s question: whether the refinements `H` entail `D` at the points of a type. -/
abbrev Ask := Ty → List Predicate → List Predicate → Bool

/-- `ask` answers as `T` does. -/
def Theory.Decides (T : Theory) (ask : Ask) : Prop :=
  ∀ t H D, ask t H D = true ↔ T.Entails t H D

/-! ## The free theory -/

/-- The theory that assigns atoms freely within coherence: a point is an assignment of truth to the
atoms, an optional integer at each path, and the primitive bases other than `Int` the value at each
path belongs to, whose reading is coherent. A path with an integer holds an `Int` and reads the
comparison atoms about it at that integer, and every other atom reads by the assignment. -/
def Theory.free : Theory where
  Point := {q : (Predicate → Bool) × (Path → Option Int) × (Path → BaseTy → Bool) //
    PathCoherent (Predicate.readIn q.1 q.2.1)}
  atom p := Predicate.readIn p.1.1 p.1.2.1
  prim p π b := if b = .int then (p.1.2.1 π).isSome = true else p.1.2.2 π b = true
  num p π := (p.1.2.1 π).getD 0
  atom_boundAt p π a b hp h := by
    rcases p with ⟨⟨v, ns, ps⟩, _⟩
    have hs : ns π = some ((ns π).getD 0) := by
      simp only at hp
      cases hn : ns π with
      | none => rw [hn] at hp; cases hp
      | some m => rfl
    simp only [Predicate.readIn, Predicate.boundIn_lift hs h, Option.getD_some]
  num_onto π m :=
    ⟨⟨(fun _ => false, fun _ => some m, fun _ _ => true), PathCoherent.allFalse.readIn _⟩, by simp,
      rfl⟩
  atom_coherent p := p.2

/-- Where the value at `π` is the integer `m`, `range_bound 𝑛` read at `π` holds exactly where
`0 ≤ m < 𝑛`. -/
theorem allHold_readIn_rangeBound (v : Predicate → Bool) {ns : Path → Option Int} {π : Path}
    {m : Int} (hm : ns π = some m) (n : Nat) :
    Predicate.allHold (Predicate.readIn v ns) ((rangeBound n).map (·.lift π)) =
      (decide (0 ≤ m) && decide (m < n)) := by
  simp only [rangeBound, List.map_cons, List.map_nil, Predicate.allHold, List.all_cons,
    List.all_nil, Bool.and_true]
  have hge : (geZero.lift π).holds (Predicate.readIn v ns) = decide (0 ≤ m) := by
    rw [Predicate.holds_lift]
    show (Predicate.readIn v ns) (geZero.lift π) = _
    simp only [Predicate.readIn, Predicate.boundIn_lift hm (Predicate.boundAt_geZero m),
      Option.getD_some]
  have hlt : ((ltBound n).lift π).holds (Predicate.readIn v ns) = decide (m < n) := by
    rw [Predicate.holds_lift]
    show (Predicate.readIn v ns) ((ltBound n).lift π) = _
    simp only [Predicate.readIn, Predicate.boundIn_lift hm (Predicate.boundAt_ltBound m n),
      Option.getD_some]
  rw [hge, hlt]

/-- A free point in a type has an integer at each path of an `Int` leaf, and the leaves' range
bounds hold there. -/
theorem free_inBase_to {v : Predicate → Bool} {ns : Path → Option Int} {ps : Path → BaseTy → Bool}
    {hc : PathCoherent (Predicate.readIn v ns)} {t : Ty}
    (h : Theory.free.inBase ⟨(v, ns, ps), hc⟩ t) :
    (∀ π ∈ t.intLeafPaths, (ns π).isSome) ∧
      Predicate.allHold (Predicate.readIn v ns) t.leafBounds = true := by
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
        have hs : ns σ = some ((ns σ).getD 0) := by
          simp only [Theory.free] at hi
          cases hm : ns σ with
          | none => rw [hm] at hi; cases hi
          | some m => rfl
        have hall := allHold_readIn_rangeBound v hs n
        have h0' : (decide (0 ≤ (ns σ).getD 0) && decide ((ns σ).getD 0 < n)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨h0, hn⟩
        rw [h0'] at hall
        exact (Predicate.allHold_iff _ _).mp hall q hqe
    | _ => simp at hqe

/-- A free point with an integer at each path of an `Int` leaf, where the leaves' range bounds
hold, and in every other primitive base, is in the type. -/
theorem free_inBase_of {v : Predicate → Bool} {ns : Path → Option Int} {t : Ty}
    (hc : PathCoherent (Predicate.readIn v ns))
    (hR : ∀ π ∈ t.intLeafPaths, (ns π).isSome)
    (hb : Predicate.allHold (Predicate.readIn v ns) t.leafBounds = true) :
    Theory.free.inBase ⟨(v, ns, fun _ _ => true), hc⟩ t := by
  intro e he
  obtain ⟨σ, l⟩ := e
  have hint : inIntChain l = true → (ns σ).isSome := fun hc =>
    hR σ (List.mem_filterMap.mpr ⟨(σ, l), he, by simp [hc]⟩)
  cases l with
  | base b =>
      by_cases hbi : b = .int
      · subst hbi
        simpa [Theory.inLeaf, Theory.free] using hint rfl
      · simp [Theory.inLeaf, Theory.free, hbi]
  | uintRange n =>
      have hs := hint rfl
      cases hm : ns σ with
      | none => rw [hm] at hs; cases hs
      | some m =>
          have hall : Predicate.allHold (Predicate.readIn v ns)
              ((rangeBound n).map (·.lift σ)) = true := by
            rw [Predicate.allHold_iff] at hb ⊢
            exact fun q hq => hb q (List.mem_flatMap.mpr ⟨(σ, .uintRange n), he, hq⟩)
          rw [allHold_readIn_rangeBound v hm n] at hall
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
          simp [Theory.inLeaf, Theory.below, Theory.free, hm, hall]
  | _ => trivial

/-- The free theory entails where the held set and the leaves' bounds entail under every reading at
integers that gives each `Int` leaf one. -/
theorem free_entails_iff {t : Ty} {H D : List Predicate} :
    Theory.free.Entails t H D ↔ PathBoundEntails t.intLeafPaths (t.leafBounds ++ H) D := by
  constructor
  · intro h v ns hc hR hbH
    rw [Predicate.allHold_append, Bool.and_eq_true] at hbH
    exact h ⟨(v, ns, fun _ _ => true), hc⟩ (free_inBase_of hc hR hbH.1) hbH.2
  · intro h p hp hH
    rcases p with ⟨⟨v, ns, ps⟩, hc⟩
    obtain ⟨hR, hb⟩ := free_inBase_to hp
    exact h v ns hc hR (by rw [Predicate.allHold_append, hb]; exact hH)

/-- The free theory's answers. -/
def freeAsk : Ask := fun t H D => pathBoundEntails t.intLeafPaths (t.leafBounds ++ H) D

theorem freeAsk_decides : Theory.free.Decides freeAsk := fun t H D => by
  rw [freeAsk, pathBoundEntails_iff, free_entails_iff]

/-! ## The free theory entails least -/

/-- The free point reading as `p` does: its atoms, the integers at the paths holding an `Int`, and
the other primitive bases. -/
noncomputable def Theory.freePoint (T : Theory) (p : T.Point) : Theory.free.Point :=
  haveI := fun π b => Classical.propDecidable (T.prim p π b)
  ⟨(T.atom p, T.numsOf p, fun π b => decide (T.prim p π b)), by
    show PathCoherent (Predicate.readIn (T.atom p) (T.numsOf p))
    rw [← T.atom_eq_readIn p]
    exact T.atom_coherent p⟩

theorem Theory.free_atom_freePoint (T : Theory) (p : T.Point) :
    Theory.free.atom (T.freePoint p) = T.atom p :=
  (T.atom_eq_readIn p).symm

/-- `p`'s free point is in a leaf exactly where `p` is. -/
theorem Theory.free_inLeaf_freePoint (T : Theory) (p : T.Point) (π : Path) (l : Ty) :
    Theory.free.inLeaf (T.freePoint p) π l ↔ T.inLeaf p π l := by
  have hnum : T.prim p π .int → T.numsOf p π = some (T.num p π) := fun hi => by
    simp [Theory.numsOf, hi]
  have hnone : ¬ T.prim p π .int → T.numsOf p π = none := fun hi => by
    simp [Theory.numsOf, hi]
  cases l with
  | base b =>
      by_cases hb : b = .int
      · subst hb
        simp only [Theory.inLeaf, Theory.free, Theory.freePoint]
        by_cases hi : T.prim p π .int
        · simp [hnum hi, hi]
        · simp [hnone hi, hi]
      · simp [Theory.inLeaf, Theory.free, Theory.freePoint, hb]
  | uintRange n =>
      simp only [Theory.inLeaf, Theory.below, Theory.free, Theory.freePoint]
      by_cases hi : T.prim p π .int
      · simp [hnum hi, hi]
      · simp [hnone hi, hi]
  | _ => exact Iff.rfl

theorem Theory.free_inBase_freePoint (T : Theory) (p : T.Point) (t : Ty) :
    Theory.free.inBase (T.freePoint p) t ↔ T.inBase p t :=
  forall₂_congr fun e _ => T.free_inLeaf_freePoint p e.1 e.2

/-- The free theory entails least: a free entailment holds in every theory. -/
theorem Theory.Entails.of_free {T : Theory} {t : Ty} {H D : List Predicate}
    (h : Theory.free.Entails t H D) : T.Entails t H D := by
  intro p hp hH
  rw [← T.free_atom_freePoint p] at hH ⊢
  exact h _ ((T.free_inBase_freePoint p t).mpr hp) hH

/-- A free `Within` holds in every theory. -/
theorem Theory.Within.of_free {T : Theory} {x y : Ty} (h : Theory.free.Within x y) :
    T.Within x y := by
  intro p hp hx
  rw [← T.free_atom_freePoint p] at hx ⊢
  obtain ⟨hy, hyr⟩ := h _ ((T.free_inBase_freePoint p x).mpr hp) hx
  exact ⟨(T.free_inBase_freePoint p y).mp hy, hyr⟩

end CclFormal
