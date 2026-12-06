import CclFormal.Formula

/-!
# Theories: what a refinement predicate means

The subtype relation decides a refinement demand by entailment in a theory of the predicates. In
the Rust the theory is the SMT solver's: `constrain_refined` asks `smt_sub_guarded` whether the
held refinements entail the demanded ones at the value's base, and `smt_sub_at` whether they also
put the value in a range target. The model leaves the theory a parameter, so the relation and its
metatheory hold for every theory, and the differential oracle supplies the answers the Rust's
solver gave.

A theory has points: a value for the refined element and for every free name a predicate reads.
At each point an atomic predicate is true or false, and `and` and `or` are interpreted as
`Predicate.holds` reads them (`Formula.lean`). Each point's atoms are coherent (`Coherent`): at
most one atom `__elem == 𝑙` holds, and a bound `__elem < 𝑚` that holds makes every wider bound hold.
Each point carries an integer, `num`. At a point whose element is an `Int`, the atoms comparing the
element with an integer literal read `num` as `Predicate.boundAt` does. A point's element belongs to
a leaf base or not: `prim` for a primitive, and `below` for a range, whose `0..𝑛` holds the points
of `Int` whose integer is from 0 below `𝑛`. The theory reads no other part of a base, so entailment
at a compound base ranges over every point.

`Entails` and `EntailsAt` are the two questions. Coherent entailment holds in every theory
(`Theory.Entails.of_coherent`). At `Int` and at a range, entailment under every coherent reading of
the comparison atoms at an integer does too (`Theory.Entails.of_bound`). `Theory.free` assigns every
atom freely within coherence except those readings, and entails least: a derivation in it is one in
every theory (`Theory.Entails.of_free`).
-/

namespace CclFormal

/-- A theory of refinement predicates: its points, the truth of an atom at each, the integer each
point's comparison atoms read, and the primitive bases each point's element belongs to. -/
structure Theory where
  /-- A value for the refined element and for every free name. -/
  Point : Type
  /-- The truth of an atomic predicate at a point. -/
  atom : Point → Predicate → Bool
  /-- Whether the point's element is a value of a primitive base. -/
  prim : Point → BaseTy → Prop
  /-- The integer the point's comparison atoms read. -/
  num : Point → Int
  /-- At a point whose element is an `Int`, an atom comparing the element with an integer literal
  holds as it does of `num`. -/
  atom_boundAt : ∀ p a b, prim p .int → a.boundAt (num p) = some b → atom p a = b
  /-- Every integer is some point's, at a point holding an `Int`. -/
  num_onto : ∀ m : Int, ∃ p, prim p .int ∧ num p = m
  /-- Every point assigns its atoms coherently: at most one atom `__elem == 𝑙` holds, and a bound
  `__elem < 𝑚` that holds makes every bound `__elem < 𝑛` with `𝑚 ≤ 𝑛` hold. -/
  atom_coherent : ∀ p, Coherent (atom p)

namespace Theory

variable (T : Theory)

/-- Whether the point's element is an `Int` from 0 below `𝑛`: a value of `0..𝑛`. -/
def below (p : T.Point) (n : Nat) : Prop := T.prim p .int ∧ 0 ≤ T.num p ∧ T.num p < n

theorem below_mono {p : T.Point} {m n : Nat} (h : T.below p m) (hmn : m ≤ n) : T.below p n :=
  ⟨h.1, h.2.1, by have := h.2.2; omega⟩

theorem below_int {p : T.Point} {n : Nat} (h : T.below p n) : T.prim p .int := h.1

/-- `0..0` has no element. -/
theorem below_zero (p : T.Point) : ¬ T.below p 0 := fun h => by have := h.2; omega

/-- Every natural number is some point's element: one below `𝑚 + 1` and not below `𝑚`. -/
theorem below_succ (m : Nat) : ∃ p, T.below p (m + 1) ∧ ¬ T.below p m := by
  obtain ⟨p, hp, hm⟩ := T.num_onto m
  exact ⟨p, ⟨hp, by omega, by omega⟩, fun h => by have := h.2.2; omega⟩

/-- The atoms of a point holding an `Int` are the reading of its comparison atoms at its integer. -/
theorem atom_eq_readAt (p : T.Point) (hp : T.prim p .int) :
    T.atom p = Predicate.readAt (T.atom p) (T.num p) := by
  funext a
  unfold Predicate.readAt
  cases h : a.boundAt (T.num p) with
  | none => rfl
  | some b => exact T.atom_boundAt p a b hp h

/-- A point holding an `Int` where `range_bound 𝑛` holds is a value of `0..𝑛`. -/
theorem below_of_rangeBound {p : T.Point} {n : Nat} (hp : T.prim p .int)
    (h : Predicate.allHold (T.atom p) (rangeBound n) = true) : T.below p n := by
  rw [T.atom_eq_readAt p hp, allHold_rangeBound] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨hp, h.1, h.2⟩

/-- Whether a point's element is a value of the base `b`. The theory reads a primitive and a
range; every point is in a compound base. -/
def inBase (p : T.Point) : Ty → Prop
  | .base b => T.prim p b
  | .uintRange n => T.below p n
  | _ => True

/-- At every point in `b` where `H` holds, `D` holds: `smt_sub`'s question. -/
def Entails (b : Ty) (H D : List Predicate) : Prop :=
  ∀ p, T.inBase p b → Predicate.allHold (T.atom p) H = true →
    Predicate.allHold (T.atom p) D = true

/-- At every point in `b` where `H` holds, the element is in `r` and `D` holds: `smt_sub_at`'s
question, asked where `r` is a range `b` is not below. -/
def EntailsAt (b r : Ty) (H D : List Predicate) : Prop :=
  ∀ p, T.inBase p b → Predicate.allHold (T.atom p) H = true →
    T.inBase p r ∧ Predicate.allHold (T.atom p) D = true

variable {T}

/-- A point holding an `Int` reads coherently at its integer. -/
theorem coherent_readAt_num (p : T.Point) (hp : T.prim p .int) :
    Coherent (Predicate.readAt (T.atom p) (T.num p)) := by
  have := T.atom_coherent p
  rwa [T.atom_eq_readAt p hp] at this

/-- At `Int` and at a range, entailment under every coherent reading of the comparison atoms at an
integer holds in every theory. -/
theorem Entails.of_bound {b : Ty} {H D : List Predicate} (hb : inIntChain b = true)
    (h : BoundEntails H D) : T.Entails b H D := by
  intro p hp hH
  have hi : T.prim p .int := by
    match b, hb with
    | .base .int, _ => exact hp
    | .uintRange _, _ => exact hp.1
  have hc := coherent_readAt_num p hi
  rw [T.atom_eq_readAt p hi] at hH ⊢
  exact h (T.atom p) (T.num p) hc hH

theorem Entails.of_coherent {b : Ty} {H D : List Predicate} (h : CoherentEntails H D) :
    T.Entails b H D :=
  fun p _ hH => h (T.atom p) (T.atom_coherent p) hH

theorem Entails.of_prop {b : Ty} {H D : List Predicate} (h : PropEntails H D) :
    T.Entails b H D :=
  Entails.of_coherent h.coherent

theorem Entails.refl (b : Ty) (H : List Predicate) : T.Entails b H H :=
  fun _ _ h => h

theorem Entails.nil (b : Ty) (H : List Predicate) : T.Entails b H [] :=
  fun _ _ _ => rfl

/-- Two entailments compose through a middle base holding every point of the first. -/
theorem Entails.trans {b b' : Ty} {H M D : List Predicate} (h1 : T.Entails b H M)
    (hb : ∀ p, T.inBase p b → T.inBase p b') (h2 : T.Entails b' M D) : T.Entails b H D :=
  fun p hp hH => h2 p (hb p hp) (h1 p hp hH)

/-- A theory reading a point's element: the point whose element is `𝑚` is in `0..𝑛` exactly when
`𝑚 < 𝑛`. -/
theorem exists_not_below {m n : Nat} (h : m < n) : ∃ p, T.below p n ∧ ¬ T.below p m := by
  obtain ⟨p, hp, hnp⟩ := T.below_succ m
  exact ⟨p, T.below_mono hp h, hnp⟩

end Theory

/-! ## A range demand -/

/-- `constrain_refined`'s `range_demand`: the lhs base is `Int` or a wider range than the rhs
range, so being below the range is a demand of its own, which the solver decides together with the
refinements. -/
def rangeDemand : Ty → Ty → Bool
  | .base .int, .uintRange _ => true
  | .uintRange a, .uintRange b => decide (b < a)
  | _, _ => false

/-- A range demand's target is a range. -/
theorem rangeDemand_of_not_range {a b : Ty} (hb : ∀ n, b ≠ .uintRange n) :
    rangeDemand a b = false := by
  cases b with
  | uintRange n => exact absurd rfl (hb n)
  | _ =>
      cases a with
      | base x => cases x <;> rfl
      | _ => rfl

/-- A leaf base: a primitive or a range. These are the bases a theory reads (`Theory.inBase`), and
the only ones a range demand relates. -/
def Ty.isLeaf : Ty → Bool
  | .base _ | .uintRange _ => true
  | _ => false

theorem rangeDemand_leaf_left {a b : Ty} (h : rangeDemand a b = true) : a.isLeaf = true := by
  match a, b, h with
  | .base .int, .uintRange _, _ | .uintRange _, .uintRange _, _ => rfl

theorem rangeDemand_leaf_right {a b : Ty} (h : rangeDemand a b = true) : b.isLeaf = true := by
  match a, b, h with
  | .base .int, .uintRange _, _ | .uintRange _, .uintRange _, _ => rfl

/-- Every point is in a base that is not a leaf. -/
theorem Theory.inBase_of_not_leaf {T : Theory} {t : Ty} (h : t.isLeaf = false) (p : T.Point) :
    T.inBase p t := by
  cases t <;> first | trivial | simp [Ty.isLeaf] at h

/-- A range demand reads two leaves: some point of the lhs base is outside the range. -/
theorem rangeDemand_escapes (T : Theory) {b r : Ty} (h : rangeDemand b r = true) :
    ∃ p, T.inBase p b ∧ ¬ T.inBase p r := by
  match b, r, h with
  | .base .int, .uintRange m, _ =>
      obtain ⟨p, hp, hnp⟩ := T.below_succ m
      exact ⟨p, T.below_int hp, hnp⟩
  | .uintRange a, .uintRange m, h =>
      obtain ⟨p, hp, hnp⟩ := T.exists_not_below (of_decide_eq_true h)
      exact ⟨p, hp, hnp⟩

/-! ## Asking a theory -/

/-- The two questions a subtype check asks: `ask b none H D` is `Entails b H D` and
`ask b (some r) H D` is `EntailsAt b r H D`. -/
abbrev Ask := Ty → Option Ty → List Predicate → List Predicate → Bool

/-- `ask` answers both questions as `T` does, the second wherever the check asks it. -/
def Theory.Decides (T : Theory) (ask : Ask) : Prop :=
  (∀ b H D, ask b none H D = true ↔ T.Entails b H D) ∧
    ∀ b r H D, rangeDemand b r = true → (ask b (some r) H D = true ↔ T.EntailsAt b r H D)

/-! ## The free theory -/

/-- A free point's atoms: an assignment beside an optional integer, which reads the comparison
atoms at the integer where there is one. -/
def freeAtom : (Predicate → Bool) × Option Int → Predicate → Bool
  | (v, some m) => Predicate.readAt v m
  | (v, none) => v

/-- The theory that assigns atoms freely within coherence: a point is an assignment beside an
optional integer, whose atoms are coherent. A point with an integer holds an `Int`, reads the
comparison atoms at that integer and every other atom by its assignment, and is in every primitive
base. A point without one reads every atom by its assignment and is in every primitive base but
`Int`. -/
def Theory.free : Theory where
  Point := {q : (Predicate → Bool) × Option Int // Coherent (freeAtom q)}
  atom p := freeAtom p.1
  prim p b := p.1.2.isSome ∨ b ≠ .int
  num p := p.1.2.getD 0
  atom_boundAt p a b hp h := by
    rcases p with ⟨⟨v, _ | m⟩, _⟩
    · simp at hp
    · dsimp only [Option.getD_some] at h
      simp [freeAtom, Predicate.readAt, h]
  num_onto m :=
    ⟨⟨(fun _ => false, some m), Coherent.allFalse.readAt m⟩, .inl rfl, rfl⟩
  atom_coherent p := p.2

/-- The refinements that keep a free point's element in a base: the range's bound for a range, and
none for any other base, which every free point with an integer is in. -/
def baseBound : Ty → List Predicate
  | .uintRange n => rangeBound n
  | _ => []

theorem free_inBase_some {v : Predicate → Bool} {m : Int} (hc : Coherent (freeAtom (v, some m)))
    (b : Ty) :
    Theory.free.inBase ⟨(v, some m), hc⟩ b ↔
      Predicate.allHold (Predicate.readAt v m) (baseBound b) = true := by
  cases b with
  | uintRange n =>
      rw [baseBound, allHold_rangeBound]
      simp [Theory.inBase, Theory.below, Theory.free]
  | _ => simp [Theory.inBase, Theory.free, baseBound, Predicate.allHold]

/-- A free point without an integer is in neither `Int` nor a range. -/
theorem free_none_not_inBase {b : Ty} (hb : inIntChain b = true) {v : Predicate → Bool}
    (hc : Coherent (freeAtom (v, none))) : ¬ Theory.free.inBase ⟨(v, none), hc⟩ b := by
  intro hp
  match b, hb with
  | .base .int, _ => simp [Theory.inBase, Theory.free] at hp
  | .uintRange _, _ => simp [Theory.inBase, Theory.below, Theory.free] at hp

/-- Every free point is in a base off the `Int` chain. -/
theorem free_inBase_of_not_inIntChain {b : Ty} (hb : inIntChain b = false)
    (p : Theory.free.Point) : Theory.free.inBase p b := by
  cases b with
  | base x =>
      cases x <;> simp_all [inIntChain, Theory.inBase, Theory.free]
  | uintRange _ => simp [inIntChain] at hb
  | _ => trivial

/-- At `Int` and at a range, the free theory entails at every element under every coherent
reading, from the held set and the base's bound. -/
theorem free_entails_iff_bound {b : Ty} (hb : inIntChain b = true) {H D : List Predicate} :
    Theory.free.Entails b H D ↔ BoundEntails (baseBound b ++ H) D := by
  constructor
  · intro h v m hc hbH
    rw [Predicate.allHold_append, Bool.and_eq_true] at hbH
    exact h ⟨(v, some m), hc⟩ ((free_inBase_some hc b).mpr hbH.1) hbH.2
  · intro h p hp hH
    rcases p with ⟨⟨v, _ | m⟩, hc⟩
    · exact absurd hp (free_none_not_inBase hb hc)
    · exact h v m hc (by rw [Predicate.allHold_append, (free_inBase_some hc b).mp hp]; exact hH)

/-- Off the `Int` chain, the free theory entails coherently: a point without an integer reads every
atom by its assignment. -/
theorem free_entails_iff_coherent {b : Ty} (hb : inIntChain b = false) {H D : List Predicate} :
    Theory.free.Entails b H D ↔ CoherentEntails H D := by
  constructor
  · intro h v hv hH
    exact h ⟨(v, none), hv⟩ (free_inBase_of_not_inIntChain hb _) hH
  · intro h p _ hH
    exact h _ p.2 hH

/-- The free theory's answers: at `Int` and at a range, entailment at every element under every
coherent reading, from the held set and the bases' bounds; coherent entailment at any other base. -/
def freeAsk : Ask
  | b, none, H, D => if inIntChain b then boundEntails (baseBound b ++ H) D else coherentEntails H D
  | b, some r, H, D => boundEntails (baseBound b ++ H) (baseBound r ++ D)

theorem freeAsk_decides : Theory.free.Decides freeAsk := by
  constructor
  · intro b H D
    cases hb : inIntChain b
    · simp only [freeAsk, hb, Bool.false_eq_true, reduceIte, coherentEntails_iff]
      exact (free_entails_iff_coherent hb).symm
    · simp only [freeAsk, hb, reduceIte, boundEntails_iff]
      exact (free_entails_iff_bound hb).symm
  · intro b r H D hrd
    have hb : inIntChain b = true := by
      match b, r, hrd with
      | .base .int, .uintRange _, _ | .uintRange _, .uintRange _, _ => rfl
    simp only [freeAsk, boundEntails_iff]
    constructor
    · intro h p hp hH
      rcases p with ⟨⟨v, _ | m⟩, hc⟩
      · exact absurd hp (free_none_not_inBase hb hc)
      · have := h v m hc (by rw [Predicate.allHold_append, (free_inBase_some hc b).mp hp]; exact hH)
        rw [Predicate.allHold_append, Bool.and_eq_true] at this
        exact ⟨(free_inBase_some hc r).mpr this.1, this.2⟩
    · intro h v m hc hbH
      rw [Predicate.allHold_append, Bool.and_eq_true] at hbH
      obtain ⟨h1, h2⟩ := h ⟨(v, some m), hc⟩ ((free_inBase_some hc b).mpr hbH.1) hbH.2
      rw [Predicate.allHold_append, (free_inBase_some hc r).mp h1]
      exact h2

/-! ## The free theory entails least -/

/-- Every theory's point reads as a free point in each base it is in: one holding an `Int` as its
atoms beside its integer (`Theory.atom_eq_readAt`), and any other as its atoms alone. -/
theorem free_point_of {T : Theory} (p : T.Point) :
    ∃ q : Theory.free.Point, Theory.free.atom q = T.atom p ∧ ∀ b, T.inBase p b → Theory.free.inBase q b := by
  by_cases hi : T.prim p .int
  · refine ⟨⟨(T.atom p, some (T.num p)), T.coherent_readAt_num p hi⟩,
      (T.atom_eq_readAt p hi).symm, fun b hb => ?_⟩
    cases b with
    | uintRange n => exact ⟨.inl rfl, hb.2⟩
    | _ => first | exact .inl rfl | trivial
  · refine ⟨⟨(T.atom p, none), T.atom_coherent p⟩, rfl, fun b hb => ?_⟩
    cases b with
    | base x => exact .inr fun h => hi (h ▸ hb)
    | uintRange n => exact absurd hb.1 hi
    | _ => trivial

/-- The free theory entails least: a free entailment holds in every theory. -/
theorem Theory.Entails.of_free {T : Theory} {b : Ty} {H D : List Predicate}
    (h : Theory.free.Entails b H D) : T.Entails b H D := by
  intro p hp hH
  obtain ⟨q, hq, hb⟩ := free_point_of p
  rw [← hq] at hH ⊢
  exact h q (hb b hp) hH

/-- A free entailment into a range demand's target holds in every theory. -/
theorem Theory.EntailsAt.of_free {T : Theory} {b r : Ty} {H D : List Predicate}
    (hrd : rangeDemand b r = true) (h : Theory.free.EntailsAt b r H D) :
    T.EntailsAt b r H D := by
  intro p hp hH
  have hi : T.prim p .int := by
    match b, r, hrd with
    | .base .int, .uintRange _, _ => exact hp
    | .uintRange _, .uintRange _, _ => exact hp.1
  have hc := T.coherent_readAt_num p hi
  rw [T.atom_eq_readAt p hi] at hH ⊢
  obtain ⟨hr, hD⟩ := h ⟨(T.atom p, some (T.num p)), hc⟩ (by
    match b, r, hrd with
    | .base .int, .uintRange _, _ => exact .inl rfl
    | .uintRange _, .uintRange _, _ => exact ⟨.inl rfl, hp.2⟩) hH
  refine ⟨?_, hD⟩
  match b, r, hrd, hr with
  | .base .int, .uintRange _, _, hr | .uintRange _, .uintRange _, _, hr => exact ⟨hi, hr.2⟩

end CclFormal
