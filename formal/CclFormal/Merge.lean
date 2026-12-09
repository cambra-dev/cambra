import CclFormal.Formula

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

/-! ## The `Int` chain

`absorb_uint_ranges` (`coalesce.rs`) settles the atoms `Int` and `0..𝑛` at one position by the
chain `0..𝑚 <: 0..𝑛 <: Int` for `𝑚 ≤ 𝑛`, and `chain_widest` (`compact.rs`) ranks a join's
bounds the same way.
-/

/-- A rank in the `Int` chain: `range 𝑛` for `0..𝑛`, and `int` above every range. -/
inductive ChainRank where
  | range (n : Nat)
  | int
deriving Repr, DecidableEq

namespace ChainRank

/-- Strictly below in the chain. -/
def lt : ChainRank → ChainRank → Bool
  | .range m, .range n => decide (m < n)
  | .range _, .int => true
  | .int, _ => false

/-- The wider of two ranks. -/
def max : ChainRank → ChainRank → ChainRank
  | .range m, .range n => .range (Max.max m n)
  | _, _ => .int

/-- What a positive merge keeps of a side of rank `own` beside a side of rank `other`, given the
truth `β` of each rank's range bound: the side's own range bound where `own` lies below `other`,
and everything otherwise. -/
def keepsBy (β : ChainRank → Bool) (own other : ChainRank) : Bool := !(own.lt other) || β own

/-- A truth of the range bounds under which a narrower range's bound implies a wider one's. -/
def BoundsMonotone (β : ChainRank → Bool) : Prop :=
  ∀ o t, o.lt t = true → β o = true → β t = true

theorem max_comm (a b : ChainRank) : a.max b = b.max a := by
  cases a <;> cases b <;> simp [max, Nat.max_comm]

theorem max_assoc (a b c : ChainRank) : (a.max b).max c = a.max (b.max c) := by
  cases a <;> cases b <;> cases c <;> simp [max, Nat.max_assoc]

theorem max_self (a : ChainRank) : a.max a = a := by
  cases a <;> simp [max]

theorem lt_self (a : ChainRank) : a.lt a = false := by
  cases a <;> simp [lt]

theorem lt_trans {a b c : ChainRank} (h1 : a.lt b = true) (h2 : b.lt c = true) :
    a.lt c = true := by
  cases a <;> cases b <;> cases c <;> simp only [lt, decide_eq_true_eq, reduceCtorEq] at * <;>
    omega

theorem lt_asymm {a b : ChainRank} (h : a.lt b = true) : b.lt a = false := by
  cases h' : b.lt a
  · rfl
  · have := lt_trans h h'
    rw [lt_self] at this
    cases this

/-- `a < b ≤ c`. -/
theorem lt_of_lt_of_not_lt {a b c : ChainRank} (h1 : a.lt b = true) (h2 : c.lt b = false) :
    a.lt c = true := by
  cases a <;> cases b <;> cases c <;>
    simp only [lt, decide_eq_true_eq, decide_eq_false_iff_not, reduceCtorEq] at * <;> omega

theorem eq_of_not_lt {a b : ChainRank} (h1 : a.lt b = false) (h2 : b.lt a = false) : a = b := by
  cases a <;> cases b <;>
    simp only [lt, decide_eq_false_iff_not, reduceCtorEq, range.injEq] at * <;> omega

/-- A rank lies below the wider of it and another exactly when it lies below the other. -/
theorem lt_max_right (o t : ChainRank) : o.lt (o.max t) = o.lt t := by
  cases o <;> cases t
  · simp only [lt, max]
    exact decide_eq_decide.mpr ⟨fun _ => by omega, fun _ => by omega⟩
  all_goals rfl

/-- The wider of two ranks lies below neither. -/
theorem max_lt_left (a b : ChainRank) : (a.max b).lt a = false := by
  cases a <;> cases b <;> simp only [lt, max, decide_eq_false_iff_not] <;> omega

theorem keepsBy_self (β : ChainRank → Bool) (a : ChainRank) : keepsBy β a a = true := by
  simp [keepsBy, lt_self]

/-- A side is kept toward the other side's rank exactly as toward the wider of the two. -/
theorem keepsBy_max (β : ChainRank → Bool) (o t : ChainRank) :
    keepsBy β o (o.max t) = keepsBy β o t := by
  simp only [keepsBy, lt_max_right]

/-- Keeping toward `s` and then toward `t` keeps toward `t`, for `o ≤ s ≤ t`. -/
theorem keepsBy_trans {β : ChainRank → Bool} (hβ : BoundsMonotone β) {o s t : ChainRank}
    (hos : s.lt o = false) (hst : t.lt s = false) :
    (keepsBy β o s && keepsBy β s t) = keepsBy β o t := by
  unfold keepsBy
  cases h1 : o.lt s <;> cases h2 : s.lt t
  · obtain rfl := eq_of_not_lt h1 hos
    obtain rfl := eq_of_not_lt h2 hst
    simp [lt_self]
  · obtain rfl := eq_of_not_lt h1 hos
    simp [h2]
  · simp [lt_of_lt_of_not_lt h1 hst]
  · cases hb : β o
    · simp [lt_trans h1 h2]
    · simp [lt_trans h1 h2, hβ o s h1 hb]

/-- Keeping a side toward the other and then the pair's rank toward a third keeps it toward the
widest of the three. -/
theorem keepsBy_widen {β : ChainRank → Bool} (hβ : BoundsMonotone β) (o s t : ChainRank) :
    (keepsBy β o s && keepsBy β (o.max s) t) = keepsBy β o ((o.max s).max t) := by
  rw [← keepsBy_max β o s, ← keepsBy_max β (o.max s) t]
  exact keepsBy_trans hβ (max_lt_left o s) (max_lt_left (o.max s) t)

/-- The wider of two optional ranks, `none` being no rank at all. -/
def omax : Option ChainRank → Option ChainRank → Option ChainRank
  | none, w => w
  | w, none => w
  | some a, some b => some (a.max b)

theorem omax_none_left (w : Option ChainRank) : omax none w = w := rfl

theorem omax_none_right (w : Option ChainRank) : omax w none = w := by
  cases w <;> rfl

theorem omax_comm (a b : Option ChainRank) : omax a b = omax b a := by
  cases a <;> cases b <;> simp [omax, max_comm]

theorem omax_assoc (a b c : Option ChainRank) : omax (omax a b) c = omax a (omax b c) := by
  cases a <;> cases b <;> cases c <;> simp [omax, max_assoc]

theorem omax_self (a : Option ChainRank) : omax a a = a := by
  cases a <;> simp [omax, max_self]

theorem omax_isSome (a b : Option ChainRank) :
    (omax a b).isSome = (a.isSome || b.isSome) := by
  cases a <;> cases b <;> rfl

end ChainRank

/-- An atom's rank in the `Int` chain, `none` for an atom off it. -/
def Atom.chainRank : Atom → Option ChainRank
  | .prim .int => some .int
  | .uintRange n => some (.range n)
  | _ => none

/-- The rank of the widest atom of the `Int` chain in a list, `none` where the list holds none. -/
def widestRank : List Atom → Option ChainRank
  | [] => none
  | a :: as => ChainRank.omax a.chainRank (widestRank as)

theorem widestRank_append (a b : List Atom) :
    widestRank (a ++ b) = ChainRank.omax (widestRank a) (widestRank b) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [widestRank, ih, ChainRank.omax_assoc]

theorem widestRank_isSome (a : List Atom) :
    (widestRank a).isSome = a.any (·.chainRank.isSome) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [widestRank, ChainRank.omax_isSome, ih]

/-- A member's rank is absorbed into the list's widest. -/
theorem omax_widestRank_of_mem {x : Atom} {l : List Atom} (h : x ∈ l) :
    ChainRank.omax x.chainRank (widestRank l) = widestRank l := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rw [widestRank]
    rcases List.mem_cons.mp h with rfl | hy
    · rw [← ChainRank.omax_assoc, ChainRank.omax_self]
    · rw [← ChainRank.omax_assoc, ChainRank.omax_comm x.chainRank, ChainRank.omax_assoc, ih hy]

theorem omax_widestRank_of_subset {l1 l2 : List Atom} (h : ∀ x ∈ l1, x ∈ l2) :
    ChainRank.omax (widestRank l1) (widestRank l2) = widestRank l2 := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    rw [widestRank, ChainRank.omax_assoc,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), omax_widestRank_of_mem (h x (by simp))]

/-- A rank absorbing every atom's rank absorbs the list's widest. -/
theorem omax_widestRank_le {l : List Atom} {r : Option ChainRank}
    (h : ∀ x ∈ l, ChainRank.omax x.chainRank r = r) : ChainRank.omax (widestRank l) r = r := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [widestRank]
      rw [ChainRank.omax_assoc, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
        h x (List.mem_cons_self ..)]

/-- Lists with the same members have the same widest rank. -/
theorem widestRank_congr {l1 l2 : List Atom} (h12 : ∀ x ∈ l1, x ∈ l2) (h21 : ∀ x ∈ l2, x ∈ l1) :
    widestRank l1 = widestRank l2 := by
  rw [← omax_widestRank_of_subset h21, ChainRank.omax_comm, omax_widestRank_of_subset h12]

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
is "no refinement contribution here" and merges as the identity: a hole, or a bare variable whose
content is its identity alone. `some []` is a value that guarantees nothing, which is absorbing
under the positive join. Collapsing them makes a bare variable erase the refinements a sibling
bound established, which is why the slot carries the same sentinel the shape slots do.

The slot is compared by what its sets mean (`refinementsEquiv`): two present sets are equivalent
when they hold alike under every coherent assignment (`Coherent`), with the comparison atoms read at
every integer at a position of integers (`boundEquiv`). `merge_refinements` spells a positive merge
from the sets' disjunctive normal forms: it leaves out a disjunct that requires `__elem` to equal
two different literals, and a bound `__elem < 𝑛` another bound of its disjunct implies. Every such
spelling is equivalent to `joinSets` in every theory.
-/

/-- The present-set case of the slot's merge: at a positive position the two sets join
(`joinSets`), and at a negative one they unite. -/
def mergeSets (pol : Bool) (p q : List Predicate) : List Predicate :=
  if pol then joinSets p q else p ++ q

/-- A merged set holds where either set does at a positive position, and where both do at a
negative one. -/
theorem allHold_mergeSets (pol : Bool) (p q : List Predicate) (v : Predicate → Bool) :
    Predicate.allHold v (mergeSets pol p q) =
      if pol then Predicate.allHold v p || Predicate.allHold v q
      else Predicate.allHold v p && Predicate.allHold v q := by
  cases pol <;> simp [mergeSets, allHold_joinSets, Predicate.allHold_append]

/-- The refinement slot's merge (`merge_refinements`): `none` is the identity, and two present sets
merge by `mergeSets`. -/
def mergeRefinements (pol : Bool) : Option (List Predicate) → Option (List Predicate) → Option
    (List Predicate)
  | none, c => c
  | c, none => c
  | some p1, some p2 => some (mergeSets pol p1 p2)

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

/-- A side's refinements as a positive merge widens them (`PendingJoin::mint`). Where the side's
widest atom of the `Int` chain is a range `0..𝑛` below the other side's widest, the set gains the
range's bound, `__elem >= 0` and `__elem < 𝑛` (`range_bound`). The merged atoms settle to the widest
of the chain, and a side's refinements hold of its own values only, so the bound keeps them to
those values.

Rust widens a side only where both slots are present and one of them holds a predicate to name the
bound after. The model widens a side whenever its own slot is present. Where neither present set
holds a predicate, the join holds nothing either way. Rust builds no position that names a shape
without a slot (`CompactType::value`), so the remaining difference never arises. -/
def widenSlot (pol : Bool) (own other : Option ChainRank) :
    Option (List Predicate) → Option (List Predicate)
  | none => none
  | some p =>
    match pol, own, other with
    | true, some (.range n), some t =>
      if (ChainRank.range n).lt t then some (p ++ rangeBound n) else some p
    | _, _, _ => some p

/-- The refinement slot's merge between two positions: `s1` and `s2` say whether each names a
shape, and `w1` and `w2` are their widest ranks in the `Int` chain. -/
def mergeSlot (pol s1 : Bool) (w1 : Option ChainRank) (c1 : Option (List Predicate)) (s2 : Bool)
    (w2 : Option ChainRank) (c2 : Option (List Predicate)) : Option (List Predicate) :=
  mergeRefinements pol (widenSlot pol w1 w2 (contributed pol s1 s2 c1))
    (widenSlot pol w2 w1 (contributed pol s2 s1 c2))

/-- Equivalence on the refinement slot of a position: both absent, or two present sets that hold
alike under every assignment `refinementsEquiv` compares them by (`Compared`). `ints` says whether
the position's values are integers: whether it holds an atom of the `Int` chain and nothing else.
Off the chain, two sets are equivalent when they hold alike under every coherent assignment
(`coherentEquiv`). At a position of integers, the comparison atoms are read at every integer
(`boundEquiv`), as
`Theory.atom_boundAt` reads them at a point holding an `Int`. That reading satisfies some non-empty
sets everywhere, such as `__elem < 5 or __elem >= 5`, while coalesce and the kind merge read a
non-empty set as a refinement (`attachRefinements`, `refinementSlotEmpty`), so emptiness is compared
beside it. -/
def refinementsEquiv (ints : Bool) : Option (List Predicate) → Option (List Predicate) → Bool
  | none, none => true
  | some p1, some p2 =>
    if ints then boundEquiv p1 p2 && (p1.isEmpty == p2.isEmpty) else coherentEquiv p1 p2
  | _, _ => false

/-! ### Reading the slot -/

/-- The assignments `refinementsEquiv ints` compares slots under, each coherent: every assignment
off the `Int` chain; at a position of integers, each reading of the comparison atoms at an integer
(`Predicate.readAt`), and the assignment with every atom false, which a set satisfies exactly when
it is empty. -/
def Compared (ints : Bool) (a : Predicate → Bool) : Prop :=
  Coherent a ∧ (ints = false ∨ (∃ v m, a = Predicate.readAt v m) ∨ a = fun _ => false)

/-- A slot's truth under an assignment: `none` for an absent slot. -/
def slotRead (a : Predicate → Bool) (c : Option (List Predicate)) : Option Bool :=
  c.map (Predicate.allHold a)

theorem allHold_allFalse (ps : List Predicate) :
    Predicate.allHold (fun _ => false) ps = ps.isEmpty := by
  apply Bool.eq_iff_iff.mpr
  rw [Predicate.allHold_false, List.isEmpty_iff]

/-- `refinementsEquiv` is agreement of the slots under every assignment it compares them by. -/
theorem refinementsEquiv_iff {ints : Bool} {c d : Option (List Predicate)} :
    refinementsEquiv ints c d = true ↔ ∀ a, Compared ints a → slotRead a c = slotRead a d := by
  have hobs : Compared ints (fun _ => false) := ⟨Coherent.allFalse, .inr (.inr rfl)⟩
  rcases c with _ | p <;> rcases d with _ | q
  · simp [refinementsEquiv, slotRead]
  · simp only [refinementsEquiv, slotRead, Option.map_none, Option.map_some, reduceCtorEq,
      Bool.false_eq_true, false_iff]
    exact fun h => absurd (h _ hobs) (by simp)
  · simp only [refinementsEquiv, slotRead, Option.map_none, Option.map_some, reduceCtorEq,
      Bool.false_eq_true, false_iff]
    exact fun h => absurd (h _ hobs) (by simp)
  · simp only [refinementsEquiv, slotRead, Option.map_some, Option.some.injEq]
    cases ints
    · simp only [Bool.false_eq_true, reduceIte, coherentEquiv_iff]
      exact ⟨fun h a ha => h a ha.1, fun h a hc => h a ⟨hc, .inl rfl⟩⟩
    · simp only [reduceIte, Bool.and_eq_true, beq_iff_eq, boundEquiv_iff]
      constructor
      · rintro ⟨hb, he⟩ a ⟨hc, h | ⟨v, m, rfl⟩ | rfl⟩
        · cases h
        · exact hb v m hc
        · rw [allHold_allFalse, allHold_allFalse, he]
      · intro h
        refine ⟨fun v m hc => h _ ⟨hc, .inr (.inl ⟨v, m, rfl⟩)⟩, ?_⟩
        have := h _ hobs
        simpa [allHold_allFalse] using this

/-- Slots agreeing under every assignment are equivalent. -/
theorem refinementsEquiv_of_read {ints : Bool} {c d : Option (List Predicate)}
    (h : ∀ a, slotRead a c = slotRead a d) : refinementsEquiv ints c d = true :=
  refinementsEquiv_iff.mpr fun a _ => h a

/-- Equivalence off the `Int` chain is equivalence at a position of integers too. -/
theorem refinementsEquiv_of_le {i j : Bool} {c d : Option (List Predicate)}
    (h : refinementsEquiv i c d = true) (hij : i = true → j = true) :
    refinementsEquiv j c d = true :=
  refinementsEquiv_iff.mpr fun a ha => refinementsEquiv_iff.mp h a (by
    cases i
    · exact ⟨ha.1, .inl rfl⟩
    · obtain rfl := hij rfl
      exact ha)

theorem refinementsEquiv_some_iff {p q : List Predicate} :
    refinementsEquiv true (some p) (some q) = true ↔
      (∀ v m, Coherent (Predicate.readAt v m) → Predicate.allHold (Predicate.readAt v m) p =
        Predicate.allHold (Predicate.readAt v m) q) ∧ p.isEmpty = q.isEmpty := by
  simp only [refinementsEquiv, reduceIte, Bool.and_eq_true, beq_iff_eq, boundEquiv_iff]

theorem refinementsEquiv_refl (ints : Bool) (c : Option (List Predicate)) :
    refinementsEquiv ints c c = true :=
  refinementsEquiv_of_read fun _ => rfl

theorem refinementsEquiv_symm {ints : Bool} {a b : Option (List Predicate)}
    (h : refinementsEquiv ints a b = true) : refinementsEquiv ints b a = true :=
  refinementsEquiv_iff.mpr fun r hr => (refinementsEquiv_iff.mp h r hr).symm

theorem refinementsEquiv_trans {ints : Bool} {a b c : Option (List Predicate)}
    (hab : refinementsEquiv ints a b = true) (hbc : refinementsEquiv ints b c = true) :
    refinementsEquiv ints a c = true :=
  refinementsEquiv_iff.mpr fun r hr =>
    (refinementsEquiv_iff.mp hab r hr).trans (refinementsEquiv_iff.mp hbc r hr)

/-- The truth of each rank's range bound under an assignment: `rangeBound 𝑛` for `0..𝑛`, and
nothing for `Int`. -/
def rankBound (a : Predicate → Bool) : ChainRank → Bool
  | .range n => Predicate.allHold a (rangeBound n)
  | .int => true

/-- Under an assignment compared at a position of integers, a narrower range's bound implies a wider
one's. -/
theorem Compared.boundsMonotone {a : Predicate → Bool} (ha : Compared true a) :
    ChainRank.BoundsMonotone (rankBound a) := by
  rcases ha with ⟨_, h | ⟨v, m, rfl⟩ | rfl⟩
  · cases h
  · intro o t hot hb
    cases o <;> cases t <;>
      simp_all [rankBound, allHold_rangeBound, ChainRank.lt] <;> omega
  · intro o t hot hb
    cases o
    · simp [rankBound, allHold_allFalse, rangeBound] at hb
    · simp [ChainRank.lt] at hot

/-- `mergeRefinements` under one assignment: absent is the identity, and two present truths combine
by `or` at a positive position and by `and` at a negative one. -/
def mergeTruth (pol : Bool) : Option Bool → Option Bool → Option Bool
  | none, y => y
  | x, none => x
  | some x, some y => some (if pol then x || y else x && y)

@[simp] theorem mergeTruth_none_left (pol : Bool) (x : Option Bool) : mergeTruth pol none x = x :=
  rfl

@[simp] theorem mergeTruth_none_right (pol : Bool) (x : Option Bool) :
    mergeTruth pol x none = x := by
  cases x <;> rfl

theorem mergeTruth_comm (pol : Bool) (x y : Option Bool) :
    mergeTruth pol x y = mergeTruth pol y x := by
  rcases x with _ | a <;> rcases y with _ | b <;> cases pol <;>
    simp [mergeTruth, Bool.or_comm, Bool.and_comm]

theorem mergeTruth_assoc (pol : Bool) (x y z : Option Bool) :
    mergeTruth pol (mergeTruth pol x y) z = mergeTruth pol x (mergeTruth pol y z) := by
  rcases x with _ | a <;> rcases y with _ | b <;> rcases z with _ | c <;> cases pol <;>
    simp [mergeTruth, Bool.or_assoc, Bool.and_assoc]

theorem mergeTruth_self (pol : Bool) (x : Option Bool) : mergeTruth pol x x = x := by
  rcases x with _ | a <;> cases pol <;> simp [mergeTruth]

/-- Bounding both truths bounds their positive merge. -/
theorem mergeTruth_map_and (k : Bool) (x y : Option Bool) :
    mergeTruth true (x.map (· && k)) (y.map (· && k)) = (mergeTruth true x y).map (· && k) := by
  rcases x with _ | a <;> rcases y with _ | b
  · rfl
  · rfl
  · rfl
  · cases a <;> cases b <;> cases k <;> rfl

theorem map_and_map_and (x : Option Bool) (k K : Bool) :
    (x.map (· && k)).map (· && K) = x.map (· && (k && K)) := by
  rcases x with _ | a <;> simp [Bool.and_assoc]

theorem map_and_true (x : Option Bool) : x.map (· && true) = x := by
  rcases x with _ | a <;> simp

theorem map_id_bool (x : Option Bool) : x.map (fun b => b) = x := by
  rcases x with _ | a <;> rfl

theorem slotRead_mergeRefinements (a : Predicate → Bool) (pol : Bool)
    (c d : Option (List Predicate)) :
    slotRead a (mergeRefinements pol c d) = mergeTruth pol (slotRead a c) (slotRead a d) := by
  rcases c with _ | p <;> rcases d with _ | q <;>
    simp [mergeRefinements, mergeTruth, slotRead, allHold_mergeSets]

theorem slotRead_contributed (a : Predicate → Bool) (pol own other : Bool)
    (c : Option (List Predicate)) :
    slotRead a (contributed pol own other c) =
      if (!own && pol && other) = true then none else slotRead a c := by
  unfold contributed
  split <;> rfl

/-- What `widenSlot` keeps of a side under an assignment. -/
def keptBy (a : Predicate → Bool) (pol : Bool) (own other : Option ChainRank) : Bool :=
  match pol, own, other with
  | true, some o, some t => o.keepsBy (rankBound a) t
  | _, _, _ => true

theorem keptBy_self (a : Predicate → Bool) (pol : Bool) (w : Option ChainRank) :
    keptBy a pol w w = true := by
  cases pol <;> rcases w with _ | o <;> simp [keptBy, ChainRank.keepsBy_self]

/-- A negative merge keeps every side's refinements. -/
theorem keptBy_false (a : Predicate → Bool) (w1 w2 : Option ChainRank) :
    keptBy a false w1 w2 = true := by
  cases w1 <;> cases w2 <;> rfl

/-- A merge keeps at least one side's refinements whole: at most one side's rank is below the
other's. -/
theorem keptBy_or (a : Predicate → Bool) (pol : Bool) (w1 w2 : Option ChainRank) :
    (keptBy a pol w1 w2 || keptBy a pol w2 w1) = true := by
  cases pol
  · simp [keptBy_false]
  rcases w1 with _ | r1 <;> rcases w2 with _ | r2
  · rfl
  · rfl
  · rfl
  cases h : r1.lt r2
  · simp [keptBy, ChainRank.keepsBy, h]
  · simp [keptBy, ChainRank.keepsBy, ChainRank.lt_asymm h]

theorem slotRead_widenSlot (a : Predicate → Bool) (pol : Bool) (own other : Option ChainRank)
    (c : Option (List Predicate)) :
    slotRead a (widenSlot pol own other c) = (slotRead a c).map (· && keptBy a pol own other) := by
  rcases c with _ | p
  · rfl
  cases pol <;> rcases own with _ | (_ | n) <;> rcases other with _ | t <;>
    simp [widenSlot, keptBy, slotRead, ChainRank.keepsBy, ChainRank.lt]
  split <;> simp_all [Predicate.allHold_append, rankBound]

theorem slotRead_mergeSlot (a : Predicate → Bool) (pol s1 : Bool) (w1 : Option ChainRank)
    (c1 : Option (List Predicate)) (s2 : Bool) (w2 : Option ChainRank)
    (c2 : Option (List Predicate)) :
    slotRead a (mergeSlot pol s1 w1 c1 s2 w2 c2) =
      mergeTruth pol ((slotRead a (contributed pol s1 s2 c1)).map (· && keptBy a pol w1 w2))
        ((slotRead a (contributed pol s2 s1 c2)).map (· && keptBy a pol w2 w1)) := by
  simp only [mergeSlot, slotRead_mergeRefinements, slotRead_widenSlot]

/-! ### The slot merge's laws -/

theorem mergeRefinements_none_left (pol : Bool) (c : Option (List Predicate)) :
    mergeRefinements pol none c = c := rfl

theorem mergeRefinements_none_right (pol : Bool) (c : Option (List Predicate)) :
    mergeRefinements pol c none = c := by
  cases c <;> rfl

theorem widenSlot_none_own (pol : Bool) (other : Option ChainRank) (c : Option (List Predicate)) :
    widenSlot pol none other c = c := by
  rcases c with _ | p <;> cases pol <;> rfl

/-- Between two sides holding no atom of the `Int` chain, the slot merge is `mergeRefinements` of
what each side contributes. -/
theorem mergeSlot_unranked (pol s1 : Bool) (c1 : Option (List Predicate)) (s2 : Bool)
    (c2 : Option (List Predicate)) :
    mergeSlot pol s1 none c1 s2 none c2 =
      mergeRefinements pol (contributed pol s1 s2 c1) (contributed pol s2 s1 c2) := by
  simp only [mergeSlot, widenSlot_none_own]

/-- A side naming no shape, with no slot, leaves the other side's slot as it is. -/
theorem mergeSlot_empty_left (pol s : Bool) (w : Option ChainRank) (c : Option (List Predicate)) :
    mergeSlot pol false none none s w c = c := by
  rcases c with _ | p <;> cases pol <;> cases s <;> rcases w with _ | (_ | _) <;> rfl

theorem mergeSlot_comm (ints pol s1 : Bool) (w1 : Option ChainRank)
    (c1 : Option (List Predicate)) (s2 : Bool) (w2 : Option ChainRank)
    (c2 : Option (List Predicate)) :
    refinementsEquiv ints (mergeSlot pol s1 w1 c1 s2 w2 c2) (mergeSlot pol s2 w2 c2 s1 w1 c1)
      = true :=
  refinementsEquiv_of_read fun a => by
    rw [slotRead_mergeSlot, slotRead_mergeSlot, mergeTruth_comm]

theorem mergeSlot_idem (ints pol s : Bool) (w : Option ChainRank) (c : Option (List Predicate)) :
    refinementsEquiv ints (mergeSlot pol s w c s w c) c = true := by
  have h : contributed pol s s c = c := by cases pol <;> cases s <;> rfl
  refine refinementsEquiv_of_read fun a => ?_
  rw [slotRead_mergeSlot, h, keptBy_self, map_and_true, mergeTruth_self]

theorem mergeSlot_congr_left {ints : Bool} (pol s1 : Bool) (w1 : Option ChainRank)
    {c1 c1' : Option (List Predicate)} (s2 : Bool) (w2 : Option ChainRank)
    (c2 : Option (List Predicate)) (h : refinementsEquiv ints c1 c1' = true) :
    refinementsEquiv ints (mergeSlot pol s1 w1 c1 s2 w2 c2) (mergeSlot pol s1 w1 c1' s2 w2 c2)
      = true :=
  refinementsEquiv_iff.mpr fun a ha => by
    simp only [slotRead_mergeSlot, slotRead_contributed, refinementsEquiv_iff.mp h a ha]

/-- Three ranked sides merged in either order keep each side toward the widest of the three. -/
theorem mergeTruth_ranked_assoc {β : ChainRank → Bool} (hβ : ChainRank.BoundsMonotone β)
    (r1 r2 r3 : ChainRank) (x1 x2 x3 : Option Bool) :
    mergeTruth true
        ((mergeTruth true (x1.map (· && r1.keepsBy β r2)) (x2.map (· && r2.keepsBy β r1))).map
          (· && (r1.max r2).keepsBy β r3))
        (x3.map (· && r3.keepsBy β (r1.max r2))) =
      mergeTruth true (x1.map (· && r1.keepsBy β (r2.max r3)))
        ((mergeTruth true (x2.map (· && r2.keepsBy β r3)) (x3.map (· && r3.keepsBy β r2))).map
          (· && (r2.max r3).keepsBy β r1)) := by
  -- Every side's bound reads as its keep toward the widest of the three.
  have top : ∀ (o t t' : ChainRank), t = t' → o.keepsBy β t = o.keepsBy β t' :=
    fun _ _ _ h => h ▸ rfl
  have l1 : (r1.keepsBy β r2 && (r1.max r2).keepsBy β r3) =
      r1.keepsBy β ((r1.max r2).max r3) :=
    ChainRank.keepsBy_widen hβ r1 r2 r3
  have l2 : (r2.keepsBy β r1 && (r1.max r2).keepsBy β r3) =
      r2.keepsBy β ((r1.max r2).max r3) := by
    rw [ChainRank.max_comm r1 r2, ChainRank.keepsBy_widen hβ]
  have l3 : r3.keepsBy β (r1.max r2) = r3.keepsBy β ((r1.max r2).max r3) := by
    rw [← ChainRank.keepsBy_max β r3 (r1.max r2), ChainRank.max_comm r3]
  have q1 : r1.keepsBy β (r2.max r3) = r1.keepsBy β ((r1.max r2).max r3) := by
    rw [← ChainRank.keepsBy_max β r1 (r2.max r3), ChainRank.max_assoc]
  have q2 : (r2.keepsBy β r3 && (r2.max r3).keepsBy β r1) =
      r2.keepsBy β ((r1.max r2).max r3) := by
    rw [ChainRank.keepsBy_widen hβ]
    refine top _ _ _ ?_
    rw [ChainRank.max_comm _ r1, ChainRank.max_assoc]
  have q3 : (r3.keepsBy β r2 && (r2.max r3).keepsBy β r1) =
      r3.keepsBy β ((r1.max r2).max r3) := by
    rw [ChainRank.max_comm r2 r3, ChainRank.keepsBy_widen hβ]
    refine top _ _ _ ?_
    rw [ChainRank.max_comm _ r1, ChainRank.max_assoc, ChainRank.max_comm r3 r2]
  rw [← mergeTruth_map_and, map_and_map_and, map_and_map_and, l1, l2, l3,
    ← mergeTruth_map_and, map_and_map_and, map_and_map_and, q1, q2, q3, mergeTruth_assoc]

/-- At a position where no atom of the `Int` chain meets other content, the order of merges does
not change the slot. `o1`, `o2` and `o3` say whether each operand holds content off the chain, so
an operand names a shape exactly when it holds a chain atom or such content. A position where a
chain atom meets other content materializes as `IncompatibleBounds` whatever its refinements hold,
and `equiv` does not compare its slot (`CompactTy.chainBesideOther`). -/
theorem mergeSlot_assoc (pol : Bool) (w1 w2 w3 : Option ChainRank) (o1 o2 o3 : Bool)
    (c1 c2 c3 : Option (List Predicate))
    (hco : ((w1.isSome || w2.isSome || w3.isSome) && (o1 || o2 || o3)) = false) :
    refinementsEquiv (w1.isSome || w2.isSome || w3.isSome)
      (mergeSlot pol (w1.isSome || o1 || (w2.isSome || o2)) (ChainRank.omax w1 w2)
        (mergeSlot pol (w1.isSome || o1) w1 c1 (w2.isSome || o2) w2 c2) (w3.isSome || o3) w3 c3)
      (mergeSlot pol (w1.isSome || o1) w1 c1 (w2.isSome || o2 || (w3.isSome || o3))
        (ChainRank.omax w2 w3) (mergeSlot pol (w2.isSome || o2) w2 c2 (w3.isSome || o3) w3 c3))
      = true := by
  refine refinementsEquiv_iff.mpr fun a ha => ?_
  simp only [slotRead_mergeSlot, slotRead_contributed]
  rcases w1 with _ | r1 <;> rcases w2 with _ | r2 <;> rcases w3 with _ | r3 <;>
    cases o1 <;> cases o2 <;> cases o3 <;> cases pol <;>
    simp only [Option.isSome_none, Option.isSome_some, Bool.or_false, Bool.or_true,
      Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, reduceIte,
      ChainRank.omax, reduceCtorEq, keptBy, Option.map_none, mergeTruth_none_left,
      mergeTruth_none_right, map_id_bool] at hco ha ⊢
  -- Every operand holds an atom of the chain and nothing else, so each is ranked.
  case some.some.some.false.false.false.true =>
    exact mergeTruth_ranked_assoc (Compared.boundsMonotone ha) r1 r2 r3 _ _ _
  all_goals first
    | rfl
    | exact mergeTruth_assoc _ _ _ _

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

/-! ## The rows of a product

A merge of two products restricts each side's rows to the paths both that side's tree and the
merged product's tree hold. A positive merge appends the restricted rows: a value of the join is a
value of one side, read at the paths the join keeps. A negative merge pairs them: a value of the
meet is a value of both.

A product's rows read only paths of its own tree (`CompactTy.wellFormed`), so the restriction to the
side's own tree removes nothing from a well-formed side: a positive merge restricts the rows to the
merged tree, and a negative merge, whose tree holds both sides' trees, restricts nothing. Rust
restricts a positive merge's rows to the merged tree alone. The model also reads each side's own
tree so that the merge laws hold of every position, well-formed or not.
-/

/-- The rows of a merge of two products, each side's rows restricted to `keep1` and `keep2`. -/
def mergeRows (pol : Bool) (keep1 keep2 : Path → Bool) (L1 L2 : List (List Predicate)) :
    List (List Predicate) :=
  if pol then restrictRows keep1 [] L1 ++ restrictRows keep2 [] L2
  else conjProd (restrictRows keep1 [] L1) (restrictRows keep2 [] L2)

theorem rowsHold_mergeRows (v : Predicate → Bool) (pol : Bool) (keep1 keep2 : Path → Bool)
    (L1 L2 : List (List Predicate)) :
    rowsHold v (mergeRows pol keep1 keep2 L1 L2) =
      if pol then rowsHold (keepingAt keep1 v) L1 || rowsHold (keepingAt keep2 v) L2
      else rowsHold (keepingAt keep1 v) L1 && rowsHold (keepingAt keep2 v) L2 := by
  cases pol <;>
    simp [mergeRows, rowsHold_append, rowsHold_conjProd, rowsHold_restrictRows_iff]

theorem mergeRows_comm (pol : Bool) (keep1 keep2 : Path → Bool) (L1 L2 : List (List Predicate)) :
    rowsEquiv (mergeRows pol keep1 keep2 L1 L2) (mergeRows pol keep2 keep1 L2 L1) = true := by
  cases pol
  · exact rowsEquiv_conjProd_comm _ _
  · exact rowsEquiv_append_comm _ _

/-- The rows of a merge whose sides' rows are restricted once more, to `keep`. -/
theorem mergeRows_restrictRows (pol : Bool) (keep keep1 keep2 : Path → Bool)
    (L1 L2 : List (List Predicate)) :
    rowsEquiv (restrictRows keep [] (mergeRows pol keep1 keep2 L1 L2))
      (if pol then restrictRows keep [] (restrictRows keep1 [] L1) ++
          restrictRows keep [] (restrictRows keep2 [] L2)
        else conjProd (restrictRows keep [] (restrictRows keep1 [] L1))
          (restrictRows keep [] (restrictRows keep2 [] L2))) = true := by
  cases pol
  · exact rowsEquiv_restrictRows_conjProd _ _ _
  · simp only [mergeRows, if_true, restrictRows_append]
    exact rowsEquiv_refl _

/-- Associativity: both triple merges restrict each operand's rows to the same paths at every path
those rows read. -/
theorem mergeRows_assoc (pol : Bool) {k1 k2 k12 k3 j1 j2 j3 j23 : Path → Bool}
    {L1 L2 L3 : List (List Predicate)}
    (h1 : ∀ r ∈ L1, ∀ c ∈ r, ∀ π ∈ c.readPaths, (k12 π && k1 π) = j1 π)
    (h2 : ∀ r ∈ L2, ∀ c ∈ r, ∀ π ∈ c.readPaths, (k12 π && k2 π) = (j23 π && j2 π))
    (h3 : ∀ r ∈ L3, ∀ c ∈ r, ∀ π ∈ c.readPaths, k3 π = (j23 π && j3 π)) :
    rowsEquiv (mergeRows pol k12 k3 (mergeRows pol k1 k2 L1 L2) L3)
      (mergeRows pol j1 j23 L1 (mergeRows pol j2 j3 L2 L3)) = true := by
  -- Both sides restrict each operand's rows once, to the same paths.
  have e1 := rowsEquiv_restrictRows_restrictRows h1
  have e2 := rowsEquiv_restrictRows_restrictRows h2
  have e2' := rowsEquiv_restrictRows_restrictRows (L := L2)
    (keep := j23) (keep' := j2) (keep'' := fun π => j23 π && j2 π) fun _ _ _ _ _ _ => rfl
  have e3' := rowsEquiv_restrictRows_restrictRows (L := L3)
    (keep := j23) (keep' := j3) (keep'' := fun π => j23 π && j3 π) fun _ _ _ _ _ _ => rfl
  have e3 : rowsEquiv (restrictRows k3 [] L3) (restrictRows (fun π => j23 π && j3 π) [] L3)
      = true := by
    rw [restrictRows_congr h3]
    exact rowsEquiv_refl _
  have l := mergeRows_restrictRows pol k12 k1 k2 L1 L2
  have r := mergeRows_restrictRows pol j23 j2 j3 L2 L3
  cases pol
  · simp only [mergeRows, Bool.false_eq_true, if_false] at l r ⊢
    refine rowsEquiv_trans (rowsEquiv_conjProd_congr l (rowsEquiv_refl _)) ?_
    refine rowsEquiv_trans ?_ (rowsEquiv_conjProd_congr (rowsEquiv_refl _) (rowsEquiv_symm r))
    refine rowsEquiv_trans (rowsEquiv_conjProd_congr
      (rowsEquiv_conjProd_congr e1 e2) e3) ?_
    refine rowsEquiv_trans (rowsEquiv_conjProd_assoc _ _ _) ?_
    exact rowsEquiv_conjProd_congr (rowsEquiv_refl _)
      (rowsEquiv_conjProd_congr (rowsEquiv_symm e2') (rowsEquiv_symm e3'))
  · simp only [mergeRows, if_true] at l r ⊢
    rw [restrictRows_append, restrictRows_append]
    refine rowsEquiv_trans (rowsEquiv_append_congr
      (rowsEquiv_append_congr e1 e2) e3) ?_
    refine rowsEquiv_trans (rowsEquiv_append_assoc _ _ _) ?_
    exact rowsEquiv_append_congr (rowsEquiv_refl _)
      (rowsEquiv_append_congr (rowsEquiv_symm e2') (rowsEquiv_symm e3'))

/-- Idempotence, for rows reading only paths `keep` holds. -/
theorem mergeRows_idem (pol : Bool) {keep : Path → Bool} {L : List (List Predicate)}
    (h : ∀ r ∈ L, ∀ q ∈ r, q.readsOnly keep = true) :
    rowsEquiv (mergeRows pol keep keep L L) L = true := by
  have hself := rowsEquiv_restrictRows_self h
  cases pol
  · exact rowsEquiv_trans (rowsEquiv_conjProd_self _) hself
  · exact rowsEquiv_trans (rowsEquiv_append_self _) hself

theorem mergeRows_congr (pol : Bool) (keep1 keep2 : Path → Bool)
    {L1 L1' L2 L2' : List (List Predicate)}
    (h1 : rowsEquiv L1 L1' = true) (h2 : rowsEquiv L2 L2' = true) :
    rowsEquiv (mergeRows pol keep1 keep2 L1 L2) (mergeRows pol keep1 keep2 L1' L2') = true := by
  cases pol
  · exact rowsEquiv_conjProd_congr (rowsEquiv_restrictRows h1) (rowsEquiv_restrictRows h2)
  · exact rowsEquiv_append_congr (rowsEquiv_restrictRows h1) (rowsEquiv_restrictRows h2)

/-- A merge's rows read only paths one of the two keeps holds. -/
theorem readsOnly_of_mem_mergeRows (pol : Bool) {keep1 keep2 keep : Path → Bool}
    (h1 : ∀ π, keep1 π = true → keep π = true) (h2 : ∀ π, keep2 π = true → keep π = true)
    {L1 L2 : List (List Predicate)} :
    ∀ r ∈ mergeRows pol keep1 keep2 L1 L2, ∀ q ∈ r, q.readsOnly keep = true := by
  intro r hr q hq
  cases pol
  · simp only [mergeRows, Bool.false_eq_true, if_false] at hr
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_conjProd.mp hr
    rcases List.mem_append.mp hq with hq | hq
    · exact Predicate.readsOnly_mono h1 (readsOnly_of_mem_restrictRows x hx q hq)
    · exact Predicate.readsOnly_mono h2 (readsOnly_of_mem_restrictRows y hy q hq)
  · simp only [mergeRows, if_true] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact Predicate.readsOnly_mono h1 (readsOnly_of_mem_restrictRows r hr q hq)
    · exact Predicate.readsOnly_mono h2 (readsOnly_of_mem_restrictRows r hr q hq)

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

/-! ## The operands of a function slot -/

/-- The operands a merge met, in the shape it met them: a leaf is one operand, and a node is the
merge of its two subtrees. A function slot keeps its operands' domains and codomains rather than
merging them (`formal/design.md`, "The function slot keeps its operands"). -/
inductive MergeTree (α : Type) where
  | leaf (a : α)
  | node (l r : MergeTree α)
deriving Repr

namespace MergeTree

/-- The operands, left to right. -/
def leaves {α : Type} : MergeTree α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

theorem leaves_ne_nil {α : Type} : (t : MergeTree α) → t.leaves ≠ []
  | .leaf _ => by simp [leaves]
  | .node l _ => by simp [leaves, leaves_ne_nil l]

theorem sizeOf_lt_of_mem {α : Type} [SizeOf α] :
    {t : MergeTree α} → {x : α} → x ∈ t.leaves → sizeOf x < sizeOf t
  | .leaf a, x, h => by
    simp only [leaves, List.mem_singleton] at h
    subst h
    simp
  | .node l r, x, h => by
    simp only [leaves, List.mem_append] at h
    rcases h with h | h
    · have := sizeOf_lt_of_mem h
      simp
      omega
    · have := sizeOf_lt_of_mem h
      simp
      omega

end MergeTree

/-- Compact atoms, optional keyed shapes, an optional function, a refinement contribution and a
tuple width.
A function slot holds its kind and the domains and codomains of the operands its merges met
(`MergeTree`). In optional slots, `none` is absence, not a populated slot with empty content. The
record slot carries its fields and its rows: the description of each value the product was joined
from, read at the product's paths (`Formula.lean`, "Rows"). See `formal/design.md`, "The polar
merge". -/
inductive CompactTy where
  | mk (atoms : List Atom)
       (recF : Option (List (FieldKey × CompactTy) × List (List Predicate)))
       (varT : Option (List (FieldKey × CompactTy)))
       (fn : Option (KindMerge × MergeTree (CompactTy × CompactTy)))
       (refinements : Option (List Predicate))
       (width : Option TupleWidth)
deriving Repr

namespace CompactTy

mutual

/-- Structural equality, hand-written for the reason `Ty.beq` is: `CompactTy` is a nested
inductive, and no `DecidableEq` deriving handler applies. `beq_iff` proves it equivalent to
propositional equality. -/
def beq : CompactTy → CompactTy → Bool
  | .mk a1 r1 v1 f1 c1 w1, .mk a2 r2 v2 f2 c2 w2 =>
    a1 == a2 && beqRecord r1 r2 && beqVariant v1 v2 && beqFn f1 f2 && c1 == c2 && w1 == w2
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

def beqRecord : Option (List (FieldKey × CompactTy) × List (List Predicate)) →
    Option (List (FieldKey × CompactTy) × List (List Predicate)) → Bool
  | none, none => true
  | some (m1, L1), some (m2, L2) => beqFields m1 m2 && L1 == L2
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

def beqVariant : Option (List (FieldKey × CompactTy)) → Option (List (FieldKey × CompactTy)) → Bool
  | none, none => true
  | some m1, some m2 => beqFields m1 m2
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

def beqFields : List (FieldKey × CompactTy) → List (FieldKey × CompactTy) → Bool
  | [], [] => true
  | (k1, v1) :: m1, (k2, v2) :: m2 => k1 == k2 && beq v1 v2 && beqFields m1 m2
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

def beqFn : Option (KindMerge × MergeTree (CompactTy × CompactTy)) →
    Option (KindMerge × MergeTree (CompactTy × CompactTy)) → Bool
  | none, none => true
  | some (k1, t1), some (k2, t2) => k1 == k2 && beqOps t1 t2
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

def beqOps : MergeTree (CompactTy × CompactTy) → MergeTree (CompactTy × CompactTy) → Bool
  | .leaf (d1, c1), .leaf (d2, c2) => beq d1 d2 && beq c1 c2
  | .node l1 r1, .node l2 r2 => beqOps l1 l2 && beqOps r1 r2
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

end

mutual

theorem beq_iff : (a b : CompactTy) → (beq a b = true ↔ a = b)
  | .mk a1 r1 v1 f1 c1 w1, .mk a2 r2 v2 f2 c2 w2 => by
    simp only [beq, Bool.and_eq_true, beqRecord_iff r1 r2, beqVariant_iff v1 v2, beqFn_iff f1 f2,
      beq_iff_eq, CompactTy.mk.injEq, and_assoc]
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

theorem beqRecord_iff : (a b : Option (List (FieldKey × CompactTy) × List (List Predicate))) →
    (beqRecord a b = true ↔ a = b)
  | none, none => by simp [beqRecord]
  | none, some _ => by simp [beqRecord]
  | some _, none => by simp [beqRecord]
  | some (m1, L1), some (m2, L2) => by simp [beqRecord, beqFields_iff m1 m2]
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

theorem beqVariant_iff : (a b : Option (List (FieldKey × CompactTy))) →
    (beqVariant a b = true ↔ a = b)
  | none, none => by simp [beqVariant]
  | none, some _ => by simp [beqVariant]
  | some _, none => by simp [beqVariant]
  | some m1, some m2 => by simp [beqVariant, beqFields_iff m1 m2]
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

theorem beqFields_iff : (a b : List (FieldKey × CompactTy)) → (beqFields a b = true ↔ a = b)
  | [], [] => by simp [beqFields]
  | [], _ :: _ => by simp [beqFields]
  | _ :: _, [] => by simp [beqFields]
  | (k1, v1) :: m1, (k2, v2) :: m2 => by
    simp [beqFields, beq_iff v1 v2, beqFields_iff m1 m2, and_assoc]
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

theorem beqFn_iff : (a b : Option (KindMerge × MergeTree (CompactTy × CompactTy))) →
    (beqFn a b = true ↔ a = b)
  | none, none => by simp [beqFn]
  | none, some _ => by simp [beqFn]
  | some _, none => by simp [beqFn]
  | some (k1, t1), some (k2, t2) => by simp [beqFn, beqOps_iff t1 t2]
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

theorem beqOps_iff : (a b : MergeTree (CompactTy × CompactTy)) → (beqOps a b = true ↔ a = b)
  | .leaf (d1, c1), .leaf (d2, c2) => by simp [beqOps, beq_iff d1 d2, beq_iff c1 c2]
  | .leaf _, .node _ _ => by simp [beqOps]
  | .node _ _, .leaf _ => by simp [beqOps]
  | .node l1 r1, .node l2 r2 => by simp [beqOps, beqOps_iff l1 l2, beqOps_iff r1 r2]
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

end

instance : DecidableEq CompactTy := fun a b => decidable_of_iff (beq a b = true) (beq_iff a b)

/-- Whether a position names a shape (`CompactType::shapes` is not zero): an atom, a record, a
variant or a function. A position naming none stands for variables alone. -/
def namesShape : CompactTy → Bool
  | .mk atoms recF varT fn _ _ => !atoms.isEmpty || recF.isSome || varT.isSome || fn.isSome

/-- A position's widest rank in the `Int` chain, `none` where it holds no atom of the chain. -/
def chainRank : CompactTy → Option ChainRank
  | .mk atoms _ _ _ _ _ => widestRank atoms

/-- Whether a position holds content off the `Int` chain: an atom off it, or a record, variant or
function slot. -/
def offChain : CompactTy → Bool
  | .mk atoms recF varT fn _ _ =>
    atoms.any (·.chainRank.isNone) || recF.isSome || varT.isSome || fn.isSome

/-- Whether an atom of the `Int` chain meets content off the chain at a position. Coalesce
materializes such a position as `IncompatibleBounds`, whatever its refinements hold: the chain
leaves one atom shape (`absorbUIntRanges`), the other content adds a second, and `combine` refuses
two. -/
def chainBesideOther (t : CompactTy) : Bool := t.chainRank.isSome && t.offChain

/-- A position names a shape exactly when it holds an atom of the `Int` chain or content off it. -/
theorem namesShape_eq (t : CompactTy) : t.namesShape = (t.chainRank.isSome || t.offChain) := by
  rcases t with ⟨atoms, recF, varT, fn, c, wd⟩
  simp only [namesShape, chainRank, offChain, widestRank_isSome]
  cases atoms with
  | nil => simp
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_or, List.any_cons]
    rcases x.chainRank with _ | _ <;> simp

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

/-! ## A position's product tree -/

mutual

/-- Whether `π` is a path of a position's product tree: the root, or a key of its record slot
followed by a path of that key's payload. Coalesce materializes the record slot's keys as the
product's positions or fields, so this is `Ty.hasPath` on the materialized type. -/
def hasPath : CompactTy → Path → Bool
  | .mk _ (some (m, _)) _ _ _ _, π => mapHasPath m π
  | .mk _ none _ _ _ _, π => π.isEmpty
termination_by t => (sizeOf t, 1)

/-- Whether `π` is a path of the product tree of a product whose record slot is `m`. -/
def mapHasPath (m : List (FieldKey × CompactTy)) : Path → Bool
  | [] => true
  | k :: π =>
    match h : m.lookup k with
    | some v => hasPath v π
    | none => false
termination_by (sizeOf m, 0)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; have := lookup_sizeOf h; omega)
    | (apply Prod.Lex.left; omega)

end

theorem hasPath_record {a : List Atom} {m : List (FieldKey × CompactTy)}
    {L : List (List Predicate)} {v : Option (List (FieldKey × CompactTy))}
    {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))} {c : Option (List Predicate)}
    {wd : Option TupleWidth} : (CompactTy.mk a (some (m, L)) v f c wd).hasPath = mapHasPath m := by
  funext π
  rw [hasPath]

theorem hasPath_nil (t : CompactTy) : t.hasPath [] = true := by
  rcases t with ⟨a, _ | ⟨m, L⟩, v, f, c, wd⟩
  · rw [hasPath]; rfl
  · rw [hasPath, mapHasPath]

theorem hasPath_cons_none {a : List Atom} {v : Option (List (FieldKey × CompactTy))}
    {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))} {c : Option (List Predicate)}
    {wd : Option TupleWidth} (k : FieldKey) (π : Path) :
    (CompactTy.mk a none v f c wd).hasPath (k :: π) = false := by
  rw [hasPath]; rfl

theorem mapHasPath_cons (m : List (FieldKey × CompactTy)) (k : FieldKey) (π : Path) :
    mapHasPath m (k :: π) = match m.lookup k with
      | some v => v.hasPath π
      | none => false := by
  rw [mapHasPath]
  split <;> rename_i h <;> rw [h]

/-- Two record slots whose keys resolve alike, to payloads with the same trees, have the same
tree. -/
theorem mapHasPath_congr {m m' : List (FieldKey × CompactTy)}
    (hkeys : ∀ k, (m.lookup k).isSome ↔ (m'.lookup k).isSome)
    (hpay : ∀ k v v', m.lookup k = some v → m'.lookup k = some v' → v.hasPath = v'.hasPath) :
    mapHasPath m = mapHasPath m' := by
  funext π
  rcases π with _ | ⟨k, π⟩
  · rw [mapHasPath, mapHasPath]
  · rw [mapHasPath_cons, mapHasPath_cons]
    rcases h : m.lookup k with _ | v <;> rcases h' : m'.lookup k with _ | v'
    · rfl
    · have := (hkeys k).mpr (by simp [h']); simp [h] at this
    · have := (hkeys k).mp (by simp [h]); simp [h'] at this
    · dsimp only
      rw [hpay k v v' h h']

/-! ## Representation equivalence

Compare modeled fields only; see `formal/design.md`, "Why the model carries `CompactTy` at all".
-/

/-- Every operand of `t₁` is an operand of `t₂`. Operands compare syntactically, not up to
`equiv`: coalesce conditions each codomain on its own domain's description (`Coalesce.lean`,
`conditionedOperand`), which reads the domain's spelling, and the merge only copies operands, so
no law needs two differently spelled operands to match. -/
def covers (t₁ t₂ : MergeTree (CompactTy × CompactTy)) : Bool :=
  t₁.leaves.all fun x => decide (x ∈ t₂.leaves)

/-- Pointwise reading of `covers`. -/
theorem covers_iff (t₁ t₂ : MergeTree (CompactTy × CompactTy)) :
    covers t₁ t₂ = true ↔ ∀ x ∈ t₁.leaves, x ∈ t₂.leaves := by
  simp [covers, List.all_eq_true]

theorem covers_trans {t₁ t₂ t₃ : MergeTree (CompactTy × CompactTy)} (h12 : covers t₁ t₂ = true)
    (h23 : covers t₂ t₃ = true) : covers t₁ t₃ = true := by
  rw [covers_iff] at h12 h23 ⊢
  exact fun x hx => h23 x (h12 x hx)

mutual

/-- Atoms compare by membership; maps compare by lookup; function slots compare their kinds, and
their operands as sets (`covers`); the tuple width, which belongs to the record slot, compares by
equality alongside it. The refinement slots compare by
`refinementsEquiv`, as integers at a position holding an atom of the `Int` chain. The slot is not
compared where an atom of the chain meets other content (`chainBesideOther`): coalesce refuses that
position whatever its slot holds. This is
representation equivalence, not a subtype test or equality of full Rust solver state. -/
def equiv : CompactTy → CompactTy → Bool
  | .mk a1 r1 v1 f1 c1 wd1, .mk a2 r2 v2 f2 c2 wd2 =>
    a1.all (a2.contains ·) && a2.all (a1.contains ·)
      && ((match r1, r2 with
          | none, none => true
          | some (m1, L1), some (m2, L2) =>
            subtypeKeys m1 m2 (m1.map Prod.fst) && subtypeKeys m2 m1 (m2.map Prod.fst)
              && rowsEquiv L1 L2
          | _, _ => false)
          && wd1 == wd2)
      && (match v1, v2 with
          | none, none => true
          | some m1, some m2 =>
            subtypeKeys m1 m2 (m1.map Prod.fst) && subtypeKeys m2 m1 (m2.map Prod.fst)
          | _, _ => false)
      && (match f1, f2 with
          | none, none => true
          | some (k1, t1), some (k2, t2) => k1 == k2 && covers t1 t2 && covers t2 t1
          | _, _ => false)
      && ((CompactTy.mk a1 r1 v1 f1 c1 wd1).chainBesideOther
        || refinementsEquiv (CompactTy.mk a1 r1 v1 f1 c1 wd1).chainRank.isSome c1 c2)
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

/-! ## The merge -/

/-- The function slot's merge, at either polarity: the kinds join, and the operands are kept as the
two subtrees of one node. Coalesce merges the operands' domains and codomains
(`Coalesce.lean`, `funShapes`). -/
def mergeFun (s1 s2 : KindMerge × MergeTree (CompactTy × CompactTy)) :
    KindMerge × MergeTree (CompactTy × CompactTy) :=
  (joinKind s1.1 s2.1, .node s1.2 s2.2)

mutual

/-- Mirror of `CompactType::merge` (concrete fragment). `pol` is the polarity:
positive merges are joins (types union, refinements join by `or`, record keys intersect, variant
tags union), negative merges are meets (the duals). The refinement slots merge through
`mergeSlot`, so at a positive merge a side naming no shape contributes no refinements beside one
that names a shape. -/
def merge (pol : Bool) : CompactTy → CompactTy → CompactTy
  | .mk a1 r1 v1 f1 c1 wd1, .mk a2 r2 v2 f2 c2 wd2 =>
    .mk (a1 ++ a2)
        (match r1, r2 with
         | none, r | r, none => r
         | some (m1, L1), some (m2, L2) =>
           some
             (if pol then intersectMap pol m1 m2
              else unionMapGo pol m1 m2 ++ m2.filter (fun kw => (m1.lookup kw.1).isNone),
              let m := if pol then intersectMap pol m1 m2
                else unionMapGo pol m1 m2 ++ m2.filter (fun kw => (m1.lookup kw.1).isNone)
              mergeRows pol (fun π => mapHasPath m1 π && mapHasPath m π)
                (fun π => mapHasPath m2 π && mapHasPath m π) L1 L2))
        (match v1, v2 with
         | none, v | v, none => v
         | some m1, some m2 =>
           some
             (if pol then unionMapGo pol m1 m2 ++ m2.filter (fun kw => (m1.lookup kw.1).isNone)
              else intersectMap pol m1 m2))
        (match f1, f2 with
         | none, f | f, none => f
         | some s1, some s2 => some (mergeFun s1 s2))
        (mergeSlot pol (CompactTy.mk a1 r1 v1 f1 c1 wd1).namesShape (widestRank a1) c1
          (CompactTy.mk a2 r2 v2 f2 c2 wd2).namesShape (widestRank a2) c2)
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
      mergeSlot pol a.namesShape a.chainRank a.refinementSlot b.namesShape b.chainRank
        b.refinementSlot := by
  rcases a with ⟨a1, r1, v1, f1, c1, wd1⟩
  rcases b with ⟨a2, r2, v2, f2, c2, wd2⟩
  rw [merge.eq_def]
  rfl

/-- A merge's rank in the `Int` chain is the wider of its operands'. -/
theorem chainRank_merge (pol : Bool) (a b : CompactTy) :
    (merge pol a b).chainRank = ChainRank.omax a.chainRank b.chainRank := by
  rcases a with ⟨a1, r1, v1, f1, c1, wd1⟩
  rcases b with ⟨a2, r2, v2, f2, c2, wd2⟩
  rw [merge.eq_def]
  exact widestRank_append a1 a2

/-- A merge holds content off the `Int` chain where either operand does. -/
theorem offChain_merge (pol : Bool) (a b : CompactTy) :
    (merge pol a b).offChain = (a.offChain || b.offChain) := by
  rcases a with ⟨a1, r1, v1, f1, c1, wd1⟩
  rcases b with ⟨a2, r2, v2, f2, c2, wd2⟩
  rw [merge.eq_def]
  rcases r1 with _ | _ <;> rcases r2 with _ | _ <;> rcases v1 with _ | _ <;>
    rcases v2 with _ | _ <;> rcases f1 with _ | _ <;> rcases f2 with _ | _ <;>
    simp [offChain, List.any_append, Bool.or_comm]

/-- An operand where an atom of the `Int` chain meets other content leaves the merge so too. -/
theorem chainBesideOther_merge_left (pol : Bool) {a : CompactTy} (b : CompactTy)
    (h : a.chainBesideOther = true) : (merge pol a b).chainBesideOther = true := by
  simp only [chainBesideOther, Bool.and_eq_true] at h ⊢
  rw [chainRank_merge, offChain_merge, ChainRank.omax_isSome]
  simp [h.1, h.2]

-- A position naming no shape beside one naming `Int`: a positive merge keeps `Int`'s refinements
-- alone, in either order, and a negative merge keeps both sides'. Two positions naming no shape
-- join their refinement sets.
private def shapeless (c : List Predicate) : CompactTy := .mk [] none none none (some c) none
private def refinedInt (c : List Predicate) : CompactTy :=
  .mk [.prim .int] none none none (some c) none
#guard refinementsEquiv true
  (merge true (shapeless [.var "p"]) (refinedInt [.var "p", .var "q"])).refinementSlot
  (some [.var "p", .var "q"])
#guard refinementsEquiv true
  (merge true (refinedInt [.var "p", .var "q"]) (shapeless [.var "p"])).refinementSlot
  (some [.var "p", .var "q"])
#guard refinementsEquiv true
  (merge false (shapeless [.var "r"]) (refinedInt [.var "q"])).refinementSlot
  (some [.var "q", .var "r"])
#guard refinementsEquiv false
  (merge true (shapeless [.var "p"]) (shapeless [.var "p", .var "r"])).refinementSlot
  (some [.var "p"])

-- A range merged positively with `Int` or a wider range keeps its bound beside its refinements:
-- the join of `0..3{p}` and `Int{q}` holds at `5` only where `q` does. A negative merge adds no
-- bound.
private def refinedRange (n : Nat) (c : List Predicate) : CompactTy :=
  .mk [.uintRange n] none none none (some c) none
private def onlyP : Predicate → Bool := fun q => q == .var "p"
#guard slotRead (Predicate.readAt onlyP 5)
  (merge true (refinedRange 3 [.var "p"]) (refinedInt [.var "q"])).refinementSlot == some false
#guard slotRead (Predicate.readAt onlyP 1)
  (merge true (refinedRange 3 [.var "p"]) (refinedInt [.var "q"])).refinementSlot == some true
#guard slotRead (Predicate.readAt onlyP 5)
  (merge true (refinedInt [.var "q"]) (refinedRange 3 [.var "p"])).refinementSlot == some false
#guard slotRead (Predicate.readAt onlyP 5)
  (merge true (refinedRange 3 [.var "p"]) (refinedRange 7 [.var "q"])).refinementSlot
    == some false
#guard slotRead (Predicate.readAt (fun _ => true) 5)
  (merge false (refinedRange 3 [.var "p"]) (refinedInt [.var "q"])).refinementSlot == some true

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
    · rcases r with _ | ⟨m, L⟩
      · rfl
      · have hm : sizeOf m < sizeOf (CompactTy.mk a (some (m, L)) v f c wd) := by
          simp
          omega
        simp [hmap m hm, rowsEquiv_refl]
    · rcases v with _ | m
      · rfl
      · have hm : sizeOf m < sizeOf (CompactTy.mk a r (some m) f c wd) := by
          simp
          omega
        simp [hmap m hm]
    · rcases f with _ | ⟨k, t⟩
      · rfl
      · have hcov : covers t t = true := (covers_iff t t).mpr fun _ h => h
        simp [hcov]
    · simp [refinementsEquiv_refl _ c]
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

/-- Equivalent positions have the same product tree: `equiv` compares record slots by their keys,
and their payloads by `equiv`. -/
theorem hasPath_of_equiv : (a b : CompactTy) → equiv a b = true → a.hasPath = b.hasPath
  | .mk a1 none v1 f1 c1 wd1, .mk a2 none v2 f2 c2 wd2, _ => by
    funext π
    rw [hasPath, hasPath]
  | .mk a1 (some (m1, L1)) v1 f1 c1 wd1, .mk a2 (some (m2, L2)) v2 f2 c2 wd2, h => by
    rw [equiv.eq_def] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨-, -⟩, ⟨hr, -⟩⟩, -⟩, -⟩, -⟩ := h
    have hmap : (subtypeKeys m1 m2 (m1.map Prod.fst) && subtypeKeys m2 m1 (m2.map Prod.fst))
        = true := by
      simp only [Bool.and_eq_true] at hr ⊢
      exact hr.1
    obtain ⟨hkeys, hvw, -⟩ := mapClause_iff.mp hmap
    rw [hasPath_record, hasPath_record]
    exact mapHasPath_congr hkeys fun k v v' hv hv' => by
      have := lookup_sizeOf hv
      have := lookup_sizeOf hv'
      exact hasPath_of_equiv v v' (hvw k v v' hv hv')
  | .mk a1 none v1 f1 c1 wd1, .mk a2 (some _) v2 f2 c2 wd2, h
  | .mk a1 (some _) v1 f1 c1 wd1, .mk a2 none v2 f2 c2 wd2, h => by
    rw [equiv.eq_def] at h
    simp at h
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp; omega)

/-- Record slots `equiv` relates have the same tree. -/
theorem mapHasPath_of_mapClause {m1 m2 : List (FieldKey × CompactTy)}
    (h : (subtypeKeys m1 m2 (m1.map Prod.fst) && subtypeKeys m2 m1 (m2.map Prod.fst)) = true) :
    mapHasPath m1 = mapHasPath m2 := by
  obtain ⟨hkeys, hvw, -⟩ := mapClause_iff.mp h
  exact mapHasPath_congr hkeys fun k v v' hv hv' => hasPath_of_equiv v v' (hvw k v v' hv hv')

/-- Equivalent positions hold the same atoms and the same shape slots, so they agree on their rank
in the `Int` chain and on content off it. -/
theorem chain_of_equiv : (a b : CompactTy) → equiv a b = true →
    a.chainRank = b.chainRank ∧ a.offChain = b.offChain
  | .mk a1 r1 v1 f1 c1 wd1, .mk a2 r2 v2 f2 c2 wd2, h => by
    rw [equiv.eq_def] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, ⟨hr, -⟩⟩, hv⟩, hf⟩, -⟩ := h
    simp only [List.all_eq_true, List.contains_iff_mem] at h1 h2
    have hr' : r1.isSome = r2.isSome := by
      rcases r1 with _ | _ <;> rcases r2 with _ | _ <;> simp_all
    have hv' : v1.isSome = v2.isSome := by
      rcases v1 with _ | _ <;> rcases v2 with _ | _ <;> simp_all
    have hf' : f1.isSome = f2.isSome := by
      rcases f1 with _ | _ <;> rcases f2 with _ | _ <;> simp_all
    have ha : a1.any (·.chainRank.isNone) = a2.any (·.chainRank.isNone) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact ⟨fun ⟨x, hx, hn⟩ => ⟨x, h1 x hx, hn⟩, fun ⟨x, hx, hn⟩ => ⟨x, h2 x hx, hn⟩⟩
    exact ⟨widestRank_congr h1 h2, by simp only [offChain, ha, hr', hv', hf']⟩

theorem chainBesideOther_of_equiv {a b : CompactTy} (h : equiv a b = true) :
    a.chainBesideOther = b.chainBesideOther := by
  obtain ⟨h1, h2⟩ := chain_of_equiv a b h
  simp only [chainBesideOther, h1, h2]

/-- A slot equivalence satisfies `equiv`'s gated slot clause. -/
theorem gated_of_slot {g i : Bool} {c d : Option (List Predicate)}
    (h : refinementsEquiv i c d = true) : (g || refinementsEquiv i c d) = true := by
  simp [h]

theorem gated_symm {g i : Bool} {c d : Option (List Predicate)}
    (h : (g || refinementsEquiv i c d) = true) : (g || refinementsEquiv i d c) = true := by
  cases g
  · exact gated_of_slot (refinementsEquiv_symm (by simpa using h))
  · rfl

theorem gated_trans {g i : Bool} {c d e : Option (List Predicate)}
    (h1 : (g || refinementsEquiv i c d) = true) (h2 : (g || refinementsEquiv i d e) = true) :
    (g || refinementsEquiv i c e) = true := by
  cases g
  · exact gated_of_slot (refinementsEquiv_trans (by simpa using h1) (by simpa using h2))
  · rfl

theorem equiv_symm : (a b : CompactTy) → equiv a b = true → equiv b a = true
  | .mk a1 r1 v1 f1 c1 wd1, .mk a2 r2 v2 f2 c2 wd2 => by
    intro h
    have hg := chainBesideOther_of_equiv h
    have hw := (chain_of_equiv _ _ h).1
    rw [equiv.eq_def] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, hr⟩, hv⟩, hf⟩, hc⟩ := h
    rw [equiv.eq_def]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨h2, h1⟩, ?_⟩, ?_⟩, ?_⟩, by rw [← hg, ← hw]; exact gated_symm hc⟩
    · rcases r1 with _ | ⟨m1, L1⟩ <;> rcases r2 with _ | ⟨m2, L2⟩
      · simp_all
      · simp at hr
      · simp at hr
      · simp only [Bool.and_eq_true] at hr ⊢
        exact ⟨⟨⟨hr.1.1.2, hr.1.1.1⟩, rowsEquiv_symm hr.1.2⟩, by simp_all⟩
    · rcases v1 with _ | m1 <;> rcases v2 with _ | m2 <;> simp_all
    · rcases f1 with _ | ⟨k1, t1⟩ <;> rcases f2 with _ | ⟨k2, t2⟩
      · rfl
      · simp at hf
      · simp at hf
      · simp only [Bool.and_eq_true] at hf ⊢
        obtain ⟨⟨hk, h12⟩, h21⟩ := hf
        refine ⟨⟨?_, h21⟩, h12⟩
        simp at hk
        simp [hk]

theorem equiv_trans : (a b c : CompactTy) → equiv a b = true → equiv b c = true → equiv a c = true
  | .mk a1 r1 v1 f1 c1 wd1, .mk a2 r2 v2 f2 c2 wd2, .mk a3 r3 v3 f3 c3 wd3 => by
    intro hab hbc
    have hg := chainBesideOther_of_equiv hab
    have hw := (chain_of_equiv _ _ hab).1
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
      gated_trans habc (by rw [hg, hw]; exact hbcc)⟩
    · refine ⟨?_, ?_⟩
      rotate_left
      · simp only [beq_iff_eq] at habr hbcr ⊢
        exact habr.2.trans hbcr.2
      replace habr := habr.1
      replace hbcr := hbcr.1
      rcases r1 with _ | ⟨m1, L1⟩ <;> rcases r2 with _ | ⟨m2, L2⟩ <;>
        rcases r3 with _ | ⟨m3, L3⟩ <;>
        first
        | rfl
        | (simp at habr; done)
        | (simp at hbcr; done)
        | skip
      have habr' : ((subtypeKeys m1 m2 (m1.map Prod.fst) && subtypeKeys m2 m1 (m2.map Prod.fst))
          && rowsEquiv L1 L2) = true := habr
      have hbcr' : ((subtypeKeys m2 m3 (m2.map Prod.fst) && subtypeKeys m3 m2 (m3.map Prod.fst))
          && rowsEquiv L2 L3) = true := hbcr
      rw [Bool.and_eq_true] at habr' hbcr'
      show ((subtypeKeys m1 m3 (m1.map Prod.fst) && subtypeKeys m3 m1 (m3.map Prod.fst))
          && rowsEquiv L1 L3) = true
      rw [hmapTrans m1 m2 m3 (by simp; omega) (by simp; omega) habr'.1 hbcr'.1,
        rowsEquiv_trans habr'.2 hbcr'.2]
      rfl
    · rcases v1 with _ | m1 <;> rcases v2 with _ | m2 <;> rcases v3 with _ | m3 <;>
        first
        | rfl
        | (simp at habv; done)
        | (simp at hbcv; done)
        | (exact hmapTrans m1 m2 m3 (by simp; omega) (by simp; omega) habv hbcv)
    · rcases f1 with _ | ⟨k1, t1⟩ <;> rcases f2 with _ | ⟨k2, t2⟩ <;>
        rcases f3 with _ | ⟨k3, t3⟩ <;>
        first
        | rfl
        | (simp at habf; done)
        | (simp at hbcf; done)
        | skip
      simp only [Bool.and_eq_true] at habf hbcf ⊢
      obtain ⟨⟨habk, hab12⟩, hab21⟩ := habf
      obtain ⟨⟨hbck, hbc23⟩, hbc32⟩ := hbcf
      refine ⟨⟨?_, covers_trans hab12 hbc23⟩, covers_trans hbc32 hab21⟩
      simp at habk hbck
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


/-! ## The tree of a merge -/

/-- A position's record slot's map. -/
def recordMap : CompactTy → Option (List (FieldKey × CompactTy))
  | .mk _ r _ _ _ _ => r.map Prod.fst

theorem hasPath_cons (t : CompactTy) (k : FieldKey) (π : Path) :
    t.hasPath (k :: π) = match t.recordMap with
      | some m => mapHasPath m (k :: π)
      | none => false := by
  rcases t with ⟨a, _ | ⟨m, L⟩, v, f, c, wd⟩
  · rw [hasPath_cons_none]; rfl
  · rw [hasPath_record]; rfl

/-- The record slot of a merge holds a side's map where the other side has none. Where both have
one, the keys intersect at a positive merge and unite at a negative one. -/
theorem recordMap_merge (pol : Bool) (a b : CompactTy) :
    (merge pol a b).recordMap = match a.recordMap, b.recordMap with
      | none, r => r
      | some m, none => some m
      | some m1, some m2 => some (if pol then intersectMap pol m1 m2 else unionMap pol m1 m2) := by
  rcases a with ⟨a1, _ | ⟨m1, L1⟩, v1, f1, c1, wd1⟩ <;>
    rcases b with ⟨a2, _ | ⟨m2, L2⟩, v2, f2, c2, wd2⟩ <;>
    rw [merge.eq_def] <;> cases pol <;> simp [recordMap, unionMap]

/-- A path of an operand that survives a second positive merge survives the first. A positive merge
keeps a key only where both sides hold it or one side holds no record slot, and the first merge
holds a record slot wherever the operand does along the path. -/
theorem hasPath_merge_merge_true : (u y z : CompactTy) → (ρ : Path) → u.hasPath ρ = true →
    (merge true (merge true u y) z).hasPath ρ = true → (merge true u y).hasPath ρ = true
  | _, _, _, [], _, _ => hasPath_nil _
  | u, y, z, k :: σ, hu, hm => by
    rw [hasPath_cons] at hu hm ⊢
    rw [recordMap_merge, recordMap_merge] at hm
    rw [recordMap_merge]
    rcases hu1 : u.recordMap with _ | m1 <;> rcases hy : y.recordMap with _ | m2 <;>
      rcases hz : z.recordMap with _ | m3 <;>
      simp only [hu1, hy, hz, ↓reduceIte, mapHasPath_cons, intersectMap_lookup,
        Bool.false_eq_true] at hu hm ⊢
    all_goals first
      | exact hm
      | exact hu
      | (rcases h1 : m1.lookup k with _ | u' <;> rcases h2 : m2.lookup k with _ | y' <;>
          rcases h3 : m3.lookup k with _ | z' <;>
          simp only [h1, h2, h3, Bool.false_eq_true] at hu hm ⊢
         exact hasPath_merge_merge_true _ _ _ σ hu hm)

/-- A negative merge holds every path of its left operand. -/
theorem hasPath_merge_false_left : (x y : CompactTy) → (ρ : Path) → x.hasPath ρ = true →
    (merge false x y).hasPath ρ = true
  | _, _, [], _ => hasPath_nil _
  | x, y, k :: σ, hx => by
    rw [hasPath_cons] at hx ⊢
    rw [recordMap_merge]
    rcases h1 : x.recordMap with _ | m1 <;> rcases hy : y.recordMap with _ | m2 <;>
      simp only [h1, Bool.false_eq_true, ↓reduceIte, mapHasPath_cons, unionMap_lookup]
        at hx ⊢
    all_goals first
      | exact hx
      | (rcases hk : m1.lookup k with _ | x' <;> rcases h2 : m2.lookup k with _ | y' <;>
           simp only [hk, Bool.false_eq_true] at hx ⊢
         all_goals first | exact hx | exact hasPath_merge_false_left _ _ σ hx)

/-- A negative merge holds every path of its right operand. -/
theorem hasPath_merge_false_right : (x y : CompactTy) → (ρ : Path) → y.hasPath ρ = true →
    (merge false x y).hasPath ρ = true
  | _, _, [], _ => hasPath_nil _
  | x, y, k :: σ, hy => by
    rw [hasPath_cons] at hy ⊢
    rw [recordMap_merge]
    rcases hx : x.recordMap with _ | m1 <;> rcases h2 : y.recordMap with _ | m2 <;>
      simp only [h2, Bool.false_eq_true, ↓reduceIte, mapHasPath_cons, unionMap_lookup]
        at hy ⊢
    all_goals first
      | exact hy
      | (rcases h1 : m1.lookup k with _ | x' <;> rcases hk : m2.lookup k with _ | y' <;>
           simp only [hk, Bool.false_eq_true] at hy ⊢
         all_goals first | exact hy | exact hasPath_merge_false_right _ _ σ hy)

/-- The merge leaves a slot absent only when both operands do: the atom lists
concatenate, each shape slot takes the other side's when one is the identity, and the refinement
slots merge. What a slot *holds* is the polarity's question; that
it is populated at all is not. -/
theorem merge_slots (pol : Bool) (a1 a2 : List Atom)
    (r1 r2 : Option (List (FieldKey × CompactTy) × List (List Predicate)))
    (v1 v2 : Option (List (FieldKey × CompactTy)))
    (f1 f2 : Option (KindMerge × MergeTree (CompactTy × CompactTy))) (c1 c2 : Option (List Predicate)) :
    ∃ r v f, merge pol (.mk a1 r1 v1 f1 c1 wd1) (.mk a2 r2 v2 f2 c2 wd2)
        = .mk (a1 ++ a2) r v f
          (mergeSlot pol (CompactTy.mk a1 r1 v1 f1 c1 wd1).namesShape (widestRank a1) c1
            (CompactTy.mk a2 r2 v2 f2 c2 wd2).namesShape (widestRank a2) c2)
          (mergeWidth pol wd1 wd2) ∧
      (r = none ↔ r1 = none ∧ r2 = none) ∧ (v = none ↔ v1 = none ∧ v2 = none) ∧
      (f = none ↔ f1 = none ∧ f2 = none) := by
  rw [merge.eq_def]
  refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩
  · rcases r1 with _ | ⟨m1, L1⟩ <;> rcases r2 with _ | ⟨m2, L2⟩ <;> simp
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

/-- The function-slot equivalence, as a `Prop`: equal kinds, and each slot's operands `covers` the
other's. -/
def FunEquiv (s1 s2 : KindMerge × MergeTree (CompactTy × CompactTy)) : Prop :=
  s1.1 = s2.1 ∧ covers s1.2 s2.2 = true ∧ covers s2.2 s1.2 = true

/-- `FunEquiv` is exactly `equiv`'s fn clause. -/
theorem funClause_of_funEquiv {s1 s2 : KindMerge × MergeTree (CompactTy × CompactTy)}
    (h : FunEquiv s1 s2) : (s1.1 == s2.1 && covers s1.2 s2.2 && covers s2.2 s1.2) = true := by
  obtain ⟨hk, h12, h21⟩ := h
  simp [hk, h12, h21]

/-- A tree covers any tree holding each of its operands. -/
theorem covers_of_subset {t₁ t₂ : MergeTree (CompactTy × CompactTy)}
    (h : ∀ x ∈ t₁.leaves, x ∈ t₂.leaves) : covers t₁ t₂ = true :=
  (covers_iff t₁ t₂).mpr h

/-- Two slots of one kind holding the same operands are equivalent. -/
theorem funEquiv_of_leaves {s1 s2 : KindMerge × MergeTree (CompactTy × CompactTy)}
    (hk : s1.1 = s2.1) (h12 : ∀ x ∈ s1.2.leaves, x ∈ s2.2.leaves)
    (h21 : ∀ x ∈ s2.2.leaves, x ∈ s1.2.leaves) : FunEquiv s1 s2 :=
  ⟨hk, covers_of_subset h12, covers_of_subset h21⟩

/-- `FunEquiv` is reflexive. -/
theorem funEquiv_refl (s : KindMerge × MergeTree (CompactTy × CompactTy)) : FunEquiv s s :=
  funEquiv_of_leaves rfl (fun _ h => h) (fun _ h => h)

/-- The slot merge keeps both operands' trees, so swapping them keeps the operands. -/
theorem mergeFun_comm (s1 s2 : KindMerge × MergeTree (CompactTy × CompactTy)) :
    FunEquiv (mergeFun s1 s2) (mergeFun s2 s1) :=
  funEquiv_of_leaves (joinKind_comm _ _)
    (fun x hx => by
      simp only [mergeFun, MergeTree.leaves, List.mem_append] at hx ⊢
      exact hx.symm)
    (fun x hx => by
      simp only [mergeFun, MergeTree.leaves, List.mem_append] at hx ⊢
      exact hx.symm)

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
    · rcases r1 with _ | ⟨m1, L1⟩ <;> rcases r2 with _ | ⟨m2, L2⟩
      · rfl
      · simp [subtypeKeys_self, rowsEquiv_refl]
      · simp [subtypeKeys_self, rowsEquiv_refl]
      · have hpay : ∀ x y k, m1.lookup k = some x → m2.lookup k = some y →
            equiv (merge pol x y) (merge pol y x) = true := by
          intro x y k hx hy
          have hszx := lookup_sizeOf hx
          have hszy := lookup_sizeOf hy
          exact merge_comm pol x y
        cases pol
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
          refine ⟨by simpa [unionMap] using hunion false m1 m2 hpay, ?_⟩
          have hK := mapHasPath_of_mapClause (hunion false m1 m2 hpay)
          simp only [unionMap] at hK
          rw [← hK]
          exact mergeRows_comm false _ _ L1 L2
        · simp only [↓reduceIte, Bool.and_eq_true]
          refine ⟨by simpa using hinter true m1 m2 hpay, ?_⟩
          rw [← mapHasPath_of_mapClause (hinter true m1 m2 hpay)]
          exact mergeRows_comm true _ _ L1 L2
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
    · rcases f1 with _ | s1 <;> rcases f2 with _ | s2
      · rfl
      · simpa using funClause_of_funEquiv (funEquiv_refl s2)
      · simpa using funClause_of_funEquiv (funEquiv_refl s1)
      · simpa using funClause_of_funEquiv (mergeFun_comm s1 s2)
    · exact gated_of_slot (mergeSlot_comm _ pol _ _ c1 _ _ c2)
termination_by a b => (sizeOf a + sizeOf b, 1)
decreasing_by all_goals
  first
  | (apply Prod.Lex.left; simp; omega)
  | (apply Prod.Lex.right; simp; omega)

end

/-! ## Depth

`depth` bounds the child recursion used by materialization. Independently,
`merge_depth_le` proves that merging cannot exceed the larger operand depth. A function slot is as
deep as its deepest operand's domain or codomain, so the domain and codomain coalesce merges from
the operands are no deeper either (`Coalesce.lean`, `depth_opsDomain_le` and
`depth_opsCodomain_le`).
-/

mutual

/-- Nesting depth: one for the position, plus the deepest child. Atoms and refinements
do not nest, so they do not count. -/
def depth : CompactTy → Nat
  | .mk _ recF varT fn _ _ =>
    1 + Nat.max (optRecDepth recF) (Nat.max (optMapDepth varT) (optFnDepth fn))

def optRecDepth : Option (List (FieldKey × CompactTy) × List (List Predicate)) → Nat
  | none => 0
  | some (m, _) => mapDepth m

def optMapDepth : Option (List (FieldKey × CompactTy)) → Nat
  | none => 0
  | some m => mapDepth m

def mapDepth : List (FieldKey × CompactTy) → Nat
  | [] => 0
  | (_, w) :: rest => Nat.max (depth w) (mapDepth rest)

def optFnDepth : Option (KindMerge × MergeTree (CompactTy × CompactTy)) → Nat
  | none => 0
  | some (_, t) => opsDepth t

/-- The deepest domain or codomain among a slot's operands. -/
def opsDepth : MergeTree (CompactTy × CompactTy) → Nat
  | .leaf (d, cod) => Nat.max (depth d) (depth cod)
  | .node l r => Nat.max (opsDepth l) (opsDepth r)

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

/-- The slot merge is exactly as deep as its deeper operand tree. -/
theorem optFnDepth_mergeFun (s1 s2 : KindMerge × MergeTree (CompactTy × CompactTy)) :
    optFnDepth (some (mergeFun s1 s2)) = Nat.max (optFnDepth (some s1)) (optFnDepth (some s2)) := by
  obtain ⟨k1, t1⟩ := s1
  obtain ⟨k2, t2⟩ := s2
  simp only [mergeFun, optFnDepth, opsDepth]

theorem succ_max_le (A B : Nat) : 1 + Nat.max A B ≤ Nat.max (1 + A) (1 + B) := by
  simp only [Nat.max_def]
  split <;> split <;> omega

/-- A position is one deeper than its deepest component. -/
theorem depth_mk_le {a1 : List Atom}
    {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
    {v : Option (List (FieldKey × CompactTy))}
    {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))} {c : Option (List Predicate)} {bnd : Nat}
    (hr : optRecDepth r ≤ bnd) (hv : optMapDepth v ≤ bnd) (hf : optFnDepth f ≤ bnd) :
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
        depth x ≤ Nat.max (optRecDepth r1) (Nat.max (optMapDepth v1) (optFnDepth f1)) →
        depth y ≤ Nat.max (optRecDepth r2) (Nat.max (optMapDepth v2) (optFnDepth f2)) →
        depth (merge pol x y) ≤ Nat.max (depth x) (depth y) := by
      intro x y hx hy
      have hA : Nat.max (optRecDepth r1) (Nat.max (optMapDepth v1) (optFnDepth f1)) ≤ n := by
        rw [depth] at ha
        omega
      have hB : Nat.max (optRecDepth r2) (Nat.max (optMapDepth v2) (optFnDepth f2)) ≤ n := by
        rw [depth] at hb
        omega
      exact ih pol x y (Nat.le_trans hx hA) (Nat.le_trans hy hB)
    -- The three components, each bounded by the deeper input's deepest component.
    have hB1 := Nat.le_max_left
      (Nat.max (optRecDepth r1) (Nat.max (optMapDepth v1) (optFnDepth f1)))
      (Nat.max (optRecDepth r2) (Nat.max (optMapDepth v2) (optFnDepth f2)))
    have hB2 := Nat.le_max_right
      (Nat.max (optRecDepth r1) (Nat.max (optMapDepth v1) (optFnDepth f1)))
      (Nat.max (optRecDepth r2) (Nat.max (optMapDepth v2) (optFnDepth f2)))
    rw [merge.eq_def]
    dsimp only
    refine Nat.le_trans
      (depth_mk_le
        (bnd := Nat.max (Nat.max (optRecDepth r1) (Nat.max (optMapDepth v1) (optFnDepth f1)))
          (Nat.max (optRecDepth r2) (Nat.max (optMapDepth v2) (optFnDepth f2))))
        ?_ ?_ ?_) ?_
    · -- Records: intersected at a positive position, united at a negative one.
      rcases r1 with _ | ⟨m1, L1⟩
      · rcases r2 with _ | ⟨m2, L2⟩
        · simp [optRecDepth]
        · exact Nat.le_trans (Nat.le_max_left _ _) hB2
      · rcases r2 with _ | ⟨m2, L2⟩
        · exact Nat.le_trans (Nat.le_max_left _ _) hB1
        · have h1 : mapDepth m1 ≤ _ := Nat.le_trans (Nat.le_max_left _ _) hB1
          have h2 : mapDepth m2 ≤ _ := Nat.le_trans (Nat.le_max_left _ _) hB2
          have hr : ∀ v w, depth v ≤ mapDepth m1 → depth w ≤ mapDepth m2 →
              depth (merge pol v w) ≤ Nat.max (depth v) (depth w) := fun v w hv hw =>
            hchild v w (Nat.le_trans hv (Nat.le_max_left _ _))
              (Nat.le_trans hw (Nat.le_max_left _ _))
          cases pol
          · simpa [optRecDepth] using unionMap_depth_le h1 h2 hr
          · simpa [optRecDepth] using intersectMap_depth_le h1 h2 hr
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
      rcases f1 with _ | s1
      · rcases f2 with _ | s2
        · simp [optFnDepth]
        · exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hB2
      · rcases f2 with _ | s2
        · exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hB1
        · rw [optFnDepth_mergeFun]
          exact Nat.max_le.mpr
            ⟨Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hB1,
              Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hB2⟩
    · rw [depth, depth]
      exact succ_max_le _ _

/-- `merge` does not deepen a position, with no bound to supply. -/
theorem merge_depth_le (pol : Bool) (a b : CompactTy) :
    depth (merge pol a b) ≤ Nat.max (depth a) (depth b) :=
  merge_depth_le_bounded (Nat.max (depth a) (depth b)) pol a b
    (Nat.le_max_left _ _) (Nat.le_max_right _ _)

/-! ## Well-formedness of input bounds

`wellFormed` requires unique map keys, recursively well-formed children, non-conflicting
function kinds, and a refinement slot whenever content is present. A product has at least one row,
and its rows read only paths of its own tree (`hasPath`). It permits `unknown` kinds;
`kindResolvedAt` (`MaterializedMergeIsABound.lean`) adds the concrete-kind requirement.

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
     | some (m, L) =>
       wellFormedKeys m (m.map Prod.fst) && nodupKeys (m.map Prod.fst)
         && (!L.isEmpty && L.all (·.all (·.readsOnly (mapHasPath m)))))
      && (match v with
          | none => true
          | some m => wellFormedKeys m (m.map Prod.fst) && nodupKeys (m.map Prod.fst))
      && (match f with
          | none => true
          | some (k, t) => (k != .conflict) && wellFormedOps t)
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

/-- Every operand's domain and codomain is `wellFormed`. -/
def wellFormedOps : MergeTree (CompactTy × CompactTy) → Bool
  | .leaf (d, cod) => wellFormed d && wellFormed cod
  | .node l r => wellFormedOps l && wellFormedOps r
termination_by t => (sizeOf t, 0)
decreasing_by
  all_goals apply Prod.Lex.left
  all_goals simp
  all_goals omega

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
    obtain ⟨⟨⟨hwr, hwv⟩, _hwfn⟩, _hwc⟩ := hwf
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
    · rcases r1 with _ | ⟨m, L⟩
      · rfl
      · have hpay : ∀ x k, m.lookup k = some x → equiv (merge pol x x) x = true := by
          intro x k hx
          have hszx := lookup_sizeOf hx
          have hwx : wellFormed x = true :=
            (wfKeys_iff.mp (by simp only [Bool.and_eq_true] at hwr; simpa using hwr.1.1)) k
            (mem_keys_of_lookup hx) x hx
          exact merge_idem pol x hwx
        have hreads : ∀ r ∈ L, ∀ q ∈ r, q.readsOnly (mapHasPath m) = true := by
          simp only [Bool.and_eq_true, List.all_eq_true] at hwr
          exact hwr.2.2
        have hrows : rowsEquiv (mergeRows pol (fun π => mapHasPath m π && mapHasPath m π)
            (fun π => mapHasPath m π && mapHasPath m π) L L) L = true := by
          simpa only [Bool.and_self] using mergeRows_idem pol hreads
        cases pol
        · have hc := hmap false m hpay (unionMap false m m)
            (fun k => by
              rw [unionMap_lookup]
              rcases m.lookup k with _ | v <;> rfl)
          have hK := mapHasPath_of_mapClause hc
          simp only [unionMap] at hc hK
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
          refine ⟨by simpa using hc, ?_⟩
          rw [hK]
          exact hrows
        · have hc := hmap true m hpay (intersectMap true m m)
            (fun k => by
              rw [intersectMap_lookup]
              rcases m.lookup k with _ | v <;> rfl)
          simp only [↓reduceIte, Bool.and_eq_true]
          refine ⟨by simpa using hc, ?_⟩
          rw [mapHasPath_of_mapClause hc]
          exact hrows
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
    · rcases f1 with _ | ⟨k1, t1⟩
      · rfl
      · dsimp only
        have h := funClause_of_funEquiv (s1 := mergeFun (k1, t1) (k1, t1)) (s2 := (k1, t1))
          (funEquiv_of_leaves (joinKind_idem k1)
            (fun x hx => by
              simp only [mergeFun, MergeTree.leaves, List.mem_append, or_self] at hx
              exact hx)
            (fun x hx => by
              simp only [mergeFun, MergeTree.leaves, List.mem_append]
              exact .inl hx))
        simpa [mergeFun] using h
    · exact gated_of_slot (mergeSlot_idem _ pol _ _ c1)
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

/-- Replacing the left slot with an equivalent one keeps the merged slot's operands equivalent. -/
theorem mergeFun_congr_left {s1 s1' : KindMerge × MergeTree (CompactTy × CompactTy)}
    (sb : KindMerge × MergeTree (CompactTy × CompactTy)) (h : FunEquiv s1 s1') :
    FunEquiv (mergeFun s1 sb) (mergeFun s1' sb) := by
  obtain ⟨hk, h12, h21⟩ := h
  have side : ∀ {u u' : MergeTree (CompactTy × CompactTy)}, covers u u' = true →
      covers (MergeTree.node u sb.2) (MergeTree.node u' sb.2) = true := by
    intro u u' huu
    rw [covers_iff] at huu ⊢
    intro x hx
    simp only [MergeTree.leaves, List.mem_append] at hx ⊢
    exact hx.imp (huu x) id
  exact ⟨by simp [mergeFun, hk], side h12, side h21⟩

mutual

theorem merge_congr_left (pol : Bool) :
    (a a' b : CompactTy) → equiv a a' = true → equiv (merge pol a b) (merge pol a' b) = true
  | .mk a1 r1 v1 f1 c1 wd1, .mk a1' r1' v1' f1' c1' wd1', .mk b1 rb vb fb cb wdb => by
    intro h
    have hs := namesShape_of_equiv _ _ h
    have hw := (chain_of_equiv _ _ h).1
    -- The refinement slot, read off the merges before they unfold.
    have hslot : ((merge pol (.mk a1 r1 v1 f1 c1 wd1) (.mk b1 rb vb fb cb wdb)).chainBesideOther
        || refinementsEquiv
          (merge pol (.mk a1 r1 v1 f1 c1 wd1) (.mk b1 rb vb fb cb wdb)).chainRank.isSome
          (merge pol (.mk a1 r1 v1 f1 c1 wd1) (.mk b1 rb vb fb cb wdb)).refinementSlot
          (merge pol (.mk a1' r1' v1' f1' c1' wd1') (.mk b1 rb vb fb cb wdb)).refinementSlot)
        = true := by
      cases hga : (CompactTy.mk a1 r1 v1 f1 c1 wd1).chainBesideOther
      · have hcl : refinementsEquiv (CompactTy.mk a1 r1 v1 f1 c1 wd1).chainRank.isSome c1 c1'
            = true := by
          rw [equiv.eq_def] at h
          simp only [Bool.and_eq_true] at h
          simpa [hga] using h.2
        rw [refinementSlot_merge, refinementSlot_merge, ← hs, ← hw]
        refine gated_of_slot (refinementsEquiv_of_le (mergeSlot_congr_left pol _ _ _ _ cb hcl) ?_)
        -- The merged position compares as integers whenever `a`'s does.
        rw [chainRank_merge, ChainRank.omax_isSome]
        intro hi
        simp [hi]
      · simp [chainBesideOther_merge_left pol _ hga]
    rw [merge.eq_def, merge.eq_def] at hslot
    dsimp only [refinementSlot] at hslot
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
    · rcases r1 with _ | ⟨m1, L1⟩ <;> rcases r1' with _ | ⟨m1', L1'⟩ <;>
        first
        | (simp at hr; done)
        | skip
      · rcases rb with _ | ⟨mb, Lb⟩
        · rfl
        · simp [subtypeKeys_self, rowsEquiv_refl]
      · rcases rb with _ | ⟨mb, Lb⟩
        · simpa using hr
        · simp only [Bool.and_eq_true] at hr
          have hrm : (subtypeKeys m1 m1' (m1.map Prod.fst)
              && subtypeKeys m1' m1 (m1'.map Prod.fst)) = true := by
            simpa using hr.1
          have hcong : ∀ x x' y k, m1.lookup k = some x → m1'.lookup k = some x' →
              mb.lookup k = some y → equiv (merge pol x y) (merge pol x' y) = true := by
            intro x x' y k hx hx' hy
            have hszx := lookup_sizeOf hx
            have hszx' := lookup_sizeOf hx'
            have hszy := lookup_sizeOf hy
            have hxx' : equiv x x' = true :=
              (mapClause_iff.mp hrm).2.1 k x x' hx hx'
            exact merge_congr_left pol x x' y hxx'
          have hK1 := mapHasPath_of_mapClause hrm
          cases pol
          · have hc := hunionC false m1 m1' mb hrm hcong
            have hKM := mapHasPath_of_mapClause hc
            simp only [unionMap] at hc hKM
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
            refine ⟨by simpa using hc, ?_⟩
            rw [← hK1, ← hKM]
            exact mergeRows_congr false _ _ hr.2 (rowsEquiv_refl Lb)
          · have hc := hinterC true m1 m1' mb hrm hcong
            simp only [↓reduceIte, Bool.and_eq_true]
            refine ⟨by simpa using hc, ?_⟩
            rw [← hK1, ← mapHasPath_of_mapClause hc]
            exact mergeRows_congr true _ _ hr.2 (rowsEquiv_refl Lb)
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
        · obtain ⟨k1, t1⟩ := s1
          obtain ⟨k1', t1'⟩ := s1'
          simp only [Bool.and_eq_true] at hf
          obtain ⟨⟨hk, h12⟩, h21⟩ := hf
          have hde : FunEquiv (k1, t1) (k1', t1') := ⟨by simpa using hk, h12, h21⟩
          simpa using funClause_of_funEquiv (mergeFun_congr_left sb hde)
    · exact hslot
termination_by a a' b => (sizeOf a + sizeOf a' + sizeOf b, 1)
decreasing_by all_goals
  first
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

/-! ## The trees of the two associations

Each operand's rows are restricted to the paths its own tree and the merged tree both hold
([`mergeRows`]). Associativity of the rows needs the two associations to restrict each operand's
rows to the same paths, which holds because the trees nest as follows. -/

theorem hasPath_of_recordMap {t : CompactTy} {m : List (FieldKey × CompactTy)}
    (h : t.recordMap = some m) : t.hasPath = mapHasPath m := by
  rcases t with ⟨a, _ | ⟨m', L⟩, v, f, c, wd⟩
  · cases h
  · cases h
    exact hasPath_record

theorem recordMap_merge_some (pol : Bool) {x y : CompactTy} {m1 m2 : List (FieldKey × CompactTy)}
    (hx : x.recordMap = some m1) (hy : y.recordMap = some m2) :
    (merge pol x y).recordMap =
      some (if pol then intersectMap pol m1 m2 else unionMap pol m1 m2) := by
  rw [recordMap_merge, hx, hy]

/-- [`hasPath_merge_merge_true`] for the second operand. -/
theorem hasPath_merge_merge_true_mid (u y z : CompactTy) (ρ : Path) (hy : y.hasPath ρ = true)
    (hm : (merge true (merge true u y) z).hasPath ρ = true) :
    (merge true u y).hasPath ρ = true := by
  rw [hasPath_of_equiv _ _ (merge_comm true u y)]
  refine hasPath_merge_merge_true y u z ρ hy ?_
  rwa [← hasPath_of_equiv _ _ (merge_congr_left true _ _ z (merge_comm true u y))]

/-- A path of the inner left operand that survives the right-nested merge survives the inner one. -/
theorem hasPath_merge_true_merge_left (x y z : CompactTy) (ρ : Path) (hy : y.hasPath ρ = true)
    (hm : (merge true x (merge true y z)).hasPath ρ = true) :
    (merge true y z).hasPath ρ = true := by
  refine hasPath_merge_merge_true y z x ρ hy ?_
  rwa [← hasPath_of_equiv _ _ (merge_comm true x (merge true y z))]

/-- A path of the inner right operand that survives the right-nested merge survives the inner
one. -/
theorem hasPath_merge_true_merge_right (x y z : CompactTy) (ρ : Path) (hz : z.hasPath ρ = true)
    (hm : (merge true x (merge true y z)).hasPath ρ = true) :
    (merge true y z).hasPath ρ = true := by
  rw [hasPath_of_equiv _ _ (merge_comm true y z)]
  refine hasPath_merge_merge_true z y x ρ hz ?_
  rw [← hasPath_of_equiv _ _ (merge_congr_left true _ _ x (merge_comm true y z))]
  rwa [← hasPath_of_equiv _ _ (merge_comm true x (merge true y z))]

theorem assoc_keeps_bool {t1 t2 t3 t12 t23 tl tr : Bool} (hK : tl = tr)
    (hA : t1 = true → tl = true → t12 = true) (hB : t2 = true → tl = true → t12 = true)
    (hC : t2 = true → tr = true → t23 = true) (hD : t3 = true → tr = true → t23 = true) :
    ((t12 && tl) && (t1 && t12)) = (t1 && tr) ∧
      ((t12 && tl) && (t2 && t12)) = ((t23 && tr) && (t2 && t23)) ∧
      (t3 && tl) = ((t23 && tr) && (t3 && t23)) := by
  subst hK
  revert hA hB hC hD
  cases t1 <;> cases t2 <;> cases t3 <;> cases tl <;> cases t12 <;> cases t23 <;> decide

/-- Where the two associations' trees agree at a path, they restrict each operand's rows alike
there: the three conditions of [`mergeRows_assoc`]. -/
theorem assoc_keeps (pol : Bool) (x y z : CompactTy) (π : Path)
    (hK : (merge pol (merge pol x y) z).hasPath π = (merge pol x (merge pol y z)).hasPath π) :
    (((merge pol x y).hasPath π && (merge pol (merge pol x y) z).hasPath π) &&
        (x.hasPath π && (merge pol x y).hasPath π)) =
      (x.hasPath π && (merge pol x (merge pol y z)).hasPath π) ∧
    (((merge pol x y).hasPath π && (merge pol (merge pol x y) z).hasPath π) &&
        (y.hasPath π && (merge pol x y).hasPath π)) =
      (((merge pol y z).hasPath π && (merge pol x (merge pol y z)).hasPath π) &&
        (y.hasPath π && (merge pol y z).hasPath π)) ∧
    (z.hasPath π && (merge pol (merge pol x y) z).hasPath π) =
      (((merge pol y z).hasPath π && (merge pol x (merge pol y z)).hasPath π) &&
        (z.hasPath π && (merge pol y z).hasPath π)) := by
  refine assoc_keeps_bool hK ?_ ?_ ?_ ?_
  · cases pol
    · exact fun h _ => hasPath_merge_false_left x y π h
    · exact hasPath_merge_merge_true x y z π
  · cases pol
    · exact fun h _ => hasPath_merge_false_right x y π h
    · exact hasPath_merge_merge_true_mid x y z π
  · cases pol
    · exact fun h _ => hasPath_merge_false_left y z π h
    · exact hasPath_merge_true_merge_left x y z π
  · cases pol
    · exact fun h _ => hasPath_merge_false_right y z π h
    · exact hasPath_merge_true_merge_right x y z π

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
theorem mergeFun_kind (s1 s2 : KindMerge × MergeTree (CompactTy × CompactTy)) :
    (mergeFun s1 s2).1 = joinKind s1.1 s2.1 := rfl

/-- Merging slots in either association keeps the same operands. -/
theorem mergeFun_assoc (s1 s2 s3 : KindMerge × MergeTree (CompactTy × CompactTy)) :
    FunEquiv (mergeFun (mergeFun s1 s2) s3) (mergeFun s1 (mergeFun s2 s3)) :=
  funEquiv_of_leaves (joinKind_assoc _ _ _)
    (fun x hx => by
      simp only [mergeFun, MergeTree.leaves, List.append_assoc] at hx ⊢
      exact hx)
    (fun x hx => by
      simp only [mergeFun, MergeTree.leaves, List.append_assoc] at hx ⊢
      exact hx)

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
    have hslot : ((merge pol (merge pol (.mk a1 r1 v1 f1 c1 wd1) (.mk a2 r2 v2 f2 c2 wd2))
          (.mk a3 r3 v3 f3 c3 wd3)).chainBesideOther
        || refinementsEquiv
          (merge pol (merge pol (.mk a1 r1 v1 f1 c1 wd1) (.mk a2 r2 v2 f2 c2 wd2))
            (.mk a3 r3 v3 f3 c3 wd3)).chainRank.isSome
          (merge pol (merge pol (.mk a1 r1 v1 f1 c1 wd1) (.mk a2 r2 v2 f2 c2 wd2))
            (.mk a3 r3 v3 f3 c3 wd3)).refinementSlot
          (merge pol (.mk a1 r1 v1 f1 c1 wd1)
            (merge pol (.mk a2 r2 v2 f2 c2 wd2) (.mk a3 r3 v3 f3 c3 wd3))).refinementSlot)
        = true := by
      cases hg : (merge pol (merge pol (.mk a1 r1 v1 f1 c1 wd1) (.mk a2 r2 v2 f2 c2 wd2))
          (.mk a3 r3 v3 f3 c3 wd3)).chainBesideOther
      · rw [chainBesideOther, chainRank_merge, chainRank_merge, offChain_merge, offChain_merge,
          ChainRank.omax_isSome, ChainRank.omax_isSome] at hg
        refine gated_of_slot ?_
        rw [chainRank_merge, chainRank_merge, ChainRank.omax_isSome, ChainRank.omax_isSome]
        rw [refinementSlot_merge, refinementSlot_merge, namesShape_merge, refinementSlot_merge,
          refinementSlot_merge, namesShape_merge, chainRank_merge, chainRank_merge,
          namesShape_eq (.mk a1 r1 v1 f1 c1 wd1), namesShape_eq (.mk a2 r2 v2 f2 c2 wd2),
          namesShape_eq (.mk a3 r3 v3 f3 c3 wd3)]
        exact mergeSlot_assoc pol _ _ _ _ _ _ c1 c2 c3 hg
      · rfl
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
    · rcases r1 with _ | ⟨m1, L1⟩ <;> rcases r2 with _ | ⟨m2, L2⟩ <;>
          rcases r3 with _ | ⟨m3, L3⟩ <;>
        first
        | rfl
        | (simp [subtypeKeys_self, rowsEquiv_refl]; done)
        | skip
      have hassoc : ∀ x y z k, m1.lookup k = some x → m2.lookup k = some y →
          m3.lookup k = some z →
          equiv (merge pol (merge pol x y) z) (merge pol x (merge pol y z)) = true := by
        intro x y z k hx hy hz
        have hszx := lookup_sizeOf hx
        have hszy := lookup_sizeOf hy
        have hszz := lookup_sizeOf hz
        exact merge_assoc pol x y z
      have hx1 : (CompactTy.mk a1 (some (m1, L1)) v1 f1 c1 wd1).recordMap = some m1 := rfl
      have hx2 : (CompactTy.mk a2 (some (m2, L2)) v2 f2 c2 wd2).recordMap = some m2 := rfl
      have hx3 : (CompactTy.mk a3 (some (m3, L3)) v3 f3 c3 wd3).recordMap = some m3 := rfl
      have r12 := recordMap_merge_some pol hx1 hx2
      have r23 := recordMap_merge_some pol hx2 hx3
      have rL := recordMap_merge_some pol r12 hx3
      have rR := recordMap_merge_some pol hx1 r23
      have hk := fun π => assoc_keeps pol (.mk a1 (some (m1, L1)) v1 f1 c1 wd1)
        (.mk a2 (some (m2, L2)) v2 f2 c2 wd2) (.mk a3 (some (m3, L3)) v3 f3 c3 wd3) π
      rw [hasPath_of_recordMap rL, hasPath_of_recordMap rR, hasPath_of_recordMap r12,
        hasPath_of_recordMap r23, hasPath_of_recordMap hx1, hasPath_of_recordMap hx2,
        hasPath_of_recordMap hx3] at hk
      cases pol
      · have hc := hunionA false m1 m2 m3 hassoc
        simp only [Bool.false_eq_true, ↓reduceIte] at hk
        replace hk := fun π => hk π (congrFun (mapHasPath_of_mapClause hc) π)
        simp only [unionMap] at hk hc
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
        refine ⟨by simpa using hc, ?_⟩
        exact mergeRows_assoc false (fun _ _ _ _ π _ => (hk π).1)
          (fun _ _ _ _ π _ => (hk π).2.1) (fun _ _ _ _ π _ => (hk π).2.2)
      · have hc := hinterA true m1 m2 m3 hassoc
        simp only [↓reduceIte] at hk
        replace hk := fun π => hk π (congrFun (mapHasPath_of_mapClause hc) π)
        simp only [↓reduceIte, Bool.and_eq_true]
        refine ⟨by simpa using hc, ?_⟩
        exact mergeRows_assoc true (fun _ _ _ _ π _ => (hk π).1)
          (fun _ _ _ _ π _ => (hk π).2.1) (fun _ _ _ _ π _ => (hk π).2.2)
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
      simpa using funClause_of_funEquiv (mergeFun_assoc s1 s2 s3)
    · exact hslot
termination_by a b c => (sizeOf a + sizeOf b + sizeOf c, 1)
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
  have hs : (CompactTy.mk [] none none none none none).namesShape = false := rfl
  rw [hs, show widestRank [] = none from rfl, mergeSlot_empty_left]
  cases pol <;> rfl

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

/-- Equivalent positions absorb each other. -/
theorem absorbedBy_of_equiv (pol : Bool) {a b : CompactTy} (h : equiv a b = true)
    (hb : wellFormed b = true) : absorbedBy pol a b :=
  equiv_trans _ _ _ (merge_congr_left pol a b b h) (merge_idem pol b hb)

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
