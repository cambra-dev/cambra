import CclFormal.Ty

/-!
# A refinement set read as a formula

A refinement set is the conjunction of its predicates, and a predicate built with `and` and `or` is
the conjunction or disjunction of its operands. Every other predicate is an atom: this module
interprets nothing else. `Predicate.holds` evaluates a predicate under an assignment of truth values
to atoms, and `PropEntails` is entailment over every assignment, which `propEntails` decides through
disjunctive normal form (`propEntails_iff`).

Two kinds of atom have a reading every theory shares (`Theory.atom_coherent`). At most one atom
`__elem == 𝑙` holds, and a bound `__elem < 𝑚` that holds makes `__elem < 𝑛` hold for every `𝑛 ≥ 𝑚`.
An assignment that keeps both is coherent (`Coherent`). `CoherentEntails` is entailment over every
coherent assignment, which `coherentEntails` decides (`coherentEntails_iff`).

The positive merge joins refinement sets with `or` (`Merge.lean`, "The refinement slot"), and the
refinement slots of two compact positions are equivalent when their formulas hold alike under every
coherent assignment (`refinementsEquiv`). A theory (`Theory.lean`) interprets the atoms; coherent
entailment holds in every theory.

`entailsStructurally` mirrors `compact.rs :: entails_structurally`, the check `constrain_refined`
runs before asking the solver. It reads the held set and the demand in disjunctive normal form,
without the disjuncts that require `__elem` to equal two different literals (`ofSet`). It accepts
the demand when each held disjunct implies one of the demand's (`impliedBy`): each conjunct of the
demand's disjunct is one of the held disjunct's, or a bound `__elem < 𝑛` that one of the held
disjunct's bounds implies. That decides coherent entailment of the one demand.
-/

namespace CclFormal

/-! ## Truth under an assignment -/

/-- Truth of `p` when each atom `a` has the truth value `v a`. `and` and `or` are interpreted; every
other predicate is an atom. -/
def Predicate.holds (v : Predicate → Bool) : Predicate → Bool
  | .binop op a b =>
      if op = "and" then a.holds v && b.holds v
      else if op = "or" then a.holds v || b.holds v
      else v (.binop op a b)
  | p => v p

/-- Every predicate of a set holds: the set read as a conjunction. -/
def Predicate.allHold (v : Predicate → Bool) (ps : List Predicate) : Bool :=
  ps.all (Predicate.holds v)

theorem Predicate.allHold_nil (v : Predicate → Bool) : Predicate.allHold v [] = true := rfl

theorem Predicate.allHold_append (v : Predicate → Bool) (ps qs : List Predicate) :
    Predicate.allHold v (ps ++ qs) = (Predicate.allHold v ps && Predicate.allHold v qs) := by
  simp [Predicate.allHold, List.all_append]

theorem Predicate.allHold_iff (v : Predicate → Bool) (ps : List Predicate) :
    Predicate.allHold v ps = true ↔ ∀ p ∈ ps, p.holds v = true := by
  simp [Predicate.allHold, List.all_eq_true]

/-- Under the assignment making every atom true, every predicate holds: a formula built from `and`
and `or` alone is never unsatisfiable. -/
theorem Predicate.holds_true : (p : Predicate) → p.holds (fun _ => true) = true
  | .binop op a b => by
      unfold Predicate.holds
      have ha := Predicate.holds_true a
      have hb := Predicate.holds_true b
      split <;> (try split) <;> simp_all
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => rfl

/-- Under the assignment making every atom false, no predicate holds. -/
theorem Predicate.holds_false : (p : Predicate) → p.holds (fun _ => false) = false
  | .binop op a b => by
      unfold Predicate.holds
      have ha := Predicate.holds_false a
      have hb := Predicate.holds_false b
      split <;> (try split) <;> simp_all
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => rfl

theorem Predicate.allHold_true (ps : List Predicate) :
    Predicate.allHold (fun _ => true) ps = true := by
  simp [Predicate.allHold, List.all_eq_true, Predicate.holds_true]

/-- A set holds under the all-false assignment exactly when it is empty. -/
theorem Predicate.allHold_false (ps : List Predicate) :
    Predicate.allHold (fun _ => false) ps = true ↔ ps = [] := by
  cases ps with
  | nil => simp [Predicate.allHold]
  | cons p ps => simp [Predicate.allHold, Predicate.holds_false]

/-! ## Propositional entailment -/

/-- `H` entails `D` whatever truth its atoms take. -/
def PropEntails (H D : List Predicate) : Prop :=
  ∀ v, Predicate.allHold v H = true → Predicate.allHold v D = true

theorem PropEntails.refl (H : List Predicate) : PropEntails H H := fun _ h => h

theorem PropEntails.trans {H M D : List Predicate} (h1 : PropEntails H M) (h2 : PropEntails M D) :
    PropEntails H D := fun v h => h2 v (h1 v h)

/-- A set entails each of its subsets. -/
theorem PropEntails.of_subset {H D : List Predicate} (h : ∀ p ∈ D, p ∈ H) : PropEntails H D := by
  intro v hv
  rw [Predicate.allHold_iff] at hv ⊢
  exact fun p hp => hv p (h p hp)

/-- The pairwise concatenations of two lists of conjunctions: their conjunction, in disjunctive
normal form. -/
def conjProd {α : Type} (xs ys : List (List α)) : List (List α) :=
  xs.flatMap fun x => ys.map fun y => x ++ y

theorem any_conjProd {α : Type} (v : α → Bool) (xs ys : List (List α)) :
    (conjProd xs ys).any (fun c => c.all v) = (xs.any (fun c => c.all v) && ys.any (fun c => c.all v))
      := by
  apply Bool.eq_iff_iff.mpr
  simp only [conjProd, List.any_flatMap, List.any_map, Bool.and_eq_true, List.any_eq_true,
    Function.comp, List.all_append]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨⟨x, hx, hxy.1⟩, ⟨y, hy, hxy.2⟩⟩
  · rintro ⟨⟨x, hx, hxv⟩, ⟨y, hy, hyv⟩⟩
    exact ⟨x, hx, y, hy, by simp [hxv, hyv]⟩

theorem mem_conjProd {α : Type} {xs ys : List (List α)} {c : List α} :
    c ∈ conjProd xs ys ↔ ∃ x ∈ xs, ∃ y ∈ ys, c = x ++ y := by
  simp only [conjProd, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩

/-- A predicate's disjunctive normal form: a list of disjuncts, each a list of atoms. -/
def Predicate.dnf : Predicate → List (List Predicate)
  | .binop op a b =>
      if op = "and" then conjProd a.dnf b.dnf
      else if op = "or" then a.dnf ++ b.dnf
      else [[.binop op a b]]
  | p => [[p]]

/-- A set's disjunctive normal form: the conjunction of its predicates'. -/
def dnfAll : List Predicate → List (List Predicate)
  | [] => [[]]
  | p :: ps => conjProd p.dnf (dnfAll ps)

theorem Predicate.holds_eq_dnf (v : Predicate → Bool) :
    (p : Predicate) → p.holds v = p.dnf.any (fun c => c.all v)
  | .binop op a b => by
      have ha := Predicate.holds_eq_dnf v a
      have hb := Predicate.holds_eq_dnf v b
      by_cases hand : op = "and"
      · subst hand
        simp [Predicate.holds, Predicate.dnf, any_conjProd, ha, hb]
      · by_cases hor : op = "or"
        · subst hor
          simp only [Predicate.holds, Predicate.dnf, if_neg (show ¬ ("or" = "and") by decide),
            ite_true, List.any_append, ha, hb]
        · simp [Predicate.holds, Predicate.dnf, hand, hor]
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => by
      simp [Predicate.holds, Predicate.dnf]

theorem Predicate.allHold_eq_dnfAll (v : Predicate → Bool) :
    (ps : List Predicate) → Predicate.allHold v ps = (dnfAll ps).any (fun c => c.all v)
  | [] => by simp [Predicate.allHold, dnfAll]
  | p :: ps => by
      have ih := Predicate.allHold_eq_dnfAll v ps
      simp only [Predicate.allHold, List.all_cons] at ih ⊢
      rw [dnfAll, any_conjProd, ← Predicate.holds_eq_dnf, ih]

/-- Decide `PropEntails`: each disjunct of `H`'s normal form contains a disjunct of `D`'s. -/
def propEntails (H D : List Predicate) : Bool :=
  (dnfAll H).all fun h => (dnfAll D).any fun d => d.all fun a => h.contains a

theorem propEntails_iff {H D : List Predicate} : propEntails H D = true ↔ PropEntails H D := by
  constructor
  · intro h v hv
    rw [Predicate.allHold_eq_dnfAll] at hv ⊢
    obtain ⟨c, hc, hcv⟩ := List.any_eq_true.mp hv
    obtain ⟨d, hd, hdc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
    refine List.any_eq_true.mpr ⟨d, hd, List.all_eq_true.mpr fun a ha => ?_⟩
    have hac := List.contains_iff_mem.mp (List.all_eq_true.mp hdc a ha)
    exact List.all_eq_true.mp hcv a hac
  · intro h
    refine List.all_eq_true.mpr fun c hc => ?_
    -- The assignment making exactly `c`'s atoms true satisfies `H`, so it satisfies `D`.
    have hv : Predicate.allHold (fun a => c.contains a) H = true := by
      rw [Predicate.allHold_eq_dnfAll]
      exact List.any_eq_true.mpr ⟨c, hc, List.all_eq_true.mpr fun a ha => List.contains_iff_mem.mpr ha⟩
    have hD := h _ hv
    rw [Predicate.allHold_eq_dnfAll] at hD
    exact hD

instance (H D : List Predicate) : Decidable (PropEntails H D) :=
  decidable_of_iff _ propEntails_iff

/-- Two sets with the same truth under every assignment. -/
def propEquiv (H D : List Predicate) : Bool := propEntails H D && propEntails D H

theorem propEquiv_iff {H D : List Predicate} :
    propEquiv H D = true ↔ ∀ v, Predicate.allHold v H = Predicate.allHold v D := by
  rw [propEquiv, Bool.and_eq_true, propEntails_iff, propEntails_iff]
  constructor
  · rintro ⟨h1, h2⟩ v
    cases hH : Predicate.allHold v H <;> cases hD : Predicate.allHold v D
    · rfl
    · exact absurd (h2 v hD) (by simp [hH])
    · exact absurd (h1 v hH) (by simp [hD])
    · rfl
  · intro h
    exact ⟨fun v hv => (h v) ▸ hv, fun v hv => (h v).symm ▸ hv⟩

/-- Two equivalent sets are both empty or both not: a non-empty set fails under the all-false
assignment, which the empty set survives. -/
theorem propEquiv_nil_iff {H D : List Predicate} (h : propEquiv H D = true) : H = [] ↔ D = [] := by
  have hv := propEquiv_iff.mp h (fun _ => false)
  rw [← Predicate.allHold_false H, ← Predicate.allHold_false D, hv]

/-! ## Coherent assignments

The structural check reads two kinds of atom beside `and` and `or` (`compact.rs :: elem_equals` and
`compact.rs :: elem_below`). An atom `__elem == 𝑙` for a literal `𝑙` holds of one value, so at most
one such atom holds at a point. A bound `__elem < 𝑛` for an integer literal `𝑛` holds of the
integers below `𝑛`, so where it holds every `__elem < 𝑚` with `𝑛 ≤ 𝑚` holds too. An assignment that
keeps both is coherent. Every theory's points assign coherently (`Theory.atom_coherent`), so
coherent entailment holds in every theory.
-/

/-- Whether a term is `__elem`. The readers below test it as a `Bool`, so that the definition of a
coherent assignment, and of a theory, needs no decision of `Predicate` equality. -/
def Predicate.isElem : Predicate → Bool
  | .elem => true
  | _ => false

theorem Predicate.eq_elem_of_isElem {a : Predicate} (h : a.isElem = true) : a = .elem := by
  cases a <;> first | rfl | exact nomatch h

/-- The integer an integer literal holds. -/
def Predicate.intLit : Predicate → Option Int
  | .litInt n => some n
  | _ => none

/-- A literal: what `elem_equals` reads an `==` with `__elem` against. -/
def Predicate.isLit : Predicate → Bool
  | .litInt _ | .litBool _ | .litStr _ | .litUnit => true
  | _ => false

/-- `compact.rs :: elem_equals`: the literal `𝑙` where the atom is `__elem == 𝑙` or
`𝑙 == __elem`. -/
def Predicate.elemEquals : Predicate → Option Predicate
  | .binop op a b =>
      if op = "eq" then
        if (a.isElem && b.isLit) = true then some b
        else if (b.isElem && a.isLit) = true then some a
        else none
      else none
  | _ => none

/-- `compact.rs :: elem_below`: `𝑛` where the atom is `__elem < 𝑛` or `𝑛 > __elem` for an integer
literal `𝑛`. -/
def Predicate.elemBelow : Predicate → Option Int
  | .binop op a b =>
      if op = "lt" then (if a.isElem then b.intLit else none)
      else if op = "gt" then (if b.isElem then a.intLit else none)
      else none
  | _ => none

/-- An atom `__elem == 𝑙` compares by `eq`. -/
theorem Predicate.op_of_elemEquals {op : String} {a b l : Predicate}
    (h : (Predicate.binop op a b).elemEquals = some l) : op = "eq" := by
  dsimp only [Predicate.elemEquals] at h
  by_cases ho : op = "eq"
  · exact ho
  · rw [if_neg ho] at h
    exact nomatch h

/-- An atom `__elem == 𝑙` is no bound. -/
theorem Predicate.elemBelow_of_elemEquals {a l : Predicate} (h : a.elemEquals = some l) :
    a.elemBelow = none := by
  match a, h with
  | .binop op x y, h =>
      have hop := Predicate.op_of_elemEquals h
      subst hop
      dsimp only [Predicate.elemBelow]
      rw [if_neg (by decide), if_neg (by decide)]

/-- A coherent assignment: at most one atom `__elem == 𝑙` holds, and a bound `__elem < 𝑚` that holds
makes every bound `__elem < 𝑛` with `𝑚 ≤ 𝑛` hold. -/
structure Coherent (v : Predicate → Bool) : Prop where
  equals : ∀ {a b l l'}, a.elemEquals = some l → b.elemEquals = some l' → v a = true →
    v b = true → l = l'
  below : ∀ {a b m n}, a.elemBelow = some m → b.elemBelow = some n → m ≤ n → v a = true →
    v b = true

/-- Coherence reads only the atoms `__elem == 𝑙` and the bounds. -/
theorem Coherent.congr {w w' : Predicate → Bool} (hw : Coherent w)
    (h : ∀ a, (∃ l, a.elemEquals = some l) ∨ (∃ n, a.elemBelow = some n) → w' a = w a) :
    Coherent w' where
  equals hl hl' ha hb := hw.equals hl hl' (by rw [← h _ (.inl ⟨_, hl⟩)]; exact ha)
    (by rw [← h _ (.inl ⟨_, hl'⟩)]; exact hb)
  below hm hn hmn ha := by
    rw [h _ (.inr ⟨_, hn⟩)]
    exact hw.below hm hn hmn (by rw [← h _ (.inr ⟨_, hm⟩)]; exact ha)

/-- The assignment making every atom false is coherent. -/
theorem Coherent.allFalse : Coherent fun _ => false :=
  ⟨fun _ _ h _ => (nomatch h), fun _ _ _ h => (nomatch h)⟩

/-- Whether every two atoms `__elem == 𝑙` of a conjunction name one literal. `compact.rs :: product`
leaves out a disjunct where two do not: no value satisfies it. -/
def pinsAgree (c : List Predicate) : Bool :=
  c.all fun a => c.all fun b =>
    match a.elemEquals, b.elemEquals with
    | some l, some l' => decide (l = l')
    | _, _ => true

theorem pinsAgree_iff {c : List Predicate} :
    pinsAgree c = true ↔ ∀ a ∈ c, ∀ b ∈ c, ∀ l l', a.elemEquals = some l →
      b.elemEquals = some l' → l = l' := by
  unfold pinsAgree
  constructor
  · intro h a ha b hb l l' hl hl'
    have := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
    rw [hl, hl'] at this
    exact of_decide_eq_true this
  · intro h
    refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb => ?_
    cases hl : a.elemEquals with
    | none => rfl
    | some l =>
        cases hl' : b.elemEquals with
        | none => rfl
        | some l' => exact decide_eq_true (h a ha b hb l l' hl hl')

/-- A conjunction a coherent assignment satisfies has agreeing `==` atoms. -/
theorem pinsAgree_of_coherent {v : Predicate → Bool} (hv : Coherent v) {c : List Predicate}
    (hc : c.all v = true) : pinsAgree c = true :=
  pinsAgree_iff.mpr fun a ha b hb _ _ hl hl' =>
    hv.equals hl hl' (List.all_eq_true.mp hc a ha) (List.all_eq_true.mp hc b hb)

/-- `JoinDisjunct::of_set`: a set read as a disjunction of conjunctions, each conjunction the list
of its conjuncts. It is the set's disjunctive normal form without the disjuncts whose `==` atoms
name two different literals (`compact.rs :: clauses_of`). -/
def ofSet (H : List Predicate) : List (List Predicate) := (dnfAll H).filter pinsAgree

theorem mem_ofSet {H c : List Predicate} : c ∈ ofSet H ↔ c ∈ dnfAll H ∧ pinsAgree c = true :=
  List.mem_filter

/-- Under a coherent assignment a set holds exactly where a disjunct of its reading does. -/
theorem allHold_eq_ofSet {v : Predicate → Bool} (hv : Coherent v) (H : List Predicate) :
    Predicate.allHold v H = (ofSet H).any fun c => c.all v := by
  rw [Predicate.allHold_eq_dnfAll]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hcv⟩
    exact ⟨c, mem_ofSet.mpr ⟨hc, pinsAgree_of_coherent hv hcv⟩, hcv⟩
  · rintro ⟨c, hc, hcv⟩
    exact ⟨c, (mem_ofSet.mp hc).1, hcv⟩

/-- Whether the bounds of `c` imply the bound `__elem < 𝑛`: `c` holds a bound `__elem < 𝑚` with
`𝑚 ≤ 𝑛`. -/
def boundsImply (c : List Predicate) (n : Int) : Bool :=
  c.any fun b =>
    match b.elemBelow with
    | some m => decide (m ≤ n)
    | none => false

theorem boundsImply_iff {c : List Predicate} {n : Int} :
    boundsImply c n = true ↔ ∃ b ∈ c, ∃ m, b.elemBelow = some m ∧ m ≤ n := by
  unfold boundsImply
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, hb, h⟩
    cases hm : b.elemBelow with
    | none => rw [hm] at h; exact nomatch h
    | some m =>
        rw [hm] at h
        exact ⟨b, hb, m, hm, of_decide_eq_true h⟩
  · rintro ⟨b, hb, m, hm, hmn⟩
    exact ⟨b, hb, by rw [hm]; exact decide_eq_true hmn⟩

/-- `JoinDisjunct::implied_by`: the conjunction `c` implies the conjunction `d` when each conjunct
of `d` is one of `c`'s, or a bound `__elem < 𝑛` that `c`'s bounds imply. -/
def impliedBy (d c : List Predicate) : Bool :=
  d.all fun a =>
    match a.elemBelow with
    | some n => boundsImply c n
    | none => c.contains a

/-- Under a coherent assignment, a conjunction holds where one implying it does. -/
theorem all_of_impliedBy {v : Predicate → Bool} (hv : Coherent v) {d c : List Predicate}
    (h : impliedBy d c = true) (hc : c.all v = true) : d.all v = true := by
  refine List.all_eq_true.mpr fun a ha => ?_
  have hd := List.all_eq_true.mp h a ha
  cases hn : a.elemBelow with
  | none =>
      rw [hn] at hd
      exact List.all_eq_true.mp hc a (List.contains_iff_mem.mp hd)
  | some n =>
      rw [hn] at hd
      obtain ⟨b, hb, m, hm, hmn⟩ := boundsImply_iff.mp hd
      exact hv.below hm hn hmn (List.all_eq_true.mp hc b hb)

/-- The assignment making true the conjuncts of `c` and the bounds `c`'s bounds imply. Where the
`==` atoms of `c` agree, it is the least coherent assignment `c` holds under. -/
def impliedAssignment (c : List Predicate) (a : Predicate) : Bool :=
  c.contains a ||
    match a.elemBelow with
    | some n => boundsImply c n
    | none => false

theorem all_impliedAssignment (c : List Predicate) : c.all (impliedAssignment c) = true :=
  List.all_eq_true.mpr fun a ha => by
    unfold impliedAssignment
    rw [List.contains_iff_mem.mpr ha, Bool.true_or]

/-- An `==` atom the implied assignment makes true is a conjunct. -/
theorem mem_of_impliedAssignment {c : List Predicate} {a l : Predicate}
    (hl : a.elemEquals = some l) (ha : impliedAssignment c a = true) : a ∈ c := by
  unfold impliedAssignment at ha
  simp only [Predicate.elemBelow_of_elemEquals hl, Bool.or_false] at ha
  exact List.contains_iff_mem.mp ha

theorem coherent_impliedAssignment {c : List Predicate} (hc : pinsAgree c = true) :
    Coherent (impliedAssignment c) where
  equals {_ _ l l'} hl hl' ha hb :=
    pinsAgree_iff.mp hc _ (mem_of_impliedAssignment hl ha) _ (mem_of_impliedAssignment hl' hb) l
      l' hl hl'
  below {a b m n} hm hn hmn ha := by
    unfold impliedAssignment at ha ⊢
    simp only [hm] at ha
    simp only [hn]
    have himp : boundsImply c n = true := by
      rcases Bool.or_eq_true_iff.mp ha with hmem | himp
      · exact boundsImply_iff.mpr ⟨a, List.contains_iff_mem.mp hmem, m, hm, hmn⟩
      · obtain ⟨b', hb', k, hk, hkm⟩ := boundsImply_iff.mp himp
        exact boundsImply_iff.mpr ⟨b', hb', k, hk, Int.le_trans hkm hmn⟩
    rw [himp, Bool.or_true]

/-- A conjunction the implied assignment of `c` satisfies is implied by `c`. -/
theorem impliedBy_of_all {d c : List Predicate} (h : d.all (impliedAssignment c) = true) :
    impliedBy d c = true := by
  refine List.all_eq_true.mpr fun a ha => ?_
  have hv := List.all_eq_true.mp h a ha
  unfold impliedAssignment at hv
  cases hn : a.elemBelow with
  | none =>
      simp only [hn, Bool.or_false] at hv
      exact hv
  | some n =>
      simp only [hn] at hv
      rcases Bool.or_eq_true_iff.mp hv with hmem | himp
      · exact boundsImply_iff.mpr ⟨a, List.contains_iff_mem.mp hmem, n, hn, Int.le_refl n⟩
      · exact himp

/-- `H` entails `D` under every coherent assignment. -/
def CoherentEntails (H D : List Predicate) : Prop :=
  ∀ v, Coherent v → Predicate.allHold v H = true → Predicate.allHold v D = true

theorem PropEntails.coherent {H D : List Predicate} (h : PropEntails H D) : CoherentEntails H D :=
  fun v _ => h v

theorem CoherentEntails.refl (H : List Predicate) : CoherentEntails H H := fun _ _ h => h

theorem CoherentEntails.trans {H M D : List Predicate} (h1 : CoherentEntails H M)
    (h2 : CoherentEntails M D) : CoherentEntails H D := fun v hv h => h2 v hv (h1 v hv h)

/-- Decide `CoherentEntails`: each disjunct of `H`'s reading implies a disjunct of `D`'s. -/
def coherentEntails (H D : List Predicate) : Bool :=
  (ofSet H).all fun c => (ofSet D).any fun d => impliedBy d c

theorem coherentEntails_iff {H D : List Predicate} :
    coherentEntails H D = true ↔ CoherentEntails H D := by
  constructor
  · intro h v hv hH
    rw [allHold_eq_ofSet hv] at hH ⊢
    obtain ⟨c, hc, hcv⟩ := List.any_eq_true.mp hH
    obtain ⟨d, hd, hdc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
    exact List.any_eq_true.mpr ⟨d, hd, all_of_impliedBy hv hdc hcv⟩
  · intro h
    refine List.all_eq_true.mpr fun c hc => ?_
    have hca := mem_ofSet.mp hc
    have hv := coherent_impliedAssignment hca.2
    -- The implied assignment satisfies `c`, so `H`, so `D`.
    have hH : Predicate.allHold (impliedAssignment c) H = true := by
      rw [Predicate.allHold_eq_dnfAll]
      exact List.any_eq_true.mpr ⟨c, hca.1, all_impliedAssignment c⟩
    have hD := h _ hv hH
    rw [allHold_eq_ofSet hv] at hD
    obtain ⟨d, hd, hdv⟩ := List.any_eq_true.mp hD
    exact List.any_eq_true.mpr ⟨d, hd, impliedBy_of_all hdv⟩

instance (H D : List Predicate) : Decidable (CoherentEntails H D) :=
  decidable_of_iff _ coherentEntails_iff

/-- Two sets with the same truth under every coherent assignment. -/
def coherentEquiv (H D : List Predicate) : Bool := coherentEntails H D && coherentEntails D H

theorem coherentEquiv_iff {H D : List Predicate} :
    coherentEquiv H D = true ↔
      ∀ v, Coherent v → Predicate.allHold v H = Predicate.allHold v D := by
  rw [coherentEquiv, Bool.and_eq_true, coherentEntails_iff, coherentEntails_iff]
  constructor
  · rintro ⟨h1, h2⟩ v hv
    cases hH : Predicate.allHold v H <;> cases hD : Predicate.allHold v D
    · rfl
    · exact absurd (h2 v hv hD) (by simp [hH])
    · exact absurd (h1 v hv hH) (by simp [hD])
    · rfl
  · intro h
    exact ⟨fun v hv h' => (h v hv) ▸ h', fun v hv h' => (h v hv).symm ▸ h'⟩

/-- Two coherently equivalent sets are both empty or both not: a non-empty set fails under the
all-false assignment, which the empty set survives. -/
theorem coherentEquiv_nil_iff {H D : List Predicate} (h : coherentEquiv H D = true) :
    H = [] ↔ D = [] := by
  have hv := coherentEquiv_iff.mp h (fun _ => false) Coherent.allFalse
  rw [← Predicate.allHold_false H, ← Predicate.allHold_false D, hv]

/-! ## `not`

A refinement's `not 𝑥` is the negation of `𝑥`. `Predicate.holds` reads `not 𝑥` as an atom, as it
reads every predicate other than an `and` or an `or`, and a theory's assignment gives it the
negation of `𝑥`'s truth (`Theory.atom_not`). `Predicate.truth` interprets `and`, `or` and `not`
alike and reads every other predicate by an assignment to those atoms. `Predicate.classical` is the
assignment `holds` reads `truth` through (`Predicate.holds_classical`).

`PropEntails` quantifies over every assignment, `not 𝑥` included, so it entails in every theory and
misses the entailments that read `not` as a negation. Entailment that reads it so is decided through
normal forms over **literals**, atoms paired with the truth each takes (`Predicate.sdnf`).
-/

/-- Truth with `and`, `or` and `not` interpreted and every other predicate read by `w`. -/
def Predicate.truth (w : Predicate → Bool) : Predicate → Bool
  | .binop op a b =>
      if op = "and" then a.truth w && b.truth w
      else if op = "or" then a.truth w || b.truth w
      else w (.binop op a b)
  | .unop op a => if op = "not" then !(a.truth w) else w (.unop op a)
  | p => w p

/-- The assignment `holds` reads `truth` through: `not 𝑥` takes the negation of `𝑥`'s truth, and
every other predicate reads by `w`. -/
def Predicate.classical (w : Predicate → Bool) : Predicate → Bool
  | .unop op a => if op = "not" then !(a.truth w) else w (.unop op a)
  | p => w p

theorem Predicate.holds_classical (w : Predicate → Bool) :
    (p : Predicate) → p.holds (Predicate.classical w) = p.truth w
  | .binop op a b => by
      have ha := Predicate.holds_classical w a
      have hb := Predicate.holds_classical w b
      unfold Predicate.holds Predicate.truth
      split
      · rw [ha, hb]
      · split
        · rw [ha, hb]
        · rfl
  | .unop _ _ | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => rfl

/-- The classical assignment reads every predicate other than a `not` by `w`. -/
theorem Predicate.classical_eq (w : Predicate → Bool) {q : Predicate}
    (h : ∀ a, q ≠ .unop "not" a) : Predicate.classical w q = w q := by
  cases q with
  | unop op a =>
      by_cases hop : op = "not"
      · subst hop
        exact absurd rfl (h a)
      · simp only [Predicate.classical, if_neg hop]
  | _ => rfl

theorem Predicate.allHold_classical (w : Predicate → Bool) (ps : List Predicate) :
    Predicate.allHold (Predicate.classical w) ps = ps.all (·.truth w) := by
  simp only [Predicate.allHold]
  congr 1
  funext p
  exact Predicate.holds_classical w p

/-- An assignment giving each `not 𝑥` the negation of `𝑥`'s truth reads every predicate as `truth`
does. -/
theorem Predicate.holds_eq_truth {v : Predicate → Bool}
    (hv : ∀ x, v (.unop "not" x) = !(x.holds v)) :
    (p : Predicate) → p.holds v = p.truth v
  | .binop op a b => by
      have ha := Predicate.holds_eq_truth hv a
      have hb := Predicate.holds_eq_truth hv b
      unfold Predicate.holds Predicate.truth
      split
      · rw [ha, hb]
      · split
        · rw [ha, hb]
        · rfl
  | .unop op a => by
      have ha := Predicate.holds_eq_truth hv a
      by_cases hop : op = "not"
      · subst hop
        simp only [Predicate.truth, if_true, ← ha]
        exact hv a
      · simp only [Predicate.truth, if_neg hop]
        rfl
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => rfl

/-- The atoms `truth` reads: the operands of `and`, `or` and `not`, recursively, down to the
predicates that are none of them. -/
def Predicate.atoms : Predicate → List Predicate
  | .binop op a b => if op = "and" ∨ op = "or" then a.atoms ++ b.atoms else [.binop op a b]
  | .unop op a => if op = "not" then a.atoms else [.unop op a]
  | p => [p]

/-- `truth` reads only the atoms. -/
theorem Predicate.truth_congr {w w' : Predicate → Bool} :
    (p : Predicate) → (∀ a ∈ p.atoms, w a = w' a) → p.truth w = p.truth w'
  | .binop op a b, h => by
      by_cases hab : op = "and" ∨ op = "or"
      · have hm : ∀ x ∈ a.atoms ++ b.atoms, w x = w' x := by
          simpa only [Predicate.atoms, if_pos hab] using h
        have ha := Predicate.truth_congr a fun x hx => hm x (List.mem_append_left _ hx)
        have hb := Predicate.truth_congr b fun x hx => hm x (List.mem_append_right _ hx)
        rcases hab with rfl | rfl <;> simp [Predicate.truth, ha, hb]
      · have hand : ¬ op = "and" := fun h' => hab (.inl h')
        have hor : ¬ op = "or" := fun h' => hab (.inr h')
        simp only [Predicate.truth, if_neg hand, if_neg hor]
        exact h _ (by simp [Predicate.atoms, if_neg hab])
  | .unop op a, h => by
      by_cases hop : op = "not"
      · have ha := Predicate.truth_congr a (by simpa only [Predicate.atoms, if_pos hop] using h)
        simp only [Predicate.truth, if_pos hop, ha]
      · simp only [Predicate.truth, if_neg hop]
        exact h _ (by simp [Predicate.atoms, if_neg hop])
  | .elem, h | .var _, h | .piBound _, h | .litInt _, h | .litBool _, h | .litStr _, h
  | .litUnit, h | .proj _ _, h | .app _ _, h | .lam _, h | .boundVar _, h | .cast _ _, h =>
      h _ (List.mem_singleton_self _)

/-! ### Literals -/

/-- An atom and the truth it takes. -/
abbrev Literal := Bool × Predicate

/-- Whether `w` gives the literal's atom the literal's truth. -/
def Literal.holds (w : Predicate → Bool) (l : Literal) : Bool := w l.2 == l.1

/-- The literal with the other truth. -/
def Literal.flip (l : Literal) : Literal := (!l.1, l.2)

theorem Literal.holds_flip (w : Predicate → Bool) (l : Literal) :
    l.flip.holds w = !(l.holds w) := by
  obtain ⟨s, a⟩ := l
  simp only [Literal.flip, Literal.holds]
  cases s <;> cases w a <;> rfl

/-- The disjunctive normal form of `p` over literals where `s` is `true`, and of `not p` where it is
`false`. -/
def Predicate.sdnf : Bool → Predicate → List (List Literal)
  | s, .binop op a b =>
      if op = "and" then
        if s then conjProd (a.sdnf true) (b.sdnf true) else a.sdnf false ++ b.sdnf false
      else if op = "or" then
        if s then a.sdnf true ++ b.sdnf true else conjProd (a.sdnf false) (b.sdnf false)
      else [[(s, .binop op a b)]]
  | s, .unop op a => if op = "not" then a.sdnf (!s) else [[(s, .unop op a)]]
  | s, p => [[(s, p)]]

theorem Predicate.truth_eq_sdnf (w : Predicate → Bool) :
    (p : Predicate) → (s : Bool) →
      (p.sdnf s).any (·.all (Literal.holds w)) = (p.truth w == s)
  | .binop op a b, s => by
      have ha := Predicate.truth_eq_sdnf w a
      have hb := Predicate.truth_eq_sdnf w b
      by_cases hand : op = "and"
      · subst hand
        simp only [Predicate.sdnf, Predicate.truth, if_true]
        cases s
        · simp only [Bool.false_eq_true, if_false, List.any_append, ha, hb]
          cases a.truth w <;> cases b.truth w <;> rfl
        · simp only [if_true, any_conjProd, ha, hb]
          cases a.truth w <;> cases b.truth w <;> rfl
      · by_cases hor : op = "or"
        · subst hor
          simp only [Predicate.sdnf, Predicate.truth, if_neg hand, if_true]
          cases s
          · simp only [Bool.false_eq_true, if_false, any_conjProd, ha, hb]
            cases a.truth w <;> cases b.truth w <;> rfl
          · simp only [if_true, List.any_append, ha, hb]
            cases a.truth w <;> cases b.truth w <;> rfl
        · simp only [Predicate.sdnf, Predicate.truth, if_neg hand, if_neg hor, List.any_cons,
            List.any_nil, List.all_cons, List.all_nil, Literal.holds, Bool.and_true, Bool.or_false]
  | .unop op a, s => by
      have ha := Predicate.truth_eq_sdnf w a
      by_cases hop : op = "not"
      · subst hop
        simp only [Predicate.sdnf, Predicate.truth, if_true, ha]
        cases a.truth w <;> cases s <;> rfl
      · simp only [Predicate.sdnf, Predicate.truth, if_neg hop, List.any_cons, List.any_nil,
          List.all_cons, List.all_nil, Literal.holds, Bool.and_true, Bool.or_false]
  | .elem, _ | .var _, _ | .piBound _, _ | .litInt _, _ | .litBool _, _ | .litStr _, _
  | .litUnit, _ | .proj _ _, _ | .app _ _, _ | .lam _, _ | .boundVar _, _ | .cast _ _, _ => by
      simp only [Predicate.sdnf, Predicate.truth, List.any_cons, List.any_nil, List.all_cons,
        List.all_nil, Literal.holds, Bool.and_true, Bool.or_false]

/-- Every literal's atom is one of the predicate's atoms. -/
theorem Predicate.mem_atoms_of_sdnf :
    (p : Predicate) → (s : Bool) → ∀ c ∈ p.sdnf s, ∀ l ∈ c, l.2 ∈ p.atoms
  | .binop op a b, s, c, hc, l, hl => by
      have ha := Predicate.mem_atoms_of_sdnf a
      have hb := Predicate.mem_atoms_of_sdnf b
      by_cases hand : op = "and"
      · subst hand
        simp only [Predicate.atoms]
        simp only [Predicate.sdnf, if_true] at hc
        cases s
        · simp only [Bool.false_eq_true, if_false, List.mem_append] at hc
          rcases hc with hc | hc
          · exact List.mem_append_left _ (ha false c hc l hl)
          · exact List.mem_append_right _ (hb false c hc l hl)
        · simp only [if_true] at hc
          obtain ⟨x, hx, y, hy, rfl⟩ := mem_conjProd.mp hc
          rcases List.mem_append.mp hl with hl | hl
          · exact List.mem_append_left _ (ha true x hx l hl)
          · exact List.mem_append_right _ (hb true y hy l hl)
      · by_cases hor : op = "or"
        · subst hor
          simp only [Predicate.atoms]
          simp only [Predicate.sdnf, if_neg hand, if_true] at hc
          cases s
          · simp only [Bool.false_eq_true, if_false] at hc
            obtain ⟨x, hx, y, hy, rfl⟩ := mem_conjProd.mp hc
            rcases List.mem_append.mp hl with hl | hl
            · exact List.mem_append_left _ (ha false x hx l hl)
            · exact List.mem_append_right _ (hb false y hy l hl)
          · simp only [if_true, List.mem_append] at hc
            rcases hc with hc | hc
            · exact List.mem_append_left _ (ha true c hc l hl)
            · exact List.mem_append_right _ (hb true c hc l hl)
        · have hab : ¬ (op = "and" ∨ op = "or") := fun h => h.elim hand hor
          simp only [Predicate.sdnf, if_neg hand, if_neg hor, List.mem_singleton] at hc
          subst hc
          simp only [List.mem_singleton] at hl
          subst hl
          simp [Predicate.atoms, if_neg hab]
  | .unop op a, s, c, hc, l, hl => by
      by_cases hop : op = "not"
      · simp only [Predicate.sdnf, if_pos hop] at hc
        simp only [Predicate.atoms, if_pos hop]
        exact Predicate.mem_atoms_of_sdnf a (!s) c hc l hl
      · simp only [Predicate.sdnf, if_neg hop, List.mem_singleton] at hc
        subst hc
        simp only [List.mem_singleton] at hl
        subst hl
        simp [Predicate.atoms, if_neg hop]
  | .elem, s, c, hc, l, hl | .var _, s, c, hc, l, hl | .piBound _, s, c, hc, l, hl
  | .litInt _, s, c, hc, l, hl | .litBool _, s, c, hc, l, hl | .litStr _, s, c, hc, l, hl
  | .litUnit, s, c, hc, l, hl | .proj _ _, s, c, hc, l, hl | .app _ _, s, c, hc, l, hl
  | .lam _, s, c, hc, l, hl | .boundVar _, s, c, hc, l, hl | .cast _ _, s, c, hc, l, hl => by
      simp only [Predicate.sdnf, List.mem_singleton] at hc
      subst hc
      simp only [List.mem_singleton] at hl
      subst hl
      simp [Predicate.atoms]

/-- A set's disjunctive normal form over literals: the conjunction of its members'. -/
def sdnfAll : List Predicate → List (List Literal)
  | [] => [[]]
  | p :: ps => conjProd (p.sdnf true) (sdnfAll ps)

/-- A set's conjunctive normal form over literals: each member's clauses, the negations of the
disjuncts of its own negation. -/
def cnfAll (D : List Predicate) : List (List Literal) :=
  D.flatMap fun q => (q.sdnf false).map (·.map Literal.flip)

theorem all_truth_eq_sdnfAll (w : Predicate → Bool) :
    (ps : List Predicate) → ps.all (·.truth w) = (sdnfAll ps).any (·.all (Literal.holds w))
  | [] => rfl
  | p :: ps => by
      have ih := all_truth_eq_sdnfAll w ps
      simp only [List.all_cons, sdnfAll, any_conjProd, ← ih, Predicate.truth_eq_sdnf]
      cases p.truth w <;> rfl

theorem all_truth_eq_cnfAll (w : Predicate → Bool) (D : List Predicate) :
    D.all (·.truth w) = (cnfAll D).all (·.any (Literal.holds w)) := by
  simp only [cnfAll, List.all_flatMap, List.all_map, Function.comp_def, List.any_map,
    Literal.holds_flip]
  congr 1
  funext q
  have h := Predicate.truth_eq_sdnf w q false
  have hc : ∀ c : List Literal, (c.any fun l => !l.holds w) = !(c.all (Literal.holds w)) := by
    intro c
    induction c with
    | nil => rfl
    | cons l c ihc =>
      simp only [List.any_cons, List.all_cons, ihc]
      cases l.holds w <;> simp
  have hn : ∀ L : List (List Literal), (L.all fun c => !(c.all (Literal.holds w))) =
      !(L.any (·.all (Literal.holds w))) := by
    intro L
    induction L with
    | nil => rfl
    | cons c L ih =>
      simp only [List.all_cons, List.any_cons, ih]
      cases c.all (Literal.holds w) <;> simp
  simp only [hc]
  rw [hn, h]
  cases q.truth w <;> rfl

theorem mem_atoms_of_sdnfAll : (ps : List Predicate) → ∀ c ∈ sdnfAll ps, ∀ l ∈ c,
    l.2 ∈ ps.flatMap Predicate.atoms
  | [], c, hc, l, hl => by
      simp only [sdnfAll, List.mem_singleton] at hc
      subst hc
      cases hl
  | p :: ps, c, hc, l, hl => by
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_conjProd.mp hc
      simp only [List.flatMap_cons, List.mem_append]
      rcases List.mem_append.mp hl with hl | hl
      · exact .inl (Predicate.mem_atoms_of_sdnf p true x hx l hl)
      · exact .inr (mem_atoms_of_sdnfAll ps y hy l hl)

theorem mem_atoms_of_cnfAll (D : List Predicate) : ∀ k ∈ cnfAll D, ∀ l ∈ k,
    l.2 ∈ D.flatMap Predicate.atoms := by
  intro k hk l hl
  simp only [cnfAll, List.mem_flatMap, List.mem_map] at hk
  obtain ⟨q, hq, c, hc, rfl⟩ := hk
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  exact List.mem_flatMap.mpr ⟨q, hq, Predicate.mem_atoms_of_sdnf q false c hc l' hl'⟩

/-! ## `and` and `or` as the joins spell them -/

/-- The conjunction of a non-empty list, `and`-folded to the right. -/
def andAll : List Predicate → Predicate
  | [] => .litBool true
  | [p] => p
  | p :: ps => .binop "and" p (andAll ps)

theorem holds_andAll (v : Predicate → Bool) :
    (ps : List Predicate) → ps ≠ [] → (andAll ps).holds v = Predicate.allHold v ps
  | [], h => absurd rfl h
  | [p], _ => by simp [andAll, Predicate.allHold]
  | p :: q :: ps, _ => by
      have ih := holds_andAll v (q :: ps) (by simp)
      simp only [andAll] at ih ⊢
      rw [Predicate.holds, if_pos rfl, ih]
      simp [Predicate.allHold]

/-- The join of two refinement sets: a value of either side satisfies it. A side holding nothing
is the whole join, since it is satisfied by every value. -/
def joinSets (H D : List Predicate) : List Predicate :=
  if H = [] ∨ D = [] then [] else [.binop "or" (andAll H) (andAll D)]

theorem allHold_joinSets (v : Predicate → Bool) (H D : List Predicate) :
    Predicate.allHold v (joinSets H D) = (Predicate.allHold v H || Predicate.allHold v D) := by
  unfold joinSets
  by_cases h : H = [] ∨ D = []
  · rw [if_pos h]
    rcases h with rfl | rfl <;> simp [Predicate.allHold]
  · rw [if_neg h]
    have hH : H ≠ [] := fun hc => h (.inl hc)
    have hD : D ≠ [] := fun hc => h (.inr hc)
    simp only [Predicate.allHold, List.all_cons, List.all_nil, Bool.and_true]
    rw [Predicate.holds, if_neg (by decide), if_pos rfl]
    rw [holds_andAll v H hH, holds_andAll v D hD]
    rfl

theorem joinSets_eq_nil {H D : List Predicate} : joinSets H D = [] ↔ H = [] ∨ D = [] := by
  unfold joinSets
  by_cases h : H = [] ∨ D = []
  · simp [h]
  · simp only [h, if_false, iff_false]
    exact List.cons_ne_nil _ _

/-! ## The solver's structural check -/

/-- `compact.rs :: entails_structurally`: each disjunct of `H`'s reading implies a disjunct of
`r`'s. It decides coherent entailment of `r` (`coherentEntails`). -/
def entailsStructurally (H : List Predicate) (r : Predicate) : Bool := coherentEntails H [r]

theorem CoherentEntails_of_entailsStructurally {H : List Predicate} {r : Predicate}
    (h : entailsStructurally H r = true) : CoherentEntails H [r] :=
  coherentEntails_iff.mp h

/-- The refinements `rrefs` demands that `lrefs` supplies neither as a member nor by
`entailsStructurally`: the deficit of `constrain_refined`, which asks the solver only when it is
not empty. Refinements are closed, so no transport precedes the comparison. -/
def deficit (lrefs rrefs : List Predicate) : List Predicate :=
  rrefs.filter (fun r => !(lrefs.contains r || entailsStructurally lrefs r))

/-- Identical refinement sets have no deficit. -/
theorem deficit_self (S : List Predicate) : deficit S S = [] := by
  unfold deficit
  apply List.filter_eq_nil_iff.mpr
  intro r hm
  simp [hm]

/-- An empty deficit is coherent entailment: each demand is a member of the held set or follows
from it structurally. -/
theorem CoherentEntails_of_deficit_eq_nil {l r : List Predicate} (h : deficit l r = []) :
    CoherentEntails l r := by
  intro v hc hv
  rw [Predicate.allHold_iff] at hv ⊢
  intro p hp
  have hp' := List.filter_eq_nil_iff.mp h p hp
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true] at hp'
  rcases hp' with hm | hs
  · exact hv p (List.contains_iff_mem.mp hm)
  · have := CoherentEntails_of_entailsStructurally hs v hc ((Predicate.allHold_iff v l).mpr hv)
    simpa [Predicate.allHold] using this


/-! ## The range bound, read at an element

`compact.rs :: range_bound` keeps a widened range's refinements to the range's values with two
atoms, `__elem >= 0` and `__elem < 𝑛`. An atom comparing an `Int` element with an integer literal
by `__elem < 𝑛`, `__elem >= 𝑛` or `𝑛 > __elem` has a fixed reading: `Predicate.boundAt m` gives its
truth when the element is `m`. `lt`, `ge` and `gt` are the names `Predicate.eval` (`Term.lean`)
evaluates, and the differential oracle spells `CompareKind::Less`, `CompareKind::GreaterOrEq` and
`CompareKind::Greater` by them. `Predicate.readAt v m` reads those atoms at `m` and every other atom
by `v`. Entailment under every coherent such reading is `BoundEntails`, so `__elem < 3` entails
`__elem < 5`. `boundEntails` decides it:
the atoms of two sets compare the element with finitely many thresholds, and `candidates` lists an
element for each way an integer can fall among them.
-/

/-- The atom `__elem >= 0`, as `range_bound` spells it. -/
def geZero : Predicate := .binop "ge" .elem (.litInt 0)

/-- The atom `__elem < 𝑛`, as `range_bound` spells it. -/
def ltBound (n : Int) : Predicate := .binop "lt" .elem (.litInt n)

/-- `range_bound`: the refinements that keep an `Int` in `0..𝑛`. -/
def rangeBound (n : Nat) : List Predicate := [geZero, ltBound n]

/-- The truth of an atom comparing the element with an integer literal, when the element is `m`.
`none` for every other predicate. -/
def Predicate.boundAt (m : Int) : Predicate → Option Bool
  | .binop op .elem (.litInt n) =>
      if op = "lt" then some (decide (m < n))
      else if op = "ge" then some (decide (n ≤ m))
      else none
  | .binop op (.litInt n) .elem => if op = "gt" then some (decide (m < n)) else none
  | _ => none

/-- The literal an atom compares the element with, where `boundAt` reads it. -/
def Predicate.threshold : Predicate → Option Int
  | .binop op .elem (.litInt n) =>
      if op = "lt" ∨ op = "ge" then some n else none
  | .binop op (.litInt n) .elem => if op = "gt" then some n else none
  | _ => none

/-- The assignment that reads the bound atoms at the element `m` and every other atom by `v`. -/
def Predicate.readAt (v : Predicate → Bool) (m : Int) (a : Predicate) : Bool :=
  (a.boundAt m).getD (v a)

/-- A bound `__elem < 𝑛` reads as `𝑚 < 𝑛` at the element `𝑚`. -/
theorem Predicate.boundAt_of_elemBelow {a : Predicate} {n : Int} (h : a.elemBelow = some n)
    (m : Int) : a.boundAt m = some (decide (m < n)) := by
  match a, h with
  | .binop op x y, h =>
      dsimp only [Predicate.elemBelow] at h
      by_cases hl : op = "lt"
      · rw [if_pos hl] at h
        subst hl
        by_cases hx : x.isElem = true
        · rw [if_pos hx] at h
          obtain rfl := Predicate.eq_elem_of_isElem hx
          cases y <;> cases h <;> dsimp only [Predicate.boundAt] <;> rw [if_pos rfl]
        · rw [if_neg hx] at h
          exact nomatch h
      · rw [if_neg hl] at h
        by_cases hg : op = "gt"
        · rw [if_pos hg] at h
          subst hg
          by_cases hy : y.isElem = true
          · rw [if_pos hy] at h
            obtain rfl := Predicate.eq_elem_of_isElem hy
            cases x <;> cases h <;> dsimp only [Predicate.boundAt] <;> rw [if_pos rfl]
          · rw [if_neg hy] at h
            exact nomatch h
        · rw [if_neg hg] at h
          exact nomatch h

/-- An atom `__elem == 𝑙` has no reading at an element. -/
theorem Predicate.boundAt_of_elemEquals {a l : Predicate} (h : a.elemEquals = some l) (m : Int) :
    a.boundAt m = none := by
  match a, h with
  | .binop op x y, h =>
      have hop := Predicate.op_of_elemEquals h
      subst hop
      cases x <;> cases y <;> first
        | (dsimp only [Predicate.boundAt]; rw [if_neg (by decide), if_neg (by decide)])
        | (dsimp only [Predicate.boundAt]; rw [if_neg (by decide)])
        | rfl

/-- Reading the bounds at an element keeps an assignment coherent where its `==` atoms agree. -/
theorem coherent_readAt {v : Predicate → Bool}
    (heq : ∀ {a b l l'}, a.elemEquals = some l → b.elemEquals = some l' → v a = true →
      v b = true → l = l') (m : Int) : Coherent (Predicate.readAt v m) where
  equals hl hl' ha hb := by
    unfold Predicate.readAt at ha hb
    rw [Predicate.boundAt_of_elemEquals hl] at ha
    rw [Predicate.boundAt_of_elemEquals hl'] at hb
    exact heq hl hl' ha hb
  below {_ _ k n} hk hn hkn ha := by
    unfold Predicate.readAt at ha ⊢
    rw [Predicate.boundAt_of_elemBelow hk] at ha
    rw [Predicate.boundAt_of_elemBelow hn]
    exact decide_eq_true (Int.lt_of_lt_of_le (of_decide_eq_true ha) hkn)

theorem Coherent.readAt {v : Predicate → Bool} (hv : Coherent v) (m : Int) :
    Coherent (Predicate.readAt v m) :=
  coherent_readAt hv.equals m

/-- A coherent reading at one element is coherent at every element: the `==` atoms are the
assignment's own. -/
theorem Coherent.readAt_at {v : Predicate → Bool} {m : Int} (h : Coherent (Predicate.readAt v m))
    (c : Int) : Coherent (Predicate.readAt v c) :=
  coherent_readAt (fun hl hl' ha hb => h.equals hl hl'
    (by unfold Predicate.readAt; rw [Predicate.boundAt_of_elemEquals hl]; exact ha)
    (by unfold Predicate.readAt; rw [Predicate.boundAt_of_elemEquals hl']; exact hb)) c

theorem Predicate.readAt_readAt (v : Predicate → Bool) (m : Int) :
    Predicate.readAt (Predicate.readAt v m) m = Predicate.readAt v m := by
  funext a
  unfold Predicate.readAt
  cases a.boundAt m <;> rfl

theorem Predicate.boundAt_geZero (m : Int) : geZero.boundAt m = some (decide (0 ≤ m)) := rfl

theorem Predicate.boundAt_ltBound (m n : Int) : (ltBound n).boundAt m = some (decide (m < n)) :=
  rfl

/-- Where the element is `m`, `rangeBound n` holds exactly when `0 ≤ m < n`. -/
theorem allHold_rangeBound (v : Predicate → Bool) (m : Int) (n : Nat) :
    Predicate.allHold (Predicate.readAt v m) (rangeBound n) = (decide (0 ≤ m) && decide (m < n))
    := by
  -- The operator names are compared by `decide`: `simp`'s string-literal simproc reaches for
  -- `Classical.choice`, which the merge laws stay free of (`Axioms.lean`).
  have hge : Predicate.holds (Predicate.readAt v m) geZero = decide (0 ≤ m) := by
    dsimp only [Predicate.holds, Predicate.readAt, Predicate.boundAt, geZero]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    rfl
  have hlt : Predicate.holds (Predicate.readAt v m) (ltBound n) = decide (m < n) := by
    dsimp only [Predicate.holds, Predicate.readAt, Predicate.boundAt, ltBound]
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    rfl
  simp only [rangeBound, Predicate.allHold, List.all_cons, List.all_nil, Bool.and_true, hge, hlt]

/-- Two elements on the same side of an atom's threshold read it alike. -/
theorem Predicate.boundAt_congr {m c : Int} (a : Predicate)
    (h : ∀ t, a.threshold = some t → (m < t ↔ c < t)) : a.boundAt m = a.boundAt c := by
  match a with
  | .binop op .elem (.litInt n) =>
      have hn : op = "lt" ∨ op = "ge" → (m < n ↔ c < n) := fun ho => h n (by
        dsimp only [Predicate.threshold]
        rw [if_pos ho])
      dsimp only [Predicate.boundAt]
      by_cases hl : op = "lt"
      · rw [if_pos hl, if_pos hl, decide_eq_decide.mpr (hn (.inl hl))]
      · rw [if_neg hl, if_neg hl]
        by_cases hg : op = "ge"
        · have hmn := hn (.inr hg)
          rw [if_pos hg, if_pos hg, decide_eq_decide.mpr
            ⟨fun h => Int.not_lt.mp fun h' => Int.not_lt.mpr h (hmn.mpr h'),
              fun h => Int.not_lt.mp fun h' => Int.not_lt.mpr h (hmn.mp h')⟩]
        · rw [if_neg hg, if_neg hg]
  | .binop _ .elem (.elem) | .binop _ .elem (.var _) | .binop _ .elem (.piBound _)
  | .binop _ .elem (.litBool _) | .binop _ .elem (.litStr _) | .binop _ .elem .litUnit
  | .binop _ .elem (.unop _ _) | .binop _ .elem (.binop _ _ _) | .binop _ .elem (.proj _ _)
  | .binop _ .elem (.app _ _) | .binop _ .elem (.lam _) | .binop _ .elem (.boundVar _)
  | .binop _ .elem (.cast _ _) => rfl
  | .binop op (.litInt n) .elem =>
      have hn : op = "gt" → (m < n ↔ c < n) := fun ho => h n (by
        dsimp only [Predicate.threshold]
        rw [if_pos ho])
      dsimp only [Predicate.boundAt]
      by_cases hg : op = "gt"
      · rw [if_pos hg, if_pos hg, decide_eq_decide.mpr (hn hg)]
      · rw [if_neg hg, if_neg hg]
  | .binop _ (.litInt _) (.var _) | .binop _ (.litInt _) (.piBound _)
  | .binop _ (.litInt _) (.litInt _) | .binop _ (.litInt _) (.litBool _)
  | .binop _ (.litInt _) (.litStr _) | .binop _ (.litInt _) .litUnit
  | .binop _ (.litInt _) (.unop _ _) | .binop _ (.litInt _) (.binop _ _ _)
  | .binop _ (.litInt _) (.proj _ _) | .binop _ (.litInt _) (.app _ _)
  | .binop _ (.litInt _) (.lam _) | .binop _ (.litInt _) (.boundVar _)
  | .binop _ (.litInt _) (.cast _ _) => rfl
  | .binop _ (.var _) _ | .binop _ (.piBound _) _
  | .binop _ (.litBool _) _ | .binop _ (.litStr _) _ | .binop _ .litUnit _
  | .binop _ (.unop _ _) _ | .binop _ (.binop _ _ _) _ | .binop _ (.proj _ _) _
  | .binop _ (.app _ _) _ | .binop _ (.lam _) _ | .binop _ (.boundVar _) _
  | .binop _ (.cast _ _) _ => rfl
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => rfl

/-- `H` entails `D` at every element, whatever truth the atoms that are not bound atoms take where
the reading is coherent. -/
def BoundEntails (H D : List Predicate) : Prop :=
  ∀ v m, Coherent (Predicate.readAt v m) → Predicate.allHold (Predicate.readAt v m) H = true →
    Predicate.allHold (Predicate.readAt v m) D = true

theorem BoundEntails.of_prop {H D : List Predicate} (h : PropEntails H D) : BoundEntails H D :=
  fun v m _ => h (Predicate.readAt v m)

theorem BoundEntails.of_coherent {H D : List Predicate} (h : CoherentEntails H D) :
    BoundEntails H D :=
  fun v m hc => h (Predicate.readAt v m) hc

theorem BoundEntails.refl (H : List Predicate) : BoundEntails H H := fun _ _ _ h => h

theorem BoundEntails.trans {H M D : List Predicate} (h1 : BoundEntails H M)
    (h2 : BoundEntails M D) : BoundEntails H D := fun v m hc h => h2 v m hc (h1 v m hc h)

/-- An element for each way an integer can fall among the thresholds `ts`: each threshold, and
the integer just below it. -/
def candidates : List Int → List Int
  | [] => [0]
  | t :: ts => t :: (t - 1) :: candidates ts

/-- Every integer falls among the thresholds as one of the candidates does. -/
theorem exists_candidate (m : Int) :
    (ts : List Int) → ∃ c ∈ candidates ts, ∀ t ∈ ts, (m < t ↔ c < t)
  | [] => ⟨0, List.mem_singleton_self 0, fun _ ht => absurd ht List.not_mem_nil⟩
  | t' :: ts => by
      -- `omega` meets no `↔` here: on one it reaches for `Classical.choice` (`Axioms.lean`).
      obtain ⟨c, hc, hct⟩ := exists_candidate m ts
      by_cases hsame : (m < t' ↔ c < t')
      · refine ⟨c, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc), ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hsame
        · exact hct t ht
      · by_cases hm : m < t'
        · -- `c` is at or above `t'`: every threshold of `ts` above `c` is above `t' - 1`, and every
          -- one at or below `m` is below `t'`, so `t' - 1` sits where `m` does.
          have hct' : t' ≤ c := Int.not_lt.mp fun h => hsame ⟨fun _ => h, fun _ => hm⟩
          clear hsame
          refine ⟨t' - 1, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨fun _ => by omega, fun _ => hm⟩
          · refine ⟨fun hmt => ?_, fun htt => ?_⟩
            · have hcl := (hct t ht).mp hmt
              omega
            · by_cases hle : t' ≤ t
              · omega
              · omega
        · -- `c` is below `t'`, and `m` is not: `t'` sits where `m` does.
          have hct' : c < t' := by
            by_cases h : c < t'
            · exact h
            · exact absurd ⟨fun h' => absurd h' hm, fun h' => absurd h' h⟩ hsame
          clear hsame
          refine ⟨t', List.mem_cons_self .., ?_⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨fun h => absurd h hm, fun h => absurd h (Int.lt_irrefl _)⟩
          · refine ⟨fun hmt => ?_, fun htt => (hct t ht).mpr (by omega)⟩
            have := Int.not_lt.mp hm
            omega

/-- The thresholds the atoms of `H` and `D` compare the element with. -/
def thresholds (H D : List Predicate) : List Int :=
  ((dnfAll H).flatten ++ (dnfAll D).flatten).filterMap Predicate.threshold

/-- Two elements that read every atom of a set's normal form alike read the set alike. -/
theorem allHold_readAt_congr (v : Predicate → Bool) {m c : Int} (H : List Predicate)
    (h : ∀ a ∈ (dnfAll H).flatten, a.boundAt m = a.boundAt c) :
    Predicate.allHold (Predicate.readAt v m) H = Predicate.allHold (Predicate.readAt v c) H := by
  rw [Predicate.allHold_eq_dnfAll, Predicate.allHold_eq_dnfAll]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨conj, hconj, hall⟩
    refine ⟨conj, hconj, fun a ha => ?_⟩
    have := hall a ha
    simpa [Predicate.readAt, h a (List.mem_flatten.mpr ⟨conj, hconj, ha⟩)] using this
  · rintro ⟨conj, hconj, hall⟩
    refine ⟨conj, hconj, fun a ha => ?_⟩
    have := hall a ha
    simpa [Predicate.readAt, h a (List.mem_flatten.mpr ⟨conj, hconj, ha⟩)] using this

/-- Entailment at the element `c`: each disjunct of `H`'s reading whose bound atoms hold at `c`
contains the other atoms of a disjunct of `D` whose bound atoms hold at `c`. -/
def entailsAt (c : Int) (H D : List Predicate) : Bool :=
  (ofSet H).all fun h =>
    !(h.all fun a => (a.boundAt c).getD true) ||
      (dnfAll D).any fun d => d.all fun a => (a.boundAt c).getD (h.contains a)

theorem entailsAt_iff {c : Int} {H D : List Predicate} :
    entailsAt c H D = true ↔ ∀ v, Coherent (Predicate.readAt v c) →
      Predicate.allHold (Predicate.readAt v c) H = true →
      Predicate.allHold (Predicate.readAt v c) D = true := by
  constructor
  · intro h v hcoh hv
    rw [allHold_eq_ofSet hcoh] at hv
    rw [Predicate.allHold_eq_dnfAll]
    obtain ⟨conj, hconj, hcv⟩ := List.any_eq_true.mp hv
    have hb : (conj.all fun a => (a.boundAt c).getD true) = true := by
      refine List.all_eq_true.mpr fun a ha => ?_
      have := List.all_eq_true.mp hcv a ha
      simp only [Predicate.readAt] at this
      cases hba : a.boundAt c with
      | none => rfl
      | some b => simpa [hba] using this
    have hd := List.all_eq_true.mp h conj hconj
    simp only [hb, Bool.not_true, Bool.false_or] at hd
    obtain ⟨d, hd, hdc⟩ := List.any_eq_true.mp hd
    refine List.any_eq_true.mpr ⟨d, hd, List.all_eq_true.mpr fun a ha => ?_⟩
    have had := List.all_eq_true.mp hdc a ha
    simp only [Predicate.readAt]
    cases hba : a.boundAt c with
    | none =>
        simp only [hba, Option.getD_none] at had ⊢
        have hmem := List.contains_iff_mem.mp had
        have := List.all_eq_true.mp hcv a hmem
        simpa [Predicate.readAt, hba] using this
    | some b => simpa [hba] using had
  · intro h
    refine List.all_eq_true.mpr fun conj hconj => ?_
    cases hb : (conj.all fun a => (a.boundAt c).getD true)
    · rfl
    · simp only [Bool.not_true, Bool.false_or]
      -- The reading making exactly `conj`'s atoms true satisfies `H`, so it satisfies `D`. It is
      -- coherent: its `==` atoms are `conj`'s, which agree.
      have hcoh : Coherent (Predicate.readAt (fun a => conj.contains a) c) :=
        coherent_readAt (fun hl hl' ha hb => pinsAgree_iff.mp (mem_ofSet.mp hconj).2 _
          (List.contains_iff_mem.mp ha) _ (List.contains_iff_mem.mp hb) _ _ hl hl') c
      have hv : Predicate.allHold (Predicate.readAt (fun a => conj.contains a) c) H = true := by
        rw [Predicate.allHold_eq_dnfAll]
        refine List.any_eq_true.mpr ⟨conj, (mem_ofSet.mp hconj).1,
          List.all_eq_true.mpr fun a ha => ?_⟩
        have := List.all_eq_true.mp hb a ha
        simp only [Predicate.readAt]
        cases hba : a.boundAt c with
        | none => simpa using List.contains_iff_mem.mpr ha
        | some b => simpa [hba] using this
      have hD := h _ hcoh hv
      rw [Predicate.allHold_eq_dnfAll] at hD
      obtain ⟨d, hd, hdv⟩ := List.any_eq_true.mp hD
      refine List.any_eq_true.mpr ⟨d, hd, List.all_eq_true.mpr fun a ha => ?_⟩
      have := List.all_eq_true.mp hdv a ha
      simpa [Predicate.readAt] using this

/-- Decide `BoundEntails`: entailment at each candidate element of the two sets' thresholds. -/
def boundEntails (H D : List Predicate) : Bool :=
  (candidates (thresholds H D)).all fun c => entailsAt c H D

theorem boundEntails_iff {H D : List Predicate} : boundEntails H D = true ↔ BoundEntails H D := by
  constructor
  · intro h v m hcoh hH
    obtain ⟨c, hc, hct⟩ := exists_candidate m (thresholds H D)
    have hagree : ∀ X, (∀ a ∈ (dnfAll X).flatten, a ∈ (dnfAll H).flatten ++ (dnfAll D).flatten) →
        ∀ a ∈ (dnfAll X).flatten, a.boundAt m = a.boundAt c := by
      intro X hX a ha
      refine Predicate.boundAt_congr a fun t ht => hct t ?_
      exact List.mem_filterMap.mpr ⟨a, hX a ha, ht⟩
    have hHc := allHold_readAt_congr v H
      (hagree H fun a ha => List.mem_append_left _ ha)
    have hDc := allHold_readAt_congr v D
      (hagree D fun a ha => List.mem_append_right _ ha)
    rw [hDc]
    rw [hHc] at hH
    exact entailsAt_iff.mp (List.all_eq_true.mp h c hc) v (hcoh.readAt_at c) hH
  · intro h
    exact List.all_eq_true.mpr fun c _ => entailsAt_iff.mpr fun v hcoh => h v c hcoh

instance (H D : List Predicate) : Decidable (BoundEntails H D) :=
  decidable_of_iff _ boundEntails_iff

/-- Two sets with the same truth at every element under every coherent reading. -/
def boundEquiv (H D : List Predicate) : Bool := boundEntails H D && boundEntails D H

theorem boundEquiv_iff {H D : List Predicate} :
    boundEquiv H D = true ↔
      ∀ v m, Coherent (Predicate.readAt v m) → Predicate.allHold (Predicate.readAt v m) H =
        Predicate.allHold (Predicate.readAt v m) D := by
  rw [boundEquiv, Bool.and_eq_true, boundEntails_iff, boundEntails_iff]
  constructor
  · rintro ⟨h1, h2⟩ v m hc
    cases hH : Predicate.allHold (Predicate.readAt v m) H <;>
      cases hD : Predicate.allHold (Predicate.readAt v m) D
    · rfl
    · exact absurd (h2 v m hc hD) (by simp [hH])
    · exact absurd (h1 v m hc hH) (by simp [hD])
    · rfl
  · intro h
    exact ⟨fun v m hc hv => (h v m hc) ▸ hv, fun v m hc hv => (h v m hc).symm ▸ hv⟩


/-! ## Reading a value through its positions and fields

A refinement on a product reads the product's positions and fields with `proj`, so one predicate can
relate several of them. A predicate about the value at a path `π` reads as one about the root by
`Predicate.lift π`, which makes its element the root's value at `π`. A predicate reads an enclosing
function's binder the same way, from the binder's root (`Loc`). At a point that gives the value at
each location an integer, a comparison of the value at a location with an integer literal has a
fixed truth (`Predicate.boundIn`), as `boundAt` gives one at the element. `LocBoundEntails` is
entailment under every such reading coherent at every location (`LocCoherent`). `locBoundEntails`
decides it with `candidates` at each location the comparisons read, and `entailsIn` decides each
reading.
-/

/-- A position in a value: the tuple positions and record fields read from the root, outermost
first. -/
abbrev Path := List FieldKey

/-- The root's value at `π`: `__elem.𝑘₁.𝑘₂…`. -/
def Predicate.atPath (π : Path) : Predicate := π.foldl .proj .elem

theorem Predicate.atPath_nil : Predicate.atPath [] = .elem := rfl

theorem Predicate.atPath_append (π : Path) (k : FieldKey) :
    Predicate.atPath (π ++ [k]) = .proj (Predicate.atPath π) k := by
  simp [Predicate.atPath, List.foldl_append]

/-- The path at which a predicate reads the root, where it reads only that. -/
def Predicate.asPath : Predicate → Option Path
  | .elem => some []
  | .proj a k => a.asPath.map (· ++ [k])
  | _ => none

theorem Predicate.asPath_foldl (e : Predicate) (σ : Path) (he : e.asPath = some σ) :
    (π : Path) → (π.foldl .proj e).asPath = some (σ ++ π)
  | [] => by simpa using he
  | k :: π => by
      have := Predicate.asPath_foldl (.proj e k) (σ ++ [k]) (by simp [Predicate.asPath, he]) π
      simpa using this

theorem Predicate.asPath_atPath (π : Path) : (Predicate.atPath π).asPath = some π := by
  simpa [Predicate.atPath] using Predicate.asPath_foldl .elem [] rfl π

/-- A projection chain reads as an atom. -/
theorem Predicate.holds_foldl_proj (v : Predicate → Bool) (a : Predicate) (k : FieldKey) :
    (π : Path) → (π.foldl Predicate.proj (.proj a k)).holds v =
      v (π.foldl Predicate.proj (.proj a k))
  | [] => rfl
  | k' :: π => Predicate.holds_foldl_proj v (.proj a k) k' π

theorem Predicate.holds_atPath (v : Predicate → Bool) :
    (π : Path) → (Predicate.atPath π).holds v = v (Predicate.atPath π)
  | [] => rfl
  | k :: π => Predicate.holds_foldl_proj v .elem k π

theorem Predicate.eq_atPath_of_asPath : {q : Predicate} → {π : Path} → q.asPath = some π →
    q = Predicate.atPath π
  | .elem, π, h => by
      simp only [Predicate.asPath, Option.some.injEq] at h
      subst h
      rfl
  | .proj a k, π, h => by
      simp only [Predicate.asPath, Option.map_eq_some_iff] at h
      obtain ⟨σ, hσ, rfl⟩ := h
      rw [Predicate.atPath_append, ← Predicate.eq_atPath_of_asPath hσ]
  | .var _, _, h | .piBound _, _, h | .litInt _, _, h | .litBool _, _, h | .litStr _, _, h
  | .litUnit, _, h | .unop _ _, _, h | .binop _ _ _, _, h | .app _ _, _, h | .lam _, _, h
  | .boundVar _, _, h | .cast _ _, _, h => by simp [Predicate.asPath] at h

/-- `q`, a predicate about the value at `π`, read at the root: its element reads the root at `π`.
A cast's target refinements read their own element and are kept as they are. -/
def Predicate.lift (π : Path) : Predicate → Predicate
  | .elem => .atPath π
  | .unop op a => .unop op (a.lift π)
  | .binop op a b => .binop op (a.lift π) (b.lift π)
  | .proj a k => .proj (a.lift π) k
  | .app f a => .app (f.lift π) (a.lift π)
  | .lam b => .lam (b.lift π)
  | .cast v rs => .cast (v.lift π) rs
  | .var x => .var x
  | .piBound k => .piBound k
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .litStr s => .litStr s
  | .litUnit => .litUnit
  | .boundVar k => .boundVar k

theorem Predicate.lift_nil : (q : Predicate) → q.lift [] = q
  | .elem => rfl
  | .unop op a => by simp [Predicate.lift, Predicate.lift_nil a]
  | .binop op a b => by simp [Predicate.lift, Predicate.lift_nil a, Predicate.lift_nil b]
  | .proj a k => by simp [Predicate.lift, Predicate.lift_nil a]
  | .app f a => by simp [Predicate.lift, Predicate.lift_nil f, Predicate.lift_nil a]
  | .lam b => by simp [Predicate.lift, Predicate.lift_nil b]
  | .cast v rs => by simp [Predicate.lift, Predicate.lift_nil v]
  | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Predicate.lift_foldl (π : Path) (e : Predicate) :
    (σ : Path) → (σ.foldl .proj e).lift π = σ.foldl .proj (e.lift π)
  | [] => rfl
  | k :: σ => by
      have := Predicate.lift_foldl π (.proj e k) σ
      simpa [Predicate.lift] using this

theorem Predicate.lift_atPath (π σ : Path) :
    (Predicate.atPath σ).lift π = Predicate.atPath (π ++ σ) := by
  simp [Predicate.atPath, Predicate.lift_foldl, Predicate.lift, List.foldl_append]

/-- Lifting twice is lifting along the joined path. -/
theorem Predicate.lift_lift (π σ : Path) :
    (q : Predicate) → (q.lift σ).lift π = q.lift (π ++ σ)
  | .elem => Predicate.lift_atPath π σ
  | .unop op a => by simp [Predicate.lift, Predicate.lift_lift π σ a]
  | .binop op a b => by
      simp [Predicate.lift, Predicate.lift_lift π σ a, Predicate.lift_lift π σ b]
  | .proj a k => by simp [Predicate.lift, Predicate.lift_lift π σ a]
  | .app f a => by simp [Predicate.lift, Predicate.lift_lift π σ f, Predicate.lift_lift π σ a]
  | .lam b => by simp [Predicate.lift, Predicate.lift_lift π σ b]
  | .cast v rs => by simp [Predicate.lift, Predicate.lift_lift π σ v]
  | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

/-- Lifting re-roots a path. -/
theorem Predicate.asPath_lift (π : Path) : (q : Predicate) →
    (q.lift π).asPath = q.asPath.map (π ++ ·)
  | .elem => by simp [Predicate.lift, Predicate.asPath, Predicate.asPath_atPath]
  | .proj a k => by
      simp only [Predicate.lift, Predicate.asPath, Predicate.asPath_lift π a, Option.map_map]
      congr 1
      funext σ
      simp
  | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .binop _ _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => by
      simp [Predicate.lift, Predicate.asPath]

/-- A lifted predicate holds as the predicate does, each atom read lifted: `lift` keeps `and` and
`or` and maps every atom to an atom. -/
theorem Predicate.holds_lift (v : Predicate → Bool) (π : Path) :
    (q : Predicate) → (q.lift π).holds v = q.holds (fun a => v (a.lift π))
  | .binop op a b => by
      have ha := Predicate.holds_lift v π a
      have hb := Predicate.holds_lift v π b
      by_cases hand : op = "and"
      · subst hand
        simp only [Predicate.lift, Predicate.holds, ha, hb]
      · by_cases hor : op = "or"
        · subst hor
          simp only [Predicate.lift, Predicate.holds, if_neg hand, ha, hb]
        · simp only [Predicate.lift, Predicate.holds, if_neg hand, if_neg hor]
  | .elem => by
      simp only [Predicate.lift]
      exact Predicate.holds_atPath v π
  | .unop _ _ | .proj _ _ | .app _ _ | .lam _ | .cast _ _ | .var _ | .piBound _ | .litInt _
  | .litBool _ | .litStr _ | .litUnit | .boundVar _ => by
      simp only [Predicate.lift, Predicate.holds]

theorem Predicate.allHold_lift (v : Predicate → Bool) (π : Path) (qs : List Predicate) :
    Predicate.allHold v (qs.map (·.lift π)) = Predicate.allHold (fun a => v (a.lift π)) qs := by
  simp [Predicate.allHold, List.all_map, Function.comp_def, Predicate.holds_lift]

/-! ### Binders

A refinement reads the value of an enclosing function's binder by its index, `piBound 𝑘`, and reads
that value's positions and fields with `proj` as it reads the element's. A comparison therefore
reads a **location**: a root, which is the element or a binder, and a path from it.

A binder's domain is written in the binder's own frame, where its element is the binder's value. In
the frame the binder scopes, that value is `piBound 0` and every binder outside it is one further
out (`Predicate.atBinder`).
-/

/-- A root and a path from it. Root 0 is the element, and root `𝑘 + 1` is the binder `piBound 𝑘`. -/
abbrev Loc := Nat × Path

/-- The predicate reading a root: the element, or a binder. -/
def Predicate.root : Nat → Predicate
  | 0 => .elem
  | k + 1 => .piBound k

/-- The value at a location: `𝑟.𝑘₁.𝑘₂…` for the root `𝑟`. -/
def Predicate.atLoc (l : Loc) : Predicate := l.2.foldl .proj (Predicate.root l.1)

/-- The location at which a predicate reads a root, where it reads only that. -/
def Predicate.asLoc : Predicate → Option Loc
  | .elem => some (0, [])
  | .piBound k => some (k + 1, [])
  | .proj a k => a.asLoc.map fun l => (l.1, l.2 ++ [k])
  | _ => none

theorem Predicate.asLoc_foldl (e : Predicate) (l : Loc) (he : e.asLoc = some l) :
    (π : Path) → (π.foldl .proj e).asLoc = some (l.1, l.2 ++ π)
  | [] => by simpa using he
  | k :: π => by
      have := Predicate.asLoc_foldl (.proj e k) (l.1, l.2 ++ [k])
        (by simp [Predicate.asLoc, he]) π
      simpa using this

theorem Predicate.asLoc_root : (r : Nat) → (Predicate.root r).asLoc = some (r, [])
  | 0 => rfl
  | _ + 1 => rfl

theorem Predicate.asLoc_atLoc (l : Loc) : (Predicate.atLoc l).asLoc = some l := by
  simpa [Predicate.atLoc] using Predicate.asLoc_foldl _ (l.1, []) (Predicate.asLoc_root l.1) l.2

theorem Predicate.asLoc_atPath (π : Path) : (Predicate.atPath π).asLoc = some (0, π) :=
  Predicate.asLoc_atLoc (0, π)

theorem Predicate.eq_atLoc_of_asLoc : {q : Predicate} → {l : Loc} → q.asLoc = some l →
    q = Predicate.atLoc l
  | .elem, l, h => by
      simp only [Predicate.asLoc, Option.some.injEq] at h
      subst h
      rfl
  | .piBound k, l, h => by
      simp only [Predicate.asLoc, Option.some.injEq] at h
      subst h
      rfl
  | .proj a k, l, h => by
      simp only [Predicate.asLoc, Option.map_eq_some_iff] at h
      obtain ⟨l', hl', rfl⟩ := h
      rw [Predicate.eq_atLoc_of_asLoc hl']
      simp [Predicate.atLoc, List.foldl_append]
  | .var _, _, h | .litInt _, _, h | .litBool _, _, h | .litStr _, _, h
  | .litUnit, _, h | .unop _ _, _, h | .binop _ _ _, _, h | .app _ _, _, h | .lam _, _, h
  | .boundVar _, _, h | .cast _ _, _, h => by simp [Predicate.asLoc] at h

mutual

/-- `q` read inside one more binder: each binder reference is one further out. -/
def Predicate.weaken : Predicate → Predicate
  | .piBound k => .piBound (k + 1)
  | .unop op a => .unop op a.weaken
  | .binop op a b => .binop op a.weaken b.weaken
  | .proj a k => .proj a.weaken k
  | .app f a => .app f.weaken a.weaken
  | .lam b => .lam b.weaken
  | .cast v rs => .cast v.weaken (Predicate.weakenSeq rs)
  | .elem => .elem
  | .var x => .var x
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .litStr s => .litStr s
  | .litUnit => .litUnit
  | .boundVar k => .boundVar k

/-- Each of `qs` read inside one more binder. -/
def Predicate.weakenSeq : List Predicate → List Predicate
  | [] => []
  | q :: qs => q.weaken :: Predicate.weakenSeq qs

end

/-- `q` read inside `𝑘` more binders. -/
def Predicate.weakenBy : Nat → Predicate → Predicate
  | 0, q => q
  | k + 1, q => Predicate.weakenBy k q.weaken

/-- `q`, read where a product is, read at its part at `𝑘`: a tuple's position `𝑖` sits inside `𝑖`
more binders, one for each earlier position, and a field inside none. -/
def Predicate.weakenAt : FieldKey → Predicate → Predicate
  | .idx i, q => q.weakenBy i
  | .name _, q => q

/-- `q`, a predicate about a binder's value read in the binder's own frame, read in the frame the
binder scopes: its element is `piBound 0`, and each binder outside it is one further out. A cast's
target refinements read their own element, so only their binder references move. -/
def Predicate.atBinder : Predicate → Predicate
  | .elem => .piBound 0
  | .piBound k => .piBound (k + 1)
  | .unop op a => .unop op a.atBinder
  | .binop op a b => .binop op a.atBinder b.atBinder
  | .proj a k => .proj a.atBinder k
  | .app f a => .app f.atBinder a.atBinder
  | .lam b => .lam b.atBinder
  | .cast v rs => .cast v.atBinder (Predicate.weakenSeq rs)
  | .var x => .var x
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .litStr s => .litStr s
  | .litUnit => .litUnit
  | .boundVar k => .boundVar k

/-- `q` read `𝑟` binders out: at the binder `piBound (𝑟 - 1)`, and as it is where `𝑟` is 0. -/
def Predicate.atBinders : Nat → Predicate → Predicate
  | 0, q => q
  | r + 1, q => (Predicate.atBinders r q).atBinder

/-- A predicate read at a binder holds as the predicate does, each atom read at the binder:
`atBinder` keeps `and` and `or` and maps every atom to an atom. -/
theorem Predicate.holds_atBinder (v : Predicate → Bool) :
    (q : Predicate) → q.atBinder.holds v = q.holds (fun a => v a.atBinder)
  | .binop op a b => by
      have ha := Predicate.holds_atBinder v a
      have hb := Predicate.holds_atBinder v b
      by_cases hand : op = "and"
      · subst hand
        simp only [Predicate.atBinder, Predicate.holds, ha, hb]
      · by_cases hor : op = "or"
        · subst hor
          simp only [Predicate.atBinder, Predicate.holds, if_neg hand, ha, hb]
        · simp only [Predicate.atBinder, Predicate.holds, if_neg hand, if_neg hor]
  | .elem | .unop _ _ | .proj _ _ | .app _ _ | .lam _ | .cast _ _ | .var _ | .piBound _
  | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => by
      simp only [Predicate.atBinder, Predicate.holds]

theorem Predicate.truth_atBinder (w : Predicate → Bool) :
    (q : Predicate) → q.atBinder.truth w = q.truth (fun a => w a.atBinder)
  | .binop op a b => by
      have ha := Predicate.truth_atBinder w a
      have hb := Predicate.truth_atBinder w b
      simp only [Predicate.atBinder, Predicate.truth, ha, hb]
  | .unop op a => by
      have ha := Predicate.truth_atBinder w a
      simp only [Predicate.atBinder, Predicate.truth, ha]
  | .elem | .proj _ _ | .app _ _ | .lam _ | .cast _ _ | .var _ | .piBound _
  | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => by
      simp only [Predicate.atBinder, Predicate.truth]

/-- The classical assignment read at a binder is the classical assignment of the reading at the
binder. -/
theorem Predicate.classical_atBinder (w : Predicate → Bool) (q : Predicate) :
    Predicate.classical w q.atBinder = Predicate.classical (fun a => w a.atBinder) q := by
  cases q with
  | unop op a => simp only [Predicate.atBinder, Predicate.classical, Predicate.truth_atBinder]
  | _ => rfl

theorem Predicate.allHold_atBinder (v : Predicate → Bool) (qs : List Predicate) :
    Predicate.allHold v (qs.map Predicate.atBinder) =
      Predicate.allHold (fun a => v a.atBinder) qs := by
  simp [Predicate.allHold, List.all_map, Function.comp_def, Predicate.holds_atBinder]

theorem Predicate.asLoc_atBinder :
    (q : Predicate) → q.atBinder.asLoc = q.asLoc.map fun l => (l.1 + 1, l.2)
  | .elem | .piBound _ => rfl
  | .proj a k => by
      simp only [Predicate.atBinder, Predicate.asLoc, Predicate.asLoc_atBinder a, Option.map_map]
      rfl
  | .unop _ _ | .binop _ _ _ | .app _ _ | .lam _ | .cast _ _ | .var _ | .litInt _ | .litBool _
  | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Predicate.atBinder_atLoc (l : Loc) :
    (Predicate.atLoc l).atBinder = Predicate.atLoc (l.1 + 1, l.2) := by
  obtain ⟨r, π⟩ := l
  have hfold : ∀ (e : Predicate) (π : Path),
      (π.foldl .proj e).atBinder = π.foldl .proj e.atBinder := by
    intro e π
    induction π generalizing e with
    | nil => rfl
    | cons k π ih => exact ih (.proj e k)
  simp only [Predicate.atLoc, hfold]
  cases r <;> rfl

theorem Predicate.atBinders_atLoc (l : Loc) :
    (r : Nat) → Predicate.atBinders r (Predicate.atLoc l) = Predicate.atLoc (l.1 + r, l.2)
  | 0 => rfl
  | r + 1 => by
      simp only [Predicate.atBinders, Predicate.atBinders_atLoc l r, Predicate.atBinder_atLoc]
      rfl

/-! ### Relocating binder references

`Predicate.relocate ρ` reads each binder reference `piBound 𝑗` at the location `ρ 𝑗`, and keeps the
element. A tuple's position read at the tuple's root is one relocation (`Predicate.telescopeAt`):
its earlier positions are locations of the element. An alias of the relation's context read at the
root it names is another (`Binder.resolve`, `Theory.lean`).

A cast's target refinements read their own element and the binders around the cast, so a binder that
`ρ` sends to a location of a binder is relocated there too. A binder that `ρ` sends to a location of
the element has no reading inside a target, whose element is another value: the target keeps its
reference. No type the encoder emits holds one (`formal/design.md`, "A tuple is read as a
telescope").
-/

/-- The location `ρ` reads a location at: the element's stays, and a binder's path continues from
`ρ`'s location for that binder. -/
def Loc.relocate (ρ : Nat → Loc) : Loc → Loc
  | (0, σ) => (0, σ)
  | (j + 1, σ) => ((ρ j).1, (ρ j).2 ++ σ)

mutual

/-- A cast target's predicate with its binder references relocated, where `ρ` sends them to a
binder's location. -/
def Predicate.relocateTarget (ρ : Nat → Loc) : Predicate → Predicate
  | .piBound j => if (ρ j).1 = 0 then .piBound j else Predicate.atLoc (ρ j)
  | .unop op a => .unop op (a.relocateTarget ρ)
  | .binop op a b => .binop op (a.relocateTarget ρ) (b.relocateTarget ρ)
  | .proj a k => .proj (a.relocateTarget ρ) k
  | .app f a => .app (f.relocateTarget ρ) (a.relocateTarget ρ)
  | .lam b => .lam (b.relocateTarget ρ)
  | .cast v rs => .cast (v.relocateTarget ρ) (Predicate.relocateTargetSeq ρ rs)
  | .elem => .elem
  | .var x => .var x
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .litStr s => .litStr s
  | .litUnit => .litUnit
  | .boundVar k => .boundVar k

/-- Each of a cast's target refinements with its binder references relocated. -/
def Predicate.relocateTargetSeq (ρ : Nat → Loc) : List Predicate → List Predicate
  | [] => []
  | q :: qs => q.relocateTarget ρ :: Predicate.relocateTargetSeq ρ qs

end

/-- `q` with each binder reference `piBound 𝑗` read at the location `ρ 𝑗`. -/
def Predicate.relocate (ρ : Nat → Loc) : Predicate → Predicate
  | .piBound j => Predicate.atLoc (ρ j)
  | .unop op a => .unop op (a.relocate ρ)
  | .binop op a b => .binop op (a.relocate ρ) (b.relocate ρ)
  | .proj a k => .proj (a.relocate ρ) k
  | .app f a => .app (f.relocate ρ) (a.relocate ρ)
  | .lam b => .lam (b.relocate ρ)
  | .cast v rs => .cast (v.relocate ρ) (Predicate.relocateTargetSeq ρ rs)
  | .elem => .elem
  | .var x => .var x
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .litStr s => .litStr s
  | .litUnit => .litUnit
  | .boundVar k => .boundVar k

/-- The relocation reading every binder where it is. -/
def Loc.binders : Nat → Loc := fun j => (j + 1, [])

/-- A location is the element, a binder, or a projection: never a connective. -/
theorem Predicate.atLoc_cases (l : Loc) :
    Predicate.atLoc l = .elem ∨ (∃ k, Predicate.atLoc l = .piBound k) ∨
      ∃ a k, Predicate.atLoc l = .proj a k := by
  obtain ⟨r, σ⟩ := l
  have : ∀ (σ : Path) (e : Predicate), σ.foldl .proj e = e ∨ ∃ a k, σ.foldl .proj e = .proj a k := by
    intro σ
    induction σ with
    | nil => exact fun e => .inl rfl
    | cons k σ ih =>
        intro e
        rcases ih (.proj e k) with h | h
        · exact .inr ⟨e, k, h⟩
        · exact .inr h
  rcases this σ (Predicate.root r) with h | h
  · rcases r with _ | r
    · exact .inl (by simpa [Predicate.atLoc, Predicate.root] using h)
    · exact .inr (.inl ⟨r, by simpa [Predicate.atLoc, Predicate.root] using h⟩)
  · exact .inr (.inr (by simpa [Predicate.atLoc] using h))

theorem Predicate.relocate_foldl (ρ : Nat → Loc) (e : Predicate) :
    (σ : Path) → (σ.foldl .proj e).relocate ρ = σ.foldl .proj (e.relocate ρ)
  | [] => rfl
  | k :: σ => by
      have := Predicate.relocate_foldl ρ (.proj e k) σ
      simpa [Predicate.relocate] using this

/-- A path of the element reads no binder. -/
theorem Predicate.relocate_atPath (ρ : Nat → Loc) (σ : Path) :
    (Predicate.atPath σ).relocate ρ = Predicate.atPath σ := by
  simp [Predicate.atPath, Predicate.relocate_foldl, Predicate.relocate]

/-- A location read through `ρ` is the relocated location. -/
theorem Predicate.relocate_atLoc (ρ : Nat → Loc) (l : Loc) :
    (Predicate.atLoc l).relocate ρ = Predicate.atLoc (l.relocate ρ) := by
  obtain ⟨r, σ⟩ := l
  rcases r with _ | j
  · exact Predicate.relocate_atPath ρ σ
  · simp [Predicate.atLoc, Predicate.relocate_foldl, Predicate.root, Predicate.relocate,
      Loc.relocate, List.foldl_append]

mutual

theorem Predicate.relocateTarget_binders : (q : Predicate) → q.relocateTarget Loc.binders = q
  | .piBound j => by simp [Predicate.relocateTarget, Loc.binders, Predicate.atLoc, Predicate.root]
  | .unop op a => by simp [Predicate.relocateTarget, Predicate.relocateTarget_binders a]
  | .binop op a b => by
      simp [Predicate.relocateTarget, Predicate.relocateTarget_binders a,
        Predicate.relocateTarget_binders b]
  | .proj a k => by simp [Predicate.relocateTarget, Predicate.relocateTarget_binders a]
  | .app f a => by
      simp [Predicate.relocateTarget, Predicate.relocateTarget_binders f,
        Predicate.relocateTarget_binders a]
  | .lam b => by simp [Predicate.relocateTarget, Predicate.relocateTarget_binders b]
  | .cast v rs => by
      simp [Predicate.relocateTarget, Predicate.relocateTarget_binders v,
        Predicate.relocateTargetSeq_binders rs]
  | .elem | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Predicate.relocateTargetSeq_binders :
    (qs : List Predicate) → Predicate.relocateTargetSeq Loc.binders qs = qs
  | [] => rfl
  | q :: qs => by
      simp [Predicate.relocateTargetSeq, Predicate.relocateTarget_binders q,
        Predicate.relocateTargetSeq_binders qs]

end

/-- Reading every binder where it is changes nothing. -/
theorem Predicate.relocate_binders : (q : Predicate) → q.relocate Loc.binders = q
  | .piBound j => by simp [Predicate.relocate, Loc.binders, Predicate.atLoc, Predicate.root]
  | .unop op a => by simp [Predicate.relocate, Predicate.relocate_binders a]
  | .binop op a b => by
      simp [Predicate.relocate, Predicate.relocate_binders a, Predicate.relocate_binders b]
  | .proj a k => by simp [Predicate.relocate, Predicate.relocate_binders a]
  | .app f a => by
      simp [Predicate.relocate, Predicate.relocate_binders f, Predicate.relocate_binders a]
  | .lam b => by simp [Predicate.relocate, Predicate.relocate_binders b]
  | .cast v rs => by
      simp [Predicate.relocate, Predicate.relocate_binders v, Predicate.relocateTargetSeq_binders rs]
  | .elem | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

mutual

/-- A cast target reads `ρ` only where `ρ` sends a binder to a binder's location. -/
theorem Predicate.relocateTarget_congr {ρ ρ' : Nat → Loc}
    (h : ∀ j, (ρ j).1 ≠ 0 → ρ' j = ρ j) (h0 : ∀ j, (ρ j).1 = 0 ↔ (ρ' j).1 = 0) :
    (q : Predicate) → q.relocateTarget ρ = q.relocateTarget ρ'
  | .piBound j => by
      by_cases hj : (ρ j).1 = 0
      · simp [Predicate.relocateTarget, hj, (h0 j).mp hj]
      · have hj' : ¬ (ρ' j).1 = 0 := fun h' => hj ((h0 j).mpr h')
        simp [Predicate.relocateTarget, hj, h j hj]
  | .unop op a => by simp [Predicate.relocateTarget, Predicate.relocateTarget_congr h h0 a]
  | .binop op a b => by
      simp [Predicate.relocateTarget, Predicate.relocateTarget_congr h h0 a,
        Predicate.relocateTarget_congr h h0 b]
  | .proj a k => by simp [Predicate.relocateTarget, Predicate.relocateTarget_congr h h0 a]
  | .app f a => by
      simp [Predicate.relocateTarget, Predicate.relocateTarget_congr h h0 f,
        Predicate.relocateTarget_congr h h0 a]
  | .lam b => by simp [Predicate.relocateTarget, Predicate.relocateTarget_congr h h0 b]
  | .cast v rs => by
      simp [Predicate.relocateTarget, Predicate.relocateTarget_congr h h0 v,
        Predicate.relocateTargetSeq_congr h h0 rs]
  | .elem | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Predicate.relocateTargetSeq_congr {ρ ρ' : Nat → Loc}
    (h : ∀ j, (ρ j).1 ≠ 0 → ρ' j = ρ j) (h0 : ∀ j, (ρ j).1 = 0 ↔ (ρ' j).1 = 0) :
    (qs : List Predicate) → Predicate.relocateTargetSeq ρ qs = Predicate.relocateTargetSeq ρ' qs
  | [] => rfl
  | q :: qs => by
      simp [Predicate.relocateTargetSeq, Predicate.relocateTarget_congr h h0 q,
        Predicate.relocateTargetSeq_congr h h0 qs]

end

/-- `ρ`'s locations of the element moved to `π`: what `ρ` reads, read from a value at `π`. -/
def Loc.liftAll (π : Path) (ρ : Nat → Loc) : Nat → Loc := fun j =>
  match ρ j with
  | (0, σ) => (0, π ++ σ)
  | l => l

/-- Lifting a relocated predicate is relocating the lifted predicate, `ρ`'s locations of the element
lifted with it. -/
theorem Predicate.lift_relocate (π : Path) (ρ : Nat → Loc) :
    (q : Predicate) → (q.relocate ρ).lift π = (q.lift π).relocate (Loc.liftAll π ρ)
  | .piBound j => by
      simp only [Predicate.relocate, Predicate.lift, Loc.liftAll]
      obtain ⟨r, σ⟩ := ρ j
      rcases r with _ | r
      · simp [Predicate.atLoc, Predicate.root, Predicate.lift_foldl, Predicate.lift,
          Predicate.atPath, List.foldl_append]
      · simp only [Predicate.atLoc, Predicate.root, Predicate.lift_foldl, Predicate.lift]
  | .elem => by
      simp [Predicate.relocate, Predicate.lift, Predicate.relocate_atPath]
  | .unop op a => by simp [Predicate.relocate, Predicate.lift, Predicate.lift_relocate π ρ a]
  | .binop op a b => by
      simp [Predicate.relocate, Predicate.lift, Predicate.lift_relocate π ρ a,
        Predicate.lift_relocate π ρ b]
  | .proj a k => by simp [Predicate.relocate, Predicate.lift, Predicate.lift_relocate π ρ a]
  | .app f a => by
      simp [Predicate.relocate, Predicate.lift, Predicate.lift_relocate π ρ f,
        Predicate.lift_relocate π ρ a]
  | .lam b => by simp [Predicate.relocate, Predicate.lift, Predicate.lift_relocate π ρ b]
  | .cast v rs => by
      simp only [Predicate.relocate, Predicate.lift, Predicate.lift_relocate π ρ v]
      congr 1
      refine Predicate.relocateTargetSeq_congr (fun j hj => ?_) (fun j => ?_) rs
      · simp only [Loc.liftAll]
        split
        · rename_i σ h; rw [h] at hj; exact absurd rfl hj
        · rfl
      · simp only [Loc.liftAll]
        split
        · rename_i σ h; simp [h]
        · rfl
  | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

/-- A relocated predicate holds as the predicate does, each atom read relocated: `relocate` keeps
`and` and `or` and maps every atom to an atom. -/
theorem Predicate.holds_relocate (v : Predicate → Bool) (ρ : Nat → Loc) :
    (q : Predicate) → (q.relocate ρ).holds v = q.holds (fun a => v (a.relocate ρ))
  | .binop op a b => by
      have ha := Predicate.holds_relocate v ρ a
      have hb := Predicate.holds_relocate v ρ b
      by_cases hand : op = "and"
      · subst hand
        simp only [Predicate.relocate, Predicate.holds, ha, hb]
      · by_cases hor : op = "or"
        · subst hor
          simp only [Predicate.relocate, Predicate.holds, if_neg hand, ha, hb]
        · simp only [Predicate.relocate, Predicate.holds, if_neg hand, if_neg hor]
  | .piBound j => by
      simp only [Predicate.relocate]
      rcases Predicate.atLoc_cases (ρ j) with h | ⟨k, h⟩ | ⟨a, k, h⟩ <;>
        simp [h, Predicate.holds, Predicate.relocate]
  | .elem | .unop _ _ | .proj _ _ | .app _ _ | .lam _ | .cast _ _ | .var _
  | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => by
      simp only [Predicate.relocate, Predicate.holds]

theorem Predicate.truth_relocate (w : Predicate → Bool) (ρ : Nat → Loc) :
    (q : Predicate) → (q.relocate ρ).truth w = q.truth (fun a => w (a.relocate ρ))
  | .binop op a b => by
      have ha := Predicate.truth_relocate w ρ a
      have hb := Predicate.truth_relocate w ρ b
      simp only [Predicate.relocate, Predicate.truth, ha, hb]
  | .unop op a => by
      have ha := Predicate.truth_relocate w ρ a
      simp only [Predicate.relocate, Predicate.truth, ha]
  | .piBound j => by
      simp only [Predicate.relocate]
      rcases Predicate.atLoc_cases (ρ j) with h | ⟨k, h⟩ | ⟨a, k, h⟩ <;>
        simp [h, Predicate.truth, Predicate.relocate]
  | .elem | .proj _ _ | .app _ _ | .lam _ | .cast _ _ | .var _
  | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => by
      simp only [Predicate.relocate, Predicate.truth]

/-- The classical assignment read relocated is the classical assignment of the relocated reading. -/
theorem Predicate.classical_relocate (w : Predicate → Bool) (ρ : Nat → Loc) (q : Predicate) :
    Predicate.classical w (q.relocate ρ) =
      Predicate.classical (fun a => w (a.relocate ρ)) q := by
  cases q with
  | unop op a => simp only [Predicate.relocate, Predicate.classical, Predicate.truth_relocate]
  | piBound j =>
      simp only [Predicate.relocate]
      rcases Predicate.atLoc_cases (ρ j) with h | ⟨k, h⟩ | ⟨a, k, h⟩ <;>
        simp [h, Predicate.classical, Predicate.relocate]
  | _ => rfl

theorem Predicate.allHold_relocate (v : Predicate → Bool) (ρ : Nat → Loc) (qs : List Predicate) :
    Predicate.allHold v (qs.map (·.relocate ρ)) =
      Predicate.allHold (fun a => v (a.relocate ρ)) qs := by
  simp [Predicate.allHold, List.all_map, Function.comp_def, Predicate.holds_relocate]

/-- The location a relocated predicate reads: the element's as it was, and a binder's at `ρ`'s
location for it. -/
theorem Predicate.asLoc_relocate (ρ : Nat → Loc) :
    (q : Predicate) → (q.relocate ρ).asLoc = q.asLoc.map (Loc.relocate ρ)
  | .elem => rfl
  | .piBound j => by
      simp only [Predicate.relocate, Predicate.asLoc_atLoc, Predicate.asLoc, Option.map_some,
        Loc.relocate, List.append_nil]
  | .proj a k => by
      simp only [Predicate.relocate, Predicate.asLoc, Predicate.asLoc_relocate ρ a, Option.map_map]
      congr 1
      funext l
      obtain ⟨r, σ⟩ := l
      rcases r with _ | r <;> simp [Loc.relocate]
  | .unop _ _ | .binop _ _ _ | .app _ _ | .lam _ | .cast _ _ | .var _ | .litInt _ | .litBool _
  | .litStr _ | .litUnit | .boundVar _ => rfl

/-- A location one binder further out: the same path, from the next root. -/
def Loc.outer (l : Loc) : Loc := (l.1 + 1, l.2)

/-- `ρ` read inside one more binder: the new binder `piBound 0` at its own location, and each
binder `𝑗 + 1` at `ρ 𝑗`'s location one binder further out. -/
def Loc.cons (ρ : Nat → Loc) : Nat → Loc
  | 0 => (1, [])
  | j + 1 => Loc.outer (ρ j)

/-- Whether `ρ` reads every binder at a binder's location, never at the element's. -/
def Loc.AtBinders (ρ : Nat → Loc) : Prop := ∀ j, (ρ j).1 ≠ 0

theorem Loc.atBinders_cons (ρ : Nat → Loc) : Loc.AtBinders (Loc.cons ρ)
  | 0 => by simp [Loc.cons]
  | _ + 1 => by simp [Loc.cons, Loc.outer]

theorem Loc.relocate_atBinders {ρ₁ ρ₂ : Nat → Loc} (h₁ : Loc.AtBinders ρ₁) (h₂ : Loc.AtBinders ρ₂) :
    Loc.AtBinders fun j => (ρ₁ j).relocate ρ₂ := by
  intro j
  show (Loc.relocate ρ₂ (ρ₁ j)).1 ≠ 0
  have := h₁ j
  generalize ρ₁ j = l at this ⊢
  obtain ⟨r, σ⟩ := l
  rcases r with _ | r
  · exact absurd rfl this
  · exact h₂ r

/-- A location read through `ρ` and then `ρ'` is read through `ρ` followed by `ρ'`. -/
theorem Loc.relocate_relocate (ρ₁ ρ₂ : Nat → Loc) (l : Loc) :
    (l.relocate ρ₁).relocate ρ₂ = l.relocate fun j => (ρ₁ j).relocate ρ₂ := by
  obtain ⟨r, σ⟩ := l
  rcases r with _ | j
  · rfl
  · simp only [Loc.relocate]
    obtain ⟨r', σ'⟩ := ρ₁ j
    rcases r' with _ | r' <;> simp

theorem Predicate.relocateTarget_foldl (ρ : Nat → Loc) (e : Predicate) :
    (σ : Path) → (σ.foldl .proj e).relocateTarget ρ = σ.foldl .proj (e.relocateTarget ρ)
  | [] => rfl
  | k :: σ => by
      have := Predicate.relocateTarget_foldl ρ (.proj e k) σ
      simpa [Predicate.relocateTarget] using this

mutual

/-- Where `ρ` reads every binder at a binder's location, a cast target is relocated as any
predicate is. -/
theorem Predicate.relocateTarget_of_atBinders {ρ : Nat → Loc} (h : Loc.AtBinders ρ) :
    (q : Predicate) → q.relocateTarget ρ = q.relocate ρ
  | .piBound j => by simp [Predicate.relocateTarget, Predicate.relocate, h j]
  | .unop op a => by
      simp [Predicate.relocateTarget, Predicate.relocate, Predicate.relocateTarget_of_atBinders h a]
  | .binop op a b => by
      simp [Predicate.relocateTarget, Predicate.relocate, Predicate.relocateTarget_of_atBinders h a,
        Predicate.relocateTarget_of_atBinders h b]
  | .proj a k => by
      simp [Predicate.relocateTarget, Predicate.relocate, Predicate.relocateTarget_of_atBinders h a]
  | .app f a => by
      simp [Predicate.relocateTarget, Predicate.relocate, Predicate.relocateTarget_of_atBinders h f,
        Predicate.relocateTarget_of_atBinders h a]
  | .lam b => by
      simp [Predicate.relocateTarget, Predicate.relocate, Predicate.relocateTarget_of_atBinders h b]
  | .cast v rs => by
      simp [Predicate.relocateTarget, Predicate.relocate, Predicate.relocateTarget_of_atBinders h v]
  | .elem | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Predicate.relocateTargetSeq_of_atBinders {ρ : Nat → Loc} (h : Loc.AtBinders ρ) :
    (qs : List Predicate) → Predicate.relocateTargetSeq ρ qs = qs.map (·.relocate ρ)
  | [] => rfl
  | q :: qs => by
      simp [Predicate.relocateTargetSeq, Predicate.relocateTarget_of_atBinders h q,
        Predicate.relocateTargetSeq_of_atBinders h qs]

end

mutual

/-- Relocating twice is relocating once, through the first relocation and then the second, where
both read every binder at a binder's location. -/
theorem Predicate.relocate_relocate {ρ₁ ρ₂ : Nat → Loc} (h₁ : Loc.AtBinders ρ₁)
    (h₂ : Loc.AtBinders ρ₂) :
    (q : Predicate) → (q.relocate ρ₁).relocate ρ₂ = q.relocate fun j => (ρ₁ j).relocate ρ₂
  | .piBound j => by simp only [Predicate.relocate, Predicate.relocate_atLoc]
  | .unop op a => by simp [Predicate.relocate, Predicate.relocate_relocate h₁ h₂ a]
  | .binop op a b => by
      simp [Predicate.relocate, Predicate.relocate_relocate h₁ h₂ a,
        Predicate.relocate_relocate h₁ h₂ b]
  | .proj a k => by simp [Predicate.relocate, Predicate.relocate_relocate h₁ h₂ a]
  | .app f a => by
      simp [Predicate.relocate, Predicate.relocate_relocate h₁ h₂ f,
        Predicate.relocate_relocate h₁ h₂ a]
  | .lam b => by simp [Predicate.relocate, Predicate.relocate_relocate h₁ h₂ b]
  | .cast v rs => by
      simp only [Predicate.relocate, Predicate.relocate_relocate h₁ h₂ v,
        Predicate.relocateTargetSeq_of_atBinders h₁, Predicate.relocateTargetSeq_of_atBinders h₂,
        Predicate.relocateTargetSeq_of_atBinders (Loc.relocate_atBinders h₁ h₂),
        Predicate.relocate_relocateSeq h₁ h₂ rs]
  | .elem | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Predicate.relocate_relocateSeq {ρ₁ ρ₂ : Nat → Loc} (h₁ : Loc.AtBinders ρ₁)
    (h₂ : Loc.AtBinders ρ₂) :
    (qs : List Predicate) → (qs.map (·.relocate ρ₁)).map (·.relocate ρ₂) =
      qs.map (·.relocate fun j => (ρ₁ j).relocate ρ₂)
  | [] => rfl
  | q :: qs => by
      simp only [List.map_cons, Predicate.relocate_relocate h₁ h₂ q,
        Predicate.relocate_relocateSeq h₁ h₂ qs]

end

theorem Predicate.weaken_foldl (e : Predicate) :
    (σ : Path) → (σ.foldl .proj e).weaken = σ.foldl .proj e.weaken
  | [] => rfl
  | k :: σ => by
      have := Predicate.weaken_foldl (.proj e k) σ
      simpa [Predicate.weaken] using this

/-- A location of a binder read inside one more binder is the location one binder further out. -/
theorem Predicate.weaken_atLoc {l : Loc} (h : l.1 ≠ 0) :
    (Predicate.atLoc l).weaken = Predicate.atLoc l.outer := by
  obtain ⟨r, σ⟩ := l
  rcases r with _ | r
  · exact absurd rfl h
  · simp [Predicate.atLoc, Predicate.weaken_foldl, Predicate.root, Predicate.weaken, Loc.outer]

mutual

/-- Weakening commutes with a relocation reading every binder at a binder's location. -/
theorem Predicate.weaken_relocate {ρ : Nat → Loc} (h : Loc.AtBinders ρ) :
    (q : Predicate) → q.weaken.relocate (Loc.cons ρ) = (q.relocate ρ).weaken
  | .piBound j => by
      simp only [Predicate.weaken, Predicate.relocate, Loc.cons, Predicate.weaken_atLoc (h j)]
  | .unop op a => by simp [Predicate.weaken, Predicate.relocate, Predicate.weaken_relocate h a]
  | .binop op a b => by
      simp [Predicate.weaken, Predicate.relocate, Predicate.weaken_relocate h a,
        Predicate.weaken_relocate h b]
  | .proj a k => by simp [Predicate.weaken, Predicate.relocate, Predicate.weaken_relocate h a]
  | .app f a => by
      simp [Predicate.weaken, Predicate.relocate, Predicate.weaken_relocate h f,
        Predicate.weaken_relocate h a]
  | .lam b => by simp [Predicate.weaken, Predicate.relocate, Predicate.weaken_relocate h b]
  | .cast v rs => by
      simp only [Predicate.weaken, Predicate.relocate, Predicate.weaken_relocate h v,
        Predicate.relocateTargetSeq_of_atBinders h,
        Predicate.relocateTargetSeq_of_atBinders (Loc.atBinders_cons ρ),
        Predicate.weaken_relocateSeq h rs]
  | .elem | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Predicate.weaken_relocateSeq {ρ : Nat → Loc} (h : Loc.AtBinders ρ) :
    (qs : List Predicate) →
      (Predicate.weakenSeq qs).map (·.relocate (Loc.cons ρ)) =
        Predicate.weakenSeq (qs.map (·.relocate ρ))
  | [] => rfl
  | q :: qs => by
      simp only [Predicate.weakenSeq, List.map_cons, Predicate.weaken_relocate h q,
        Predicate.weaken_relocateSeq h qs]

end

/-- Reading at the first binder commutes with a relocation reading every binder at a binder's
location: the element becomes the binder, read where it is. -/
theorem Predicate.atBinder_relocate {ρ : Nat → Loc} (h : Loc.AtBinders ρ) :
    (q : Predicate) → q.atBinder.relocate (Loc.cons ρ) = (q.relocate ρ).atBinder
  | .elem => by simp [Predicate.atBinder, Predicate.relocate, Loc.cons, Predicate.atLoc,
      Predicate.root]
  | .piBound j => by
      simp only [Predicate.atBinder, Predicate.relocate, Loc.cons, Predicate.atBinder_atLoc]
      rfl
  | .unop op a => by simp [Predicate.atBinder, Predicate.relocate, Predicate.atBinder_relocate h a]
  | .binop op a b => by
      simp [Predicate.atBinder, Predicate.relocate, Predicate.atBinder_relocate h a,
        Predicate.atBinder_relocate h b]
  | .proj a k => by simp [Predicate.atBinder, Predicate.relocate, Predicate.atBinder_relocate h a]
  | .app f a => by
      simp [Predicate.atBinder, Predicate.relocate, Predicate.atBinder_relocate h f,
        Predicate.atBinder_relocate h a]
  | .lam b => by simp [Predicate.atBinder, Predicate.relocate, Predicate.atBinder_relocate h b]
  | .cast v rs => by
      simp only [Predicate.atBinder, Predicate.relocate, Predicate.atBinder_relocate h v,
        Predicate.relocateTargetSeq_of_atBinders h,
        Predicate.relocateTargetSeq_of_atBinders (Loc.atBinders_cons ρ),
        Predicate.weaken_relocateSeq h rs]
  | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

/-! ### A tuple is read as a telescope

Position `𝑘` of a tuple sits under `𝑘` binders, one for each earlier position, the nearest first:
in its frame `piBound 𝑗` for `𝑗 < 𝑘` is position `𝑘 - 1 - 𝑗`, and `piBound (𝑘 + 𝑚)` is the binder
`𝑚` around the tuple. This is the numbering of Rust's `Type::DepTuple` and of a tuple's positions
in `CompactType`'s record slot (`src/ccl/infer/solver/compact.rs`). A plain tuple's position reads
no earlier position. At the tuple's root, which sits at `π`, an earlier position is the value at its
path (`Predicate.telescopeAt`).
-/

/-- The locations position `𝑘` of the tuple at `π` reads its binders at: an earlier position at its
path, and a binder around the tuple `𝑘` nearer. -/
def Loc.telescope (π : Path) (k : Nat) : Nat → Loc := fun j =>
  if j < k then (0, π ++ [.idx (k - 1 - j)]) else (j - k + 1, [])

/-- `q`, a predicate of position `𝑘` of the tuple at `π`, read at the root. -/
def Predicate.telescopeAt (π : Path) (k : Nat) (q : Predicate) : Predicate :=
  q.relocate (Loc.telescope π k)

theorem Loc.liftAll_telescope (π σ : Path) (k : Nat) :
    Loc.liftAll π (Loc.telescope σ k) = Loc.telescope (π ++ σ) k := by
  funext j
  simp only [Loc.liftAll, Loc.telescope]
  by_cases hj : j < k
  · simp [hj]
  · simp only [hj, if_false]

/-- Lifting a predicate read at a tuple's root is reading the lifted predicate at the lifted
root. -/
theorem Predicate.lift_telescopeAt (π σ : Path) (k : Nat) (q : Predicate) :
    (q.telescopeAt σ k).lift π = (q.lift π).telescopeAt (π ++ σ) k := by
  simp only [Predicate.telescopeAt, Predicate.lift_relocate, Loc.liftAll_telescope]

/-- `q`, a predicate of the part at `𝑘` of a product at the root, read at the root: at the part's
path, and for a tuple's position with its earlier positions at their paths. -/
def Predicate.liftPart : FieldKey → Predicate → Predicate
  | .idx i, q => (q.lift [.idx i]).telescopeAt [] i
  | .name n, q => q.lift [.name n]

/-- Whether an atom compares by `lt` or `gt`: the `boundLoc` atoms that hold where the value is
below the literal. -/
def Predicate.isLt : Predicate → Bool
  | .binop op _ _ => decide (op = "lt") || decide (op = "gt")
  | _ => false

/-- The location and the literal of a comparison of the value at a location with an integer
literal, by `𝑒 < 𝑛`, `𝑒 >= 𝑛` or `𝑛 > 𝑒`. `none` for every other predicate. -/
def Predicate.boundLoc : Predicate → Option (Loc × Int)
  | .binop op e f =>
      if op = "lt" ∨ op = "ge" then
        match f with
        | .litInt n => e.asLoc.map (·, n)
        | _ => none
      else if op = "gt" then
        match e with
        | .litInt n => f.asLoc.map (·, n)
        | _ => none
      else none
  | _ => none

/-- The truth of a `boundLoc` atom when the value at each location `l` is the integer `ns l`, if it
has one. `none` for every other predicate, and where the atom's location has no integer. -/
def Predicate.boundIn (ns : Loc → Option Int) (a : Predicate) : Option Bool :=
  match a.boundLoc with
  | some (l, n) => (ns l).map fun m => if a.isLt then decide (m < n) else decide (n ≤ m)
  | none => none

/-- A comparison atom about the value at `π`, lifted to the root, reads the integer at `π`. -/
theorem Predicate.boundIn_lift {ns : Loc → Option Int} {π : Path} {m : Int}
    (hm : ns (0, π) = some m)
    {a : Predicate} {b : Bool} (h : a.boundAt m = some b) : (a.lift π).boundIn ns = some b := by
  unfold Predicate.boundAt at h
  split at h
  · rename_i op n
    by_cases hl : op = "lt"
    · rw [if_pos hl] at h
      simp only [Predicate.boundIn, Predicate.lift, Predicate.boundLoc, if_pos (Or.inl hl),
        Predicate.asLoc_atPath, Option.map_some, hm, Predicate.isLt, decide_eq_true hl,
        Bool.true_or, if_true]
      exact h
    · rw [if_neg hl] at h
      by_cases hg : op = "ge"
      · rw [if_pos hg] at h
        have hgt : ¬ op = "gt" := by rw [hg]; decide
        simp only [Predicate.boundIn, Predicate.lift, Predicate.boundLoc, if_pos (Or.inr hg),
          Predicate.asLoc_atPath, Option.map_some, hm, Predicate.isLt, decide_eq_false hl,
          decide_eq_false hgt, Bool.false_or, Bool.false_eq_true, if_false]
        exact h
      · rw [if_neg hg] at h
        cases h
  · rename_i op n
    by_cases hg : op = "gt"
    · rw [if_pos hg] at h
      have hlg : ¬ (op = "lt" ∨ op = "ge") := by rw [hg]; decide
      simp only [Predicate.boundIn, Predicate.lift, Predicate.boundLoc, if_neg hlg, if_pos hg,
        Predicate.asLoc_atPath, Option.map_some, hm, Predicate.isLt, decide_eq_true hg,
        Bool.or_true, if_true]
      exact h
    · rw [if_neg hg] at h
      cases h
  · cases h

/-- A comparison atom is no `not`, so the classical assignment reads it as `w` does. -/
theorem Predicate.classical_lift_of_boundAt (w : Predicate → Bool) {a : Predicate} {m : Int}
    {b : Bool} (h : a.boundAt m = some b) (π : Path) :
    Predicate.classical w (a.lift π) = w (a.lift π) := by
  cases a with
  | binop op x y => rfl
  | _ => simp [Predicate.boundAt] at h

/-- The integers `o` and `o'` read a comparison with `n` alike: both are absent, or both present
and on the same side of `n`. -/
def agreeAt (n : Int) (o o' : Option Int) : Prop :=
  o.isSome = o'.isSome ∧ ∀ m m', o = some m → o' = some m' → (m < n ↔ m' < n)

/-- Two readings that agree at an atom's location, about its literal, read the atom alike. -/
theorem Predicate.boundIn_congr {ns ns' : Loc → Option Int} (a : Predicate)
    (h : ∀ l n, a.boundLoc = some (l, n) → agreeAt n (ns l) (ns' l)) :
    a.boundIn ns = a.boundIn ns' := by
  unfold Predicate.boundIn
  cases hb : a.boundLoc with
  | none => rfl
  | some pn =>
      obtain ⟨l, n⟩ := pn
      obtain ⟨hs, hlt⟩ := h l n hb
      dsimp only
      cases hm : ns l with
      | none =>
          cases hm' : ns' l with
          | none => rfl
          | some _ => rw [hm, hm'] at hs; cases hs
      | some m =>
          cases hm' : ns' l with
          | none => rw [hm, hm'] at hs; cases hs
          | some m' =>
              have hmm := hlt m m' hm hm'
              simp only [Option.map_some, Option.some.injEq]
              cases a.isLt
              · simp only [Bool.false_eq_true, if_false]
                exact decide_eq_decide.mpr ⟨fun h1 => Int.not_lt.mp fun h2 =>
                  Int.not_lt.mpr h1 (hmm.mpr h2), fun h1 => Int.not_lt.mp fun h2 =>
                  Int.not_lt.mpr h1 (hmm.mp h2)⟩
              · simp only [if_true]
                exact decide_eq_decide.mpr hmm

/-- The assignment reading each `boundLoc` atom at the integers `ns` gives the locations, and every
other atom by `v`. -/
def Predicate.readIn (v : Predicate → Bool) (ns : Loc → Option Int) (a : Predicate) : Bool :=
  (a.boundIn ns).getD (v a)

theorem Predicate.readIn_readIn (v : Predicate → Bool) (ns : Loc → Option Int) :
    Predicate.readIn (Predicate.readIn v ns) ns = Predicate.readIn v ns := by
  funext a
  unfold Predicate.readIn
  cases a.boundIn ns <;> rfl

theorem Predicate.boundLoc_atBinder :
    (q : Predicate) → q.atBinder.boundLoc = q.boundLoc.map fun ln => ((ln.1.1 + 1, ln.1.2), ln.2)
  | .binop op e f => by
      simp only [Predicate.atBinder, Predicate.boundLoc]
      split
      · cases f <;> simp [Predicate.atBinder, Predicate.asLoc_atBinder, Option.map_map,
          Function.comp_def]
      · split
        · cases e <;> simp [Predicate.atBinder, Predicate.asLoc_atBinder, Option.map_map,
            Function.comp_def]
        · rfl
  | .elem | .unop _ _ | .proj _ _ | .app _ _ | .lam _ | .cast _ _ | .var _ | .piBound _
  | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Predicate.isLt_atBinder (q : Predicate) : q.atBinder.isLt = q.isLt := by
  cases q <;> rfl

/-- A comparison atom read at a binder reads the integers one root further out. -/
theorem Predicate.boundIn_atBinder (ns : Loc → Option Int) (q : Predicate) :
    q.atBinder.boundIn ns = q.boundIn fun l => ns (l.1 + 1, l.2) := by
  unfold Predicate.boundIn
  rw [Predicate.boundLoc_atBinder, Predicate.isLt_atBinder]
  cases q.boundLoc <;> rfl

theorem Predicate.readIn_atBinder (v : Predicate → Bool) (ns : Loc → Option Int) (q : Predicate) :
    Predicate.readIn v ns q.atBinder =
      Predicate.readIn (fun a => v a.atBinder) (fun l => ns (l.1 + 1, l.2)) q := by
  simp only [Predicate.readIn, Predicate.boundIn_atBinder]

theorem Predicate.boundLoc_relocate (ρ : Nat → Loc) :
    (q : Predicate) → (q.relocate ρ).boundLoc = q.boundLoc.map fun ln => (ln.1.relocate ρ, ln.2)
  | .binop op e f => by
      simp only [Predicate.relocate, Predicate.boundLoc]
      by_cases hlg : op = "lt" ∨ op = "ge"
      · simp only [if_pos hlg]
        cases f with
        | litInt n =>
            simp [Predicate.relocate, Predicate.asLoc_relocate, Option.map_map, Function.comp_def]
        | piBound j =>
            simp only [Predicate.relocate]
            rcases Predicate.atLoc_cases (ρ j) with h | ⟨k, h⟩ | ⟨a, k, h⟩ <;> simp [h]
        | _ => simp [Predicate.relocate]
      · simp only [if_neg hlg]
        by_cases hg : op = "gt"
        · simp only [if_pos hg]
          cases e with
          | litInt n =>
              simp [Predicate.relocate, Predicate.asLoc_relocate, Option.map_map, Function.comp_def]
          | piBound j =>
              simp only [Predicate.relocate]
              rcases Predicate.atLoc_cases (ρ j) with h | ⟨k, h⟩ | ⟨a, k, h⟩ <;> simp [h]
          | _ => simp [Predicate.relocate]
        · simp only [if_neg hg, Option.map_none]
  | .piBound j => by
      simp only [Predicate.relocate]
      rcases Predicate.atLoc_cases (ρ j) with h | ⟨k, h⟩ | ⟨a, k, h⟩ <;>
        simp [h, Predicate.boundLoc]
  | .elem | .unop _ _ | .proj _ _ | .app _ _ | .lam _ | .cast _ _ | .var _
  | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Predicate.isLt_relocate (ρ : Nat → Loc) (q : Predicate) : (q.relocate ρ).isLt = q.isLt := by
  cases q with
  | piBound j =>
      simp only [Predicate.relocate]
      rcases Predicate.atLoc_cases (ρ j) with h | ⟨k, h⟩ | ⟨a, k, h⟩ <;> simp [h, Predicate.isLt]
  | _ => rfl

/-- A relocated comparison atom reads the integers at the relocated locations. -/
theorem Predicate.boundIn_relocate (ns : Loc → Option Int) (ρ : Nat → Loc) (q : Predicate) :
    (q.relocate ρ).boundIn ns = q.boundIn fun l => ns (l.relocate ρ) := by
  unfold Predicate.boundIn
  rw [Predicate.boundLoc_relocate, Predicate.isLt_relocate]
  cases q.boundLoc <;> rfl

theorem Predicate.readIn_relocate (v : Predicate → Bool) (ns : Loc → Option Int) (ρ : Nat → Loc)
    (q : Predicate) :
    Predicate.readIn v ns (q.relocate ρ) =
      Predicate.readIn (fun a => v (a.relocate ρ)) (fun l => ns (l.relocate ρ)) q := by
  simp only [Predicate.readIn, Predicate.boundIn_relocate]

/-! ### Coherence at every location

The value at each location is a value, so the atoms about it are coherent as the root's are: read
at each location (`Predicate.liftLoc`), the assignment is coherent (`LocCoherent`). The `==` atoms
at a location are `Predicate.locEquals`'s, the root's `elemEquals` read there, and the bounds at a
location are the `boundLoc` atoms that hold below their literal, the root's `elemBelow` read there.
A theory's points are coherent at every path (`PathCoherent`, `Theory.atom_coherent`), and so at
every location: a point's binder is a point (`Theory.locCoherent`). Read relocated, an assignment
coherent at every location stays so (`LocCoherent.relocate`).
-/

/-- Coherent at every path: read at each path through `lift`, the assignment is coherent. -/
def PathCoherent (v : Predicate → Bool) : Prop := ∀ π, Coherent fun a => v (a.lift π)

theorem PathCoherent.coherent {v : Predicate → Bool} (h : PathCoherent v) : Coherent v := by
  have hv : (fun a => v (a.lift [])) = v := funext fun a => by rw [Predicate.lift_nil]
  exact hv ▸ h []

theorem PathCoherent.allFalse : PathCoherent fun _ => false := fun _ => Coherent.allFalse

/-- A predicate about the element read at the location `l`: lifted to `l`'s path and read at `l`'s
root. -/
def Predicate.liftLoc (l : Loc) (a : Predicate) : Predicate :=
  Predicate.atBinders l.1 (a.lift l.2)

/-- Coherent at every location: read at each location, the assignment is coherent. -/
def LocCoherent (v : Predicate → Bool) : Prop := ∀ l : Loc, Coherent fun a => v (a.liftLoc l)

theorem LocCoherent.pathCoherent {v : Predicate → Bool} (h : LocCoherent v) : PathCoherent v :=
  fun π => h (0, π)

theorem LocCoherent.allFalse : LocCoherent fun _ => false := fun _ => Coherent.allFalse

/-- Read at a binder, an assignment coherent at every location is coherent at every location. -/
theorem LocCoherent.atBinder {v : Predicate → Bool} (h : LocCoherent v) :
    LocCoherent fun a => v a.atBinder :=
  fun l => h (l.1 + 1, l.2)

/-- The reading of a point's first binder, one root further out, is coherent at every location
where the point's reading is. -/
theorem LocCoherent.binder {v : Predicate → Bool} {ns : Loc → Option Int}
    (h : LocCoherent (Predicate.readIn v ns)) :
    LocCoherent (Predicate.readIn (fun a => v a.atBinder) fun l => ns (l.1 + 1, l.2)) := by
  have hr : (Predicate.readIn (fun a => v a.atBinder) fun (l : Loc) => ns (l.1 + 1, l.2)) =
      fun q => Predicate.readIn v ns q.atBinder :=
    funext fun q => (Predicate.readIn_atBinder v ns q).symm
  rw [hr]
  exact h.atBinder

/-- The location and the literal `𝑙` of an atom `𝑟.π == 𝑙` or `𝑙 == 𝑟.π`. -/
def Predicate.locEquals : Predicate → Option (Loc × Predicate)
  | .binop op a b =>
      if op = "eq" then
        if b.isLit = true then a.asLoc.map (·, b)
        else if a.isLit = true then b.asLoc.map (·, a)
        else none
      else none
  | _ => none

theorem Predicate.lift_of_isLit {l : Predicate} (h : l.isLit = true) (π : Path) :
    l.lift π = l := by
  cases l <;> first | rfl | exact nomatch h

theorem Predicate.atBinders_of_isLit {l : Predicate} (h : l.isLit = true) :
    (r : Nat) → Predicate.atBinders r l = l
  | 0 => rfl
  | r + 1 => by
      rw [Predicate.atBinders, Predicate.atBinders_of_isLit h r]
      cases l <;> first | rfl | exact nomatch h

theorem Predicate.liftLoc_of_isLit {l : Predicate} (h : l.isLit = true) (loc : Loc) :
    l.liftLoc loc = l := by
  rw [Predicate.liftLoc, Predicate.lift_of_isLit h, Predicate.atBinders_of_isLit h]

theorem Predicate.atBinders_binop (op : String) (x y : Predicate) :
    (r : Nat) → Predicate.atBinders r (.binop op x y) =
      .binop op (Predicate.atBinders r x) (Predicate.atBinders r y)
  | 0 => rfl
  | r + 1 => by simp only [Predicate.atBinders, Predicate.atBinders_binop op x y r]; rfl

theorem Predicate.liftLoc_binop (op : String) (x y : Predicate) (loc : Loc) :
    (Predicate.binop op x y).liftLoc loc = .binop op (x.liftLoc loc) (y.liftLoc loc) :=
  Predicate.atBinders_binop op _ _ loc.1

theorem Predicate.liftLoc_elem (loc : Loc) : Predicate.elem.liftLoc loc = Predicate.atLoc loc := by
  have h := Predicate.atBinders_atLoc (0, loc.2) loc.1
  simp only [Nat.zero_add] at h
  exact h

theorem Predicate.asLoc_of_isLit {l : Predicate} (h : l.isLit = true) : l.asLoc = none := by
  cases l <;> first | rfl | exact nomatch h

theorem Predicate.isLit_atLoc (loc : Loc) : (Predicate.atLoc loc).isLit = false := by
  cases h : (Predicate.atLoc loc).isLit
  · rfl
  · have := Predicate.asLoc_of_isLit h
    rw [Predicate.asLoc_atLoc] at this
    exact nomatch this

/-- An atom `__elem == 𝑙` is `__elem == 𝑙` or `𝑙 == __elem` for a literal `𝑙`. -/
theorem Predicate.elemEquals_cases {a l : Predicate} (h : a.elemEquals = some l) :
    l.isLit = true ∧ (a = .binop "eq" .elem l ∨ a = .binop "eq" l .elem) := by
  match a, h with
  | .binop op x y, h =>
      have hop := Predicate.op_of_elemEquals h
      subst hop
      dsimp only [Predicate.elemEquals] at h
      rw [if_pos rfl] at h
      by_cases h1 : (x.isElem && y.isLit) = true
      · rw [if_pos h1] at h
        cases h
        rw [Bool.and_eq_true] at h1
        obtain ⟨he, hlit⟩ := h1
        obtain rfl := Predicate.eq_elem_of_isElem he
        exact ⟨hlit, .inl rfl⟩
      · rw [if_neg h1] at h
        by_cases h2 : (y.isElem && x.isLit) = true
        · rw [if_pos h2] at h
          cases h
          rw [Bool.and_eq_true] at h2
          obtain ⟨he, hlit⟩ := h2
          obtain rfl := Predicate.eq_elem_of_isElem he
          exact ⟨hlit, .inr rfl⟩
        · rw [if_neg h2] at h
          exact nomatch h

/-- A bound `__elem < 𝑛` is `__elem < 𝑛` or `𝑛 > __elem`. -/
theorem Predicate.elemBelow_cases {a : Predicate} {n : Int} (h : a.elemBelow = some n) :
    a = .binop "lt" .elem (.litInt n) ∨ a = .binop "gt" (.litInt n) .elem := by
  match a, h with
  | .binop op x y, h =>
      dsimp only [Predicate.elemBelow] at h
      by_cases hl : op = "lt"
      · rw [if_pos hl] at h
        subst hl
        by_cases hx : x.isElem = true
        · rw [if_pos hx] at h
          obtain rfl := Predicate.eq_elem_of_isElem hx
          cases y <;> cases h
          exact .inl rfl
        · rw [if_neg hx] at h
          exact nomatch h
      · rw [if_neg hl] at h
        by_cases hg : op = "gt"
        · rw [if_pos hg] at h
          subst hg
          by_cases hy : y.isElem = true
          · rw [if_pos hy] at h
            obtain rfl := Predicate.eq_elem_of_isElem hy
            cases x <;> cases h
            exact .inr rfl
          · rw [if_neg hy] at h
            exact nomatch h
        · rw [if_neg hg] at h
          exact nomatch h

/-- An atom `boundAt` reads compares the element with an integer literal by `lt`, `ge` or `gt`. -/
theorem Predicate.boundAt_cases {a : Predicate} {m : Int} {b : Bool} (h : a.boundAt m = some b) :
    ∃ n, (a = .binop "lt" .elem (.litInt n) ∧ b = decide (m < n)) ∨
      (a = .binop "ge" .elem (.litInt n) ∧ b = decide (n ≤ m)) ∨
      (a = .binop "gt" (.litInt n) .elem ∧ b = decide (m < n)) := by
  unfold Predicate.boundAt at h
  split at h
  · rename_i op n
    by_cases hl : op = "lt"
    · rw [if_pos hl] at h
      subst hl
      cases h
      exact ⟨n, .inl ⟨rfl, rfl⟩⟩
    · rw [if_neg hl] at h
      by_cases hg : op = "ge"
      · rw [if_pos hg] at h
        subst hg
        cases h
        exact ⟨n, .inr (.inl ⟨rfl, rfl⟩)⟩
      · rw [if_neg hg] at h
        exact nomatch h
  · rename_i op n
    by_cases hg : op = "gt"
    · rw [if_pos hg] at h
      subst hg
      cases h
      exact ⟨n, .inr (.inr ⟨rfl, rfl⟩)⟩
    · rw [if_neg hg] at h
      exact nomatch h
  · exact nomatch h

/-- A comparison atom about the element, read at `l`, reads the integer at `l`. -/
theorem Predicate.boundIn_liftLoc {ns : Loc → Option Int} {l : Loc} {m : Int}
    (hm : ns l = some m) {a : Predicate} {b : Bool} (h : a.boundAt m = some b) :
    (a.liftLoc l).boundIn ns = some b := by
  obtain ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := Predicate.boundAt_cases h <;>
    rw [Predicate.liftLoc_binop, Predicate.liftLoc_elem,
      Predicate.liftLoc_of_isLit (l := .litInt n) rfl] <;>
    unfold Predicate.boundIn
  · rw [show (Predicate.binop "lt" (Predicate.atLoc l) (.litInt n)).boundLoc = some (l, n) by
      dsimp only [Predicate.boundLoc]; rw [if_pos (Or.inl rfl), Predicate.asLoc_atLoc]; rfl]
    simp only [hm, Option.map_some]
    rfl
  · rw [show (Predicate.binop "ge" (Predicate.atLoc l) (.litInt n)).boundLoc = some (l, n) by
      dsimp only [Predicate.boundLoc]; rw [if_pos (Or.inr rfl), Predicate.asLoc_atLoc]; rfl]
    simp only [hm, Option.map_some]
    rfl
  · rw [show (Predicate.binop "gt" (.litInt n) (Predicate.atLoc l)).boundLoc = some (l, n) by
      dsimp only [Predicate.boundLoc]; rw [if_neg (by decide), if_pos rfl, Predicate.asLoc_atLoc]
      rfl]
    simp only [hm, Option.map_some]
    rfl

/-- The atoms coherence reads are no `not`, so the classical assignment reads them as `w` does. -/
theorem Predicate.classical_of_coherenceAtom (w : Predicate → Bool) {a : Predicate}
    (h : (∃ l, a.elemEquals = some l) ∨ (∃ n, a.elemBelow = some n)) (π : Path) :
    Predicate.classical w (a.lift π) = w (a.lift π) := by
  rcases h with ⟨_, hl⟩ | ⟨_, hn⟩
  · rcases (Predicate.elemEquals_cases hl).2 with rfl | rfl <;> rfl
  · rcases Predicate.elemBelow_cases hn with rfl | rfl <;> rfl

/-- An atom `__elem == 𝑙` read at `loc` is an `==` atom at `loc`, and compares no location with an
integer. -/
theorem Predicate.liftLoc_of_elemEquals {a l : Predicate} (h : a.elemEquals = some l) (loc : Loc) :
    (a.liftLoc loc).locEquals = some (loc, l) ∧ (a.liftLoc loc).boundLoc = none := by
  obtain ⟨hlit, ha | ha⟩ := Predicate.elemEquals_cases h <;> subst ha <;>
    rw [Predicate.liftLoc_binop, Predicate.liftLoc_elem, Predicate.liftLoc_of_isLit hlit] <;>
    refine ⟨?_, rfl⟩
  · dsimp only [Predicate.locEquals]
    rw [if_pos rfl, if_pos hlit, Predicate.asLoc_atLoc]
    rfl
  · dsimp only [Predicate.locEquals]
    rw [if_pos rfl, Predicate.isLit_atLoc, if_neg (by decide), if_pos hlit, Predicate.asLoc_atLoc]
    rfl

/-- A bound `__elem < 𝑛` read at `loc` compares the value at `loc` with `𝑛`, and holds below it. -/
theorem Predicate.liftLoc_of_elemBelow {a : Predicate} {n : Int} (h : a.elemBelow = some n)
    (loc : Loc) : (a.liftLoc loc).boundLoc = some (loc, n) ∧ (a.liftLoc loc).isLt = true := by
  rcases Predicate.elemBelow_cases h with rfl | rfl <;>
    rw [Predicate.liftLoc_binop, Predicate.liftLoc_elem,
      Predicate.liftLoc_of_isLit (l := .litInt n) rfl]
  · refine ⟨?_, rfl⟩
    dsimp only [Predicate.boundLoc]
    rw [if_pos (Or.inl rfl), Predicate.asLoc_atLoc]
    rfl
  · refine ⟨?_, rfl⟩
    dsimp only [Predicate.boundLoc]
    rw [if_neg (by decide), if_pos rfl, Predicate.asLoc_atLoc]
    rfl

/-- A bound `__elem < 𝑛` read at `loc` reads the integer at `loc`, where it has one. -/
theorem Predicate.boundIn_liftLoc_of_elemBelow {a : Predicate} {n : Int}
    (h : a.elemBelow = some n) (loc : Loc) (ns : Loc → Option Int) :
    (a.liftLoc loc).boundIn ns = (ns loc).map fun m => decide (m < n) := by
  obtain ⟨hp, hl⟩ := Predicate.liftLoc_of_elemBelow h loc
  unfold Predicate.boundIn
  rw [hp]
  simp only [hl, if_true]

/-- An `==` atom at `loc` is an atom `__elem == 𝑙` read at `loc`. -/
theorem Predicate.eq_liftLoc_of_locEquals {b l : Predicate} {loc : Loc}
    (h : b.locEquals = some (loc, l)) :
    ∃ a : Predicate, a.elemEquals = some l ∧ b = a.liftLoc loc := by
  match b, h with
  | .binop op x y, h =>
      dsimp only [Predicate.locEquals] at h
      by_cases ho : op = "eq"
      · rw [if_pos ho] at h
        subst ho
        by_cases hy : y.isLit = true
        · rw [if_pos hy] at h
          cases hx : x.asLoc with
          | none => rw [hx] at h; exact nomatch h
          | some σ =>
              rw [hx] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨.binop "eq" .elem y, ?_, ?_⟩
              · dsimp only [Predicate.elemEquals]
                rw [if_pos rfl, if_pos (show (Predicate.elem.isElem && y.isLit) = true by
                  rw [hy]; rfl)]
              · rw [Predicate.liftLoc_binop, Predicate.liftLoc_elem, Predicate.liftLoc_of_isLit hy,
                  Predicate.eq_atLoc_of_asLoc hx]
        · rw [if_neg hy] at h
          by_cases hx : x.isLit = true
          · rw [if_pos hx] at h
            cases hy' : y.asLoc with
            | none => rw [hy'] at h; exact nomatch h
            | some σ =>
                rw [hy'] at h
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have hxe : x.isElem = false := by
                  cases x <;> first | rfl | exact nomatch hx
                refine ⟨.binop "eq" x .elem, ?_, ?_⟩
                · dsimp only [Predicate.elemEquals]
                  rw [if_pos rfl, if_neg (show ¬ (x.isElem && Predicate.elem.isLit) = true by
                    rw [hxe, Bool.false_and]; decide), if_pos (show
                    (Predicate.elem.isElem && x.isLit) = true by rw [hx]; rfl)]
                · rw [Predicate.liftLoc_binop, Predicate.liftLoc_elem,
                    Predicate.liftLoc_of_isLit hx, Predicate.eq_atLoc_of_asLoc hy']
          · rw [if_neg hx] at h
            exact nomatch h
      · rw [if_neg ho] at h
        exact nomatch h

/-- A bound at `loc` that holds below its literal is a bound `__elem < 𝑛` read at `loc`. -/
theorem Predicate.eq_liftLoc_of_boundLoc_isLt {b : Predicate} {loc : Loc} {n : Int}
    (h : b.boundLoc = some (loc, n)) (hl : b.isLt = true) :
    ∃ a : Predicate, a.elemBelow = some n ∧ b = a.liftLoc loc := by
  match b, h with
  | .binop op x y, h =>
      dsimp only [Predicate.boundLoc] at h
      by_cases hlg : op = "lt" ∨ op = "ge"
      · rw [if_pos hlg] at h
        have hlt : op = "lt" := by
          rcases hlg with h' | h'
          · exact h'
          · subst h'
            dsimp only [Predicate.isLt] at hl
            rw [decide_eq_false (by decide : ¬ ("ge" = "lt")),
              decide_eq_false (by decide : ¬ ("ge" = "gt"))] at hl
            exact nomatch hl
        subst hlt
        obtain ⟨k, rfl⟩ : ∃ k, y = .litInt k := by
          cases y <;> first | exact ⟨_, rfl⟩ | exact nomatch h
        cases hx : x.asLoc with
        | none => rw [hx] at h; exact nomatch h
        | some σ =>
            rw [hx] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨.binop "lt" .elem (.litInt k), ?_, ?_⟩
            · dsimp only [Predicate.elemBelow, Predicate.isElem]
              rw [if_pos rfl, if_pos rfl]
              rfl
            · rw [Predicate.liftLoc_binop, Predicate.liftLoc_elem,
                Predicate.liftLoc_of_isLit (l := .litInt k) rfl, Predicate.eq_atLoc_of_asLoc hx]
      · rw [if_neg hlg] at h
        by_cases hg : op = "gt"
        · rw [if_pos hg] at h
          subst hg
          obtain ⟨k, rfl⟩ : ∃ k, x = .litInt k := by
            cases x <;> first | exact ⟨_, rfl⟩ | exact nomatch h
          cases hy : y.asLoc with
          | none => rw [hy] at h; exact nomatch h
          | some σ =>
              rw [hy] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨.binop "gt" (.litInt k) .elem, ?_, ?_⟩
              · dsimp only [Predicate.elemBelow, Predicate.isElem]
                rw [if_neg (by decide), if_pos rfl, if_pos rfl]
                rfl
              · rw [Predicate.liftLoc_binop, Predicate.liftLoc_elem,
                  Predicate.liftLoc_of_isLit (l := .litInt k) rfl, Predicate.eq_atLoc_of_asLoc hy]
        · rw [if_neg hg] at h
          exact nomatch h

/-- Reading the comparison atoms at integers keeps an assignment coherent at every location: the
`==` atoms are its own, and the bounds at a location read at the integer there, where it has one,
hold of every wider bound. -/
theorem LocCoherent.readIn {v : Predicate → Bool} (hv : LocCoherent v)
    (ns : Loc → Option Int) : LocCoherent (Predicate.readIn v ns) := fun loc =>
  { equals := fun hl hl' ha hb => by
      unfold Predicate.readIn Predicate.boundIn at ha hb
      rw [(Predicate.liftLoc_of_elemEquals hl loc).2] at ha
      rw [(Predicate.liftLoc_of_elemEquals hl' loc).2] at hb
      exact (hv loc).equals hl hl' ha hb
    below := fun {_ _ k n} hk hn hkn ha => by
      unfold Predicate.readIn at ha ⊢
      rw [Predicate.boundIn_liftLoc_of_elemBelow hk] at ha
      rw [Predicate.boundIn_liftLoc_of_elemBelow hn]
      cases hr : ns loc with
      | none =>
          rw [hr] at ha
          exact (hv loc).below hk hn hkn ha
      | some m =>
          rw [hr] at ha
          exact decide_eq_true (Int.lt_of_lt_of_le (of_decide_eq_true ha) hkn) }

/-- An assignment coherent at every location is coherent read classically: coherence reads no
`not`. -/
theorem LocCoherent.classical {w : Predicate → Bool} (h : LocCoherent w) :
    Coherent (Predicate.classical w) :=
  h.pathCoherent.coherent.congr fun a ha => by
    have hc := Predicate.classical_of_coherenceAtom w ha []
    rw [Predicate.lift_nil] at hc
    exact hc

/-- An atom about the element read at a location reads the relocated location once relocated. -/
theorem Predicate.relocate_liftLoc_of_coherenceAtom {a : Predicate}
    (h : (∃ l, a.elemEquals = some l) ∨ (∃ n, a.elemBelow = some n)) (ρ : Nat → Loc) (l : Loc) :
    (a.liftLoc l).relocate ρ = a.liftLoc (l.relocate ρ) := by
  have hlit : ∀ x : Predicate, x.isLit = true → x.relocate ρ = x := fun x hx => by
    cases x <;> first | rfl | exact nomatch hx
  rcases h with ⟨k, hk⟩ | ⟨n, hn⟩
  · obtain ⟨hl, ha | ha⟩ := Predicate.elemEquals_cases hk <;> subst ha <;>
      simp only [Predicate.liftLoc_binop, Predicate.liftLoc_elem, Predicate.liftLoc_of_isLit hl,
        Predicate.relocate, Predicate.relocate_atLoc, hlit k hl]
  · rcases Predicate.elemBelow_cases hn with rfl | rfl <;>
      simp only [Predicate.liftLoc_binop, Predicate.liftLoc_elem,
        Predicate.liftLoc_of_isLit (l := .litInt n) rfl, Predicate.relocate,
        Predicate.relocate_atLoc]

/-- Read relocated, an assignment coherent at every location is coherent at every location: the
atoms coherence reads at a location are read at the relocated location. -/
theorem LocCoherent.relocate {v : Predicate → Bool} (h : LocCoherent v) (ρ : Nat → Loc) :
    LocCoherent fun a => v (a.relocate ρ) := fun l =>
  (h (l.relocate ρ)).congr fun a ha => by
    show v ((a.liftLoc l).relocate ρ) = v (a.liftLoc (l.relocate ρ))
    rw [Predicate.relocate_liftLoc_of_coherenceAtom ha]

/-- `H` entails `D` under every assignment coherent at every location, `not` read as negation, and
every reading of the comparison atoms at integers, where each location of `R` has an integer and any
other location may have none. -/
def LocBoundEntails (R : List Loc) (H D : List Predicate) : Prop :=
  ∀ v ns, LocCoherent (Predicate.readIn v ns) → (∀ l ∈ R, (ns l).isSome) →
    Predicate.allHold (Predicate.classical (Predicate.readIn v ns)) H = true →
    Predicate.allHold (Predicate.classical (Predicate.readIn v ns)) D = true

theorem LocBoundEntails.of_prop {R : List Loc} {H D : List Predicate} (h : PropEntails H D) :
    LocBoundEntails R H D :=
  fun v ns _ _ => h (Predicate.classical (Predicate.readIn v ns))

theorem LocBoundEntails.of_coherent {R : List Loc} {H D : List Predicate}
    (h : CoherentEntails H D) : LocBoundEntails R H D :=
  fun v ns hc _ => h (Predicate.classical (Predicate.readIn v ns)) hc.classical

theorem LocBoundEntails.refl (R : List Loc) (H : List Predicate) : LocBoundEntails R H H :=
  fun _ _ _ _ h => h

/-- Two readings that read every atom of a set alike read the set alike. -/
theorem allHold_readIn_congr (v : Predicate → Bool) {ns ns' : Loc → Option Int}
    (H : List Predicate) (h : ∀ a ∈ H.flatMap Predicate.atoms, a.boundIn ns = a.boundIn ns') :
    Predicate.allHold (Predicate.classical (Predicate.readIn v ns)) H =
      Predicate.allHold (Predicate.classical (Predicate.readIn v ns')) H := by
  rw [Predicate.allHold_classical, Predicate.allHold_classical]
  have hp : ∀ p ∈ H, p.truth (Predicate.readIn v ns) = p.truth (Predicate.readIn v ns') :=
    fun p hp => Predicate.truth_congr p fun a ha => by
      simp only [Predicate.readIn, h a (List.mem_flatMap.mpr ⟨p, hp, ha⟩)]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h1 p hp' => hp p hp' ▸ h1 p hp', fun h1 p hp' => (hp p hp').symm ▸ h1 p hp'⟩

/-- The truth a reading gives a literal whose atom it reads at an integer; `none` for every other
literal. -/
def Literal.boundIn (ns : Loc → Option Int) (l : Literal) : Option Bool :=
  (l.2.boundIn ns).map (· == l.1)

theorem Literal.holds_readIn (v : Predicate → Bool) (ns : Loc → Option Int) (l : Literal) :
    l.holds (Predicate.readIn v ns) = (Literal.boundIn ns l).getD (l.holds v) := by
  obtain ⟨s, a⟩ := l
  simp only [Literal.holds, Literal.boundIn, Predicate.readIn]
  cases a.boundIn ns <;> rfl

theorem Literal.boundIn_flip_none {ns : Loc → Option Int} {l : Literal}
    (h : Literal.boundIn ns l = none) : Literal.boundIn ns l.flip = none := by
  simpa [Literal.boundIn, Literal.flip] using h

theorem Literal.holds_true (w : Predicate → Bool) (a : Predicate) :
    Literal.holds w (true, a) = w a := by
  simp only [Literal.holds]
  cases w a <;> rfl

theorem Literal.holds_false (w : Predicate → Bool) (a : Predicate) :
    Literal.holds w (false, a) = !w a := by
  simp only [Literal.holds]
  cases w a <;> rfl

/-! ### Consistent conjunctions of literals

A conjunction of literals is consistent under a reading at integers where some assignment coherent
at every location satisfies it (`consistentIn_of_holds`, `exists_of_consistentIn`). The least such
assignment makes true the atoms of its literals that hold, and each bound that one of their bounds
at the same location implies (`impliedIn`).
-/

/-- Whether the `==` atoms the literals of `c` make true name one literal at each location. -/
def literalPinsAgree (c : List Literal) : Bool :=
  c.all fun x => c.all fun y =>
    !(x.1 && y.1) || match x.2.locEquals, y.2.locEquals with
      | some (l, a), some (l', b) => !decide (l = l') || decide (a = b)
      | _, _ => true

theorem literalPinsAgree_iff {c : List Literal} :
    literalPinsAgree c = true ↔ ∀ x ∈ c, ∀ y ∈ c, x.1 = true → y.1 = true → ∀ l a b,
      x.2.locEquals = some (l, a) → y.2.locEquals = some (l, b) → a = b := by
  unfold literalPinsAgree
  simp only [List.all_eq_true]
  constructor
  · intro h x hx y hy hxs hys l a b ha hb
    have := h x hx y hy
    rw [hxs, hys, ha, hb] at this
    simpa using this
  · intro h x hx y hy
    cases hxs : x.1
    · rfl
    cases hys : y.1
    · rfl
    cases ha : x.2.locEquals with
    | none => simp
    | some la =>
        cases hb : y.2.locEquals with
        | none => simp
        | some lb =>
            obtain ⟨l, a⟩ := la
            obtain ⟨l', b⟩ := lb
            by_cases hll : l = l'
            · subst hll
              simp [h x hx y hy hxs hys l a b ha hb]
            · simp [hll]

/-- Whether no bound the literals of `c` make true sits at or below one they make false at the same
location. -/
def literalBoundsAgree (c : List Literal) : Bool :=
  c.all fun x => c.all fun y =>
    !(x.1 && !y.1 && x.2.isLt && y.2.isLt) || match x.2.boundLoc, y.2.boundLoc with
      | some (l, m), some (l', n) => !decide (l = l') || decide (n < m)
      | _, _ => true

theorem literalBoundsAgree_iff {c : List Literal} :
    literalBoundsAgree c = true ↔ ∀ x ∈ c, ∀ y ∈ c, x.1 = true → y.1 = false → x.2.isLt = true →
      y.2.isLt = true → ∀ l m n, x.2.boundLoc = some (l, m) → y.2.boundLoc = some (l, n) →
      n < m := by
  unfold literalBoundsAgree
  simp only [List.all_eq_true]
  constructor
  · intro h x hx y hy hxs hys hxl hyl l m n hm hn
    have := h x hx y hy
    rw [hxs, hys, hxl, hyl, hm, hn] at this
    simpa using this
  · intro h x hx y hy
    cases hxs : x.1
    · rfl
    cases hys : y.1
    · cases hxl : x.2.isLt
      · simp
      cases hyl : y.2.isLt
      · simp
      cases hm : x.2.boundLoc with
      | none => simp
      | some lm =>
          cases hn : y.2.boundLoc with
          | none => simp
          | some ln =>
              obtain ⟨l, m⟩ := lm
              obtain ⟨l', n⟩ := ln
              by_cases hll : l = l'
              · subst hll
                simp [h x hx y hy hxs hys hxl hyl l m n hm hn]
              · simp [hll]
    · simp

/-- Whether the conjunction `c` can hold under an assignment coherent at every location that reads
the comparison atoms at `ns`. Each literal read at an integer is true there, no atom left to the
assignment takes both truths, the `==` atoms that hold agree (`literalPinsAgree`), and the bounds
that hold sit above the bounds that fail (`literalBoundsAgree`). -/
def consistentIn (ns : Loc → Option Int) (c : List Literal) : Bool :=
  (c.all fun l => (Literal.boundIn ns l).getD (!c.contains l.flip)) && literalPinsAgree c &&
    literalBoundsAgree c

/-- A conjunction that holds under an assignment coherent at every location is consistent. -/
theorem consistentIn_of_holds {v : Predicate → Bool} {ns : Loc → Option Int}
    (hv : LocCoherent (Predicate.readIn v ns)) {c : List Literal}
    (hc : c.all (Literal.holds (Predicate.readIn v ns)) = true) : consistentIn ns c = true := by
  have hmem : ∀ x ∈ c, x.holds (Predicate.readIn v ns) = true := fun x hx =>
    List.all_eq_true.mp hc x hx
  unfold consistentIn
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨List.all_eq_true.mpr fun l hl => ?_, literalPinsAgree_iff.mpr ?_⟩,
    literalBoundsAgree_iff.mpr ?_⟩
  · have hlv := hmem l hl
    rw [Literal.holds_readIn] at hlv
    cases hb : Literal.boundIn ns l with
    | some b => simpa [hb] using hlv
    | none =>
      simp only [hb, Option.getD_none] at hlv ⊢
      cases hf : c.contains l.flip
      · rfl
      · have hfv := hmem l.flip (List.contains_iff_mem.mp hf)
        rw [Literal.holds_readIn, Literal.boundIn_flip_none hb, Option.getD_none,
          Literal.holds_flip, hlv] at hfv
        cases hfv
  · intro x hx y hy hxs hys loc a b ha hb
    obtain ⟨s, p⟩ := x
    obtain ⟨t, q⟩ := y
    simp only at hxs hys ha hb
    subst hxs hys
    obtain ⟨a₀, ha₀, rfl⟩ := Predicate.eq_liftLoc_of_locEquals ha
    obtain ⟨b₀, hb₀, rfl⟩ := Predicate.eq_liftLoc_of_locEquals hb
    have hp := hmem _ hx
    have hq := hmem _ hy
    rw [Literal.holds_true] at hp hq
    exact (hv loc).equals ha₀ hb₀ hp hq
  · intro x hx y hy hxs hys hxl hyl loc m n hm hn
    obtain ⟨s, p⟩ := x
    obtain ⟨t, q⟩ := y
    simp only at hxs hys hxl hyl hm hn
    subst hxs hys
    obtain ⟨a₀, ha₀, rfl⟩ := Predicate.eq_liftLoc_of_boundLoc_isLt hm hxl
    obtain ⟨b₀, hb₀, rfl⟩ := Predicate.eq_liftLoc_of_boundLoc_isLt hn hyl
    have hp := hmem _ hx
    have hq := hmem _ hy
    rw [Literal.holds_true] at hp
    rw [Literal.holds_false, Bool.not_eq_true'] at hq
    refine Int.not_le.mp fun hmn => ?_
    have := (hv loc).below ha₀ hb₀ hmn hp
    rw [hq] at this
    exact nomatch this

/-- Whether the literals of `c` make true a bound at `l` that holds below a literal at most `𝑛`. -/
def boundsImplyIn (c : List Literal) (l : Loc) (n : Int) : Bool :=
  c.any fun x =>
    x.1 && x.2.isLt && match x.2.boundLoc with
      | some (l', m) => decide (l' = l) && decide (m ≤ n)
      | none => false

theorem boundsImplyIn_iff {c : List Literal} {l : Loc} {n : Int} :
    boundsImplyIn c l n = true ↔
      ∃ b, (true, b) ∈ c ∧ ∃ m, b.boundLoc = some (l, m) ∧ b.isLt = true ∧ m ≤ n := by
  unfold boundsImplyIn
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨s, b⟩, hb, h⟩
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨rfl, hlt⟩, h⟩ := h
    cases hp : b.boundLoc with
    | none => rw [hp] at h; exact nomatch h
    | some sm =>
        obtain ⟨σ, m⟩ := sm
        rw [hp] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, hmn⟩ := h
        exact ⟨b, hb, m, hp, hlt, hmn⟩
  · rintro ⟨b, hb, m, hp, hlt, hmn⟩
    refine ⟨(true, b), hb, ?_⟩
    simp [hp, hlt, hmn]

/-- The least assignment coherent at every location under which the literals of `c` that hold do:
it makes true their atoms, and each bound that one of their bounds at the same location implies. -/
def impliedIn (c : List Literal) (a : Predicate) : Bool :=
  c.contains (true, a) || (a.isLt && match a.boundLoc with
    | some (l, n) => boundsImplyIn c l n
    | none => false)

/-- The implied assignment of a conjunction whose `==` atoms agree is coherent at every location. -/
theorem locCoherent_impliedIn {c : List Literal} (hc : literalPinsAgree c = true) :
    LocCoherent (impliedIn c) := fun loc =>
  have hmem : ∀ {x m : Predicate}, x.elemEquals = some m →
      impliedIn c (x.liftLoc loc) = true → (true, x.liftLoc loc) ∈ c := by
    intro x m hx h
    have hbp := (Predicate.liftLoc_of_elemEquals hx loc).2
    unfold impliedIn at h
    simp only [hbp, Bool.and_false, Bool.or_false] at h
    exact List.contains_iff_mem.mp h
  { equals := fun hl hl' ha hb =>
      literalPinsAgree_iff.mp hc _ (hmem hl ha) _ (hmem hl' hb) rfl rfl loc _ _
        (Predicate.liftLoc_of_elemEquals hl loc).1 (Predicate.liftLoc_of_elemEquals hl' loc).1
    below := fun {_ _ m n} hm hn hmn ha => by
      obtain ⟨hap, halt⟩ := Predicate.liftLoc_of_elemBelow hm loc
      obtain ⟨hbp, hblt⟩ := Predicate.liftLoc_of_elemBelow hn loc
      have himp : boundsImplyIn c loc n = true := by
        unfold impliedIn at ha
        rcases Bool.or_eq_true_iff.mp ha with hm' | h
        · exact boundsImplyIn_iff.mpr ⟨_, List.contains_iff_mem.mp hm', m, hap, halt, hmn⟩
        · simp only [hap, halt, Bool.true_and] at h
          obtain ⟨b', hb', k, hk, hklt, hkm⟩ := boundsImplyIn_iff.mp h
          exact boundsImplyIn_iff.mpr ⟨b', hb', k, hk, hklt, Int.le_trans hkm hmn⟩
      unfold impliedIn
      simp only [hbp, hblt, himp, Bool.true_and, Bool.or_true] }

/-- A consistent conjunction holds under its implied assignment read at `ns`, which is coherent at
every location. -/
theorem exists_of_consistentIn {ns : Loc → Option Int} {c : List Literal}
    (h : consistentIn ns c = true) :
    LocCoherent (Predicate.readIn (impliedIn c) ns) ∧
      c.all (Literal.holds (Predicate.readIn (impliedIn c) ns)) = true := by
  unfold consistentIn at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hok, hpins⟩, hbounds⟩ := h
  refine ⟨(locCoherent_impliedIn hpins).readIn ns, List.all_eq_true.mpr fun l hl => ?_⟩
  have hl' := List.all_eq_true.mp hok l hl
  rw [Literal.holds_readIn]
  cases hb : Literal.boundIn ns l with
  | some b => simpa [hb] using hl'
  | none =>
    simp only [hb, Option.getD_none, Bool.not_eq_true'] at hl' ⊢
    obtain ⟨s, a⟩ := l
    cases s
    · -- A literal that fails: its atom is no literal of `c` that holds, nor a bound one implies.
      have h1 : (true, a) ∉ c := by simpa [Literal.flip] using hl'
      rw [Literal.holds_false, Bool.not_eq_true']
      unfold impliedIn
      rw [show c.contains (true, a) = false by simpa using h1, Bool.false_or]
      cases hlt : a.isLt
      · rfl
      cases hp : a.boundLoc with
      | none => rfl
      | some ln =>
          obtain ⟨loc, n⟩ := ln
          simp only [Bool.true_and]
          cases himp : boundsImplyIn c loc n
          · rfl
          obtain ⟨b, hbc, m, hbp, hblt, hmn⟩ := boundsImplyIn_iff.mp himp
          have := literalBoundsAgree_iff.mp hbounds (true, b) hbc (false, a) hl rfl rfl hblt hlt loc
            m n hbp hp
          exact absurd hmn (Int.not_le.mpr this)
    · rw [Literal.holds_true]
      unfold impliedIn
      rw [List.contains_iff_mem.mpr hl, Bool.true_or]

/-- Entailment under the reading `ns`: each disjunct `h` of `H`'s normal form that is consistent
meets each clause `k` of `D`'s conjunctive normal form, so `h` with the negation of `k` is not
consistent. -/
def entailsIn (ns : Loc → Option Int) (H D : List Predicate) : Bool :=
  (sdnfAll H).all fun h =>
    !consistentIn ns h || (cnfAll D).all fun k => !consistentIn ns (h ++ k.map Literal.flip)

theorem entailsIn_iff {ns : Loc → Option Int} {H D : List Predicate} :
    entailsIn ns H D = true ↔ ∀ v, LocCoherent (Predicate.readIn v ns) →
      Predicate.allHold (Predicate.classical (Predicate.readIn v ns)) H = true →
      Predicate.allHold (Predicate.classical (Predicate.readIn v ns)) D = true := by
  simp only [Predicate.allHold_classical]
  constructor
  · intro h v hcoh hv
    rw [all_truth_eq_sdnfAll] at hv
    rw [all_truth_eq_cnfAll]
    obtain ⟨c, hc, hcv⟩ := List.any_eq_true.mp hv
    have hd := List.all_eq_true.mp h c hc
    rw [consistentIn_of_holds hcoh hcv, Bool.not_true, Bool.false_or] at hd
    refine List.all_eq_true.mpr fun k hk => ?_
    have hk' := List.all_eq_true.mp hd k hk
    -- `c` with the negation of `k` is not consistent, so it does not hold: a literal of `k` does.
    cases hany : k.any (Literal.holds (Predicate.readIn v ns))
    · exfalso
      have hall : (c ++ k.map Literal.flip).all (Literal.holds (Predicate.readIn v ns)) = true := by
        rw [List.all_append, hcv, Bool.true_and, List.all_map]
        refine List.all_eq_true.mpr fun l hl => ?_
        have hf := List.any_eq_false.mp hany l hl
        simp only [Function.comp_def, Literal.holds_flip]
        simpa using hf
      rw [consistentIn_of_holds hcoh hall] at hk'
      exact nomatch hk'
    · rfl
  · intro h
    refine List.all_eq_true.mpr fun c hc => ?_
    cases hcon : consistentIn ns c
    · rfl
    rw [Bool.not_true, Bool.false_or]
    refine List.all_eq_true.mpr fun k hk => ?_
    cases hck : consistentIn ns (c ++ k.map Literal.flip)
    · rfl
    exfalso
    obtain ⟨hcoh, hall⟩ := exists_of_consistentIn hck
    rw [List.all_append, Bool.and_eq_true] at hall
    obtain ⟨hcv, hkv⟩ := hall
    have hD := h _ hcoh (by rw [all_truth_eq_sdnfAll]; exact List.any_eq_true.mpr ⟨c, hc, hcv⟩)
    rw [all_truth_eq_cnfAll] at hD
    obtain ⟨l, hl, hlv⟩ := List.any_eq_true.mp (List.all_eq_true.mp hD k hk)
    have := List.all_eq_true.mp hkv l.flip (List.mem_map_of_mem hl)
    rw [Literal.holds_flip, hlv] at this
    exact nomatch this

/-- Whether `H` and `D` hold at the same assignments coherent at every location, `not` read as
negation and every other atom as itself: `entailsIn` both ways, with no location bound. -/
def classicalEquiv (H D : List Predicate) : Bool :=
  entailsIn (fun _ => none) H D && entailsIn (fun _ => none) D H

/-- The atoms of two sets. -/
def pathAtoms (H D : List Predicate) : List Predicate :=
  H.flatMap Predicate.atoms ++ D.flatMap Predicate.atoms

/-- The locations the comparison atoms of `atoms` read. -/
def boundLocs (atoms : List Predicate) : List Loc :=
  atoms.filterMap fun a => a.boundLoc.map (·.1)

/-- The literals the comparison atoms of `atoms` compare the value at `l` with. -/
def locThresholds (atoms : List Predicate) (l : Loc) : List Int :=
  atoms.filterMap fun a => match a.boundLoc with
    | some (l', n) => if l' = l then some n else none
    | none => none

/-- The readings to try at `l`: an integer for each way one can fall among the literals `ts`, and
no integer where `l` is not among the locations `R` that must have one. -/
def locOptions (R : List Loc) (ts : List Int) (l : Loc) : List (Option Int) :=
  (candidates ts).map some ++ (if l ∈ R then [] else [none])

/-- Every reading that takes one of the listed options at each listed location, and the integer 0
at every other location. -/
def assignments : List (Loc × List (Option Int)) → List (Loc → Option Int)
  | [] => [fun _ => some 0]
  | (l, os) :: rest =>
      (assignments rest).flatMap fun f => os.map fun o => fun l' => if l' = l then o else f l'

theorem exists_assignment (g : Loc → Option Int) (rel : Loc → Option Int → Option Int → Prop) :
    (L : List (Loc × List (Option Int))) → (∀ e ∈ L, ∃ o ∈ e.2, rel e.1 (g e.1) o) →
      ∃ f ∈ assignments L, ∀ e ∈ L, rel e.1 (g e.1) (f e.1)
  | [], _ => ⟨_, List.mem_singleton_self _, fun _ he => absurd he List.not_mem_nil⟩
  | (l, os) :: rest, h => by
      obtain ⟨f0, hf0, hrest⟩ :=
        exists_assignment g rel rest fun e he => h e (List.mem_cons_of_mem _ he)
      obtain ⟨o, ho, hrel⟩ := h (l, os) (List.mem_cons_self ..)
      refine ⟨fun l' => if l' = l then o else f0 l',
        List.mem_flatMap.mpr ⟨f0, hf0, List.mem_map.mpr ⟨o, ho, rfl⟩⟩, ?_⟩
      intro e he
      by_cases hl : e.1 = l
      · simp only [hl, if_true]
        exact hrel
      · simp only [hl, if_false]
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd rfl hl
        · exact hrest e he

theorem assignments_isSome {l' : Loc} :
    (L : List (Loc × List (Option Int))) → (∀ e ∈ L, e.1 = l' → ∀ o ∈ e.2, o.isSome) →
      ∀ f ∈ assignments L, (f l').isSome
  | [], _, f, hf => by
      rw [assignments, List.mem_singleton] at hf
      subst hf
      rfl
  | (l, os) :: rest, h, f, hf => by
      obtain ⟨f0, hf0, hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hf
      by_cases hl' : l' = l
      · simp only [hl', if_true]
        exact h (l, os) (List.mem_cons_self ..) hl'.symm o ho
      · simp only [hl', if_false]
        exact assignments_isSome rest (fun e he => h e (List.mem_cons_of_mem _ he)) f0 hf0

/-- The readings `locBoundEntails` tries: an option at each location a comparison atom reads. Each
location and each of its literals is listed once, so the readings number the product over the
locations read of twice their distinct literals, plus one. -/
def locAssignments (R : List Loc) (H D : List Predicate) : List (Loc → Option Int) :=
  assignments ((boundLocs (pathAtoms H D)).eraseDups.map fun l =>
    (l, locOptions R (locThresholds (pathAtoms H D) l).eraseDups l))

/-- Decide `LocBoundEntails`: entailment under each reading `locAssignments` lists. -/
def locBoundEntails (R : List Loc) (H D : List Predicate) : Bool :=
  (locAssignments R H D).all fun ns => entailsIn ns H D

theorem locBoundEntails_iff {R : List Loc} {H D : List Predicate} :
    locBoundEntails R H D = true ↔ LocBoundEntails R H D := by
  constructor
  · intro h v ns hcoh hR hH
    -- A listed reading falls among each location's literals as `ns` does, so it reads every atom of
    -- the two sets alike.
    let rel : Loc → Option Int → Option Int → Prop :=
      fun l o o' => ∀ n ∈ locThresholds (pathAtoms H D) l, agreeAt n o o'
    have hex : ∀ e ∈ (boundLocs (pathAtoms H D)).eraseDups.map (fun l =>
        (l, locOptions R (locThresholds (pathAtoms H D) l).eraseDups l)),
        ∃ o ∈ e.2, rel e.1 (ns e.1) o := by
      intro e he
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp he
      cases hm : ns l with
      | none =>
          have hl : l ∉ R := fun hl => by simpa [hm] using hR l hl
          refine ⟨none, by simp [locOptions, hl], fun n _ => ⟨rfl, fun _ _ h => by cases h⟩⟩
      | some m =>
          obtain ⟨c, hc, hct⟩ := exists_candidate m (locThresholds (pathAtoms H D) l).eraseDups
          refine ⟨some c, List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), ?_⟩
          intro n hn
          refine ⟨rfl, fun m' c' hm' hc' => ?_⟩
          cases hm'
          cases hc'
          exact hct n (List.mem_eraseDups.mpr hn)
    obtain ⟨f, hf, hagree⟩ := exists_assignment ns rel _ hex
    have hcongr : ∀ X : List Predicate, (∀ a ∈ X.flatMap Predicate.atoms, a ∈ pathAtoms H D) →
        ∀ a ∈ X.flatMap Predicate.atoms, a.boundIn ns = a.boundIn f := by
      intro X hX a ha
      refine Predicate.boundIn_congr a fun l n hb => ?_
      have hl : l ∈ (boundLocs (pathAtoms H D)).eraseDups :=
        List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨a, hX a ha, by simp [hb]⟩)
      have hn : n ∈ locThresholds (pathAtoms H D) l :=
        List.mem_filterMap.mpr ⟨a, hX a ha, by simp [hb]⟩
      exact hagree (l, _) (List.mem_map.mpr ⟨l, hl, rfl⟩) n hn
    -- The listed reading is taken over `ns`'s own, which keeps it coherent.
    have hHf := allHold_readIn_congr (Predicate.readIn v ns) H
      (hcongr H fun a ha => List.mem_append_left _ ha)
    have hDf := allHold_readIn_congr (Predicate.readIn v ns) D
      (hcongr D fun a ha => List.mem_append_right _ ha)
    rw [Predicate.readIn_readIn] at hHf hDf
    rw [hDf]
    rw [hHf] at hH
    exact entailsIn_iff.mp (List.all_eq_true.mp h f hf) _ (hcoh.readIn f) hH
  · intro h
    refine List.all_eq_true.mpr fun f hf => entailsIn_iff.mpr fun v hc hH => h v f hc ?_ hH
    intro l hl
    refine assignments_isSome _ (fun e he hl' o ho => ?_) f hf
    obtain ⟨l', _, rfl⟩ := List.mem_map.mp he
    simp only at hl'
    subst hl'
    simp only [locOptions, hl, if_true, List.append_nil] at ho
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ho
    rfl

instance (R : List Loc) (H D : List Predicate) : Decidable (LocBoundEntails R H D) :=
  decidable_of_iff _ locBoundEntails_iff

/-! ## Forgetting what reads a dropped path

A join that drops a record field forgets every condition that reads it (`docs/chl-spec.md`,
"Dropping a field drops what reads it"). `Predicate.restrict keep` reads each atom of a predicate
through `and` and `or`, and keeps it where every path it reads is one `keep` holds; an atom it does
not keep counts as `True`. The result is `none` where the whole predicate counts as `True`.

Restriction is a substitution of truth values for atoms chosen by their own spelling: under an
assignment `v`, the restricted predicate holds as the predicate does under `keepingAt keep v`, which
makes every dropped atom true (`Predicate.holds_restrict`). Every statement below is read through
that assignment.
-/

/-- The paths at which a predicate reads the root: each maximal projection chain from the element.
A cast's target refinements read their own element, so they contribute none. -/
def Predicate.readPaths : Predicate → List Path
  | .elem => [[]]
  | .proj a k =>
    match a.asPath with
    | some σ => [σ ++ [k]]
    | none => a.readPaths
  | .unop _ a => a.readPaths
  | .binop _ a b => a.readPaths ++ b.readPaths
  | .app f a => f.readPaths ++ a.readPaths
  | .lam b => b.readPaths
  | .cast v _ => v.readPaths
  | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => []

/-- Whether every path an atom reads is kept. -/
def Predicate.readsOnly (keep : Path → Bool) (a : Predicate) : Bool := a.readPaths.all keep

/-- `p` with every atom reading a path outside `keep` counted as `True`, read through `and` and
`or`; `none` where all of `p` counts as `True`. -/
def Predicate.restrict (keep : Path → Bool) : Predicate → Option Predicate
  | .binop op a b =>
    if op = "and" then
      match a.restrict keep, b.restrict keep with
      | none, r => r
      | some a', none => some a'
      | some a', some b' => some (.binop "and" a' b')
    else if op = "or" then
      match a.restrict keep, b.restrict keep with
      | some a', some b' => some (.binop "or" a' b')
      | _, _ => none
    else if (Predicate.binop op a b).readsOnly keep then some (.binop op a b) else none
  | p => if p.readsOnly keep then some p else none

/-- The assignment a restriction reads through: an atom reading a path outside `keep` holds. -/
def keepingAt (keep : Path → Bool) (v : Predicate → Bool) (a : Predicate) : Bool :=
  if a.readsOnly keep then v a else true

/-- The truth of a restricted predicate, `none` read as `True`. -/
def restrictedHolds (v : Predicate → Bool) : Option Predicate → Bool
  | none => true
  | some p => p.holds v

theorem Predicate.holds_restrict (keep : Path → Bool) (v : Predicate → Bool) :
    (p : Predicate) → restrictedHolds v (p.restrict keep) = p.holds (keepingAt keep v)
  | .binop op a b => by
    have ha := Predicate.holds_restrict keep v a
    have hb := Predicate.holds_restrict keep v b
    by_cases hand : op = "and"
    · subst hand
      simp only [Predicate.restrict, if_true, Predicate.holds]
      rcases hra : a.restrict keep with _ | a' <;> rcases hrb : b.restrict keep with _ | b' <;>
        rw [hra] at ha <;> rw [hrb] at hb <;>
        simp_all [restrictedHolds, Predicate.holds]
    · by_cases hor : op = "or"
      · subst hor
        simp only [Predicate.restrict, if_neg hand, if_true, Predicate.holds]
        rcases hra : a.restrict keep with _ | a' <;> rcases hrb : b.restrict keep with _ | b' <;>
          rw [hra] at ha <;> rw [hrb] at hb <;>
          simp_all [restrictedHolds, Predicate.holds]
      · simp only [Predicate.restrict, if_neg hand, if_neg hor, Predicate.holds, keepingAt]
        split <;> simp_all [restrictedHolds, Predicate.holds]
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => by
    simp only [Predicate.restrict, Predicate.holds, keepingAt]
    split <;> simp_all [restrictedHolds, Predicate.holds]

/-- `and` and `or` are monotone: an assignment true on more atoms makes more predicates true. -/
theorem Predicate.holds_mono {v w : Predicate → Bool} (hvw : ∀ a, v a = true → w a = true) :
    (p : Predicate) → p.holds v = true → p.holds w = true
  | .binop op a b => by
    have ha := Predicate.holds_mono hvw a
    have hb := Predicate.holds_mono hvw b
    unfold Predicate.holds
    split
    · simp only [Bool.and_eq_true]
      exact fun h => ⟨ha h.1, hb h.2⟩
    · split
      · simp only [Bool.or_eq_true]
        exact fun h => h.elim (fun h => .inl (ha h)) (fun h => .inr (hb h))
      · exact hvw _
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => hvw _

theorem Predicate.allHold_mono {v w : Predicate → Bool} (hvw : ∀ a, v a = true → w a = true)
    {ps : List Predicate} (h : Predicate.allHold v ps = true) : Predicate.allHold w ps = true := by
  rw [Predicate.allHold_iff] at h ⊢
  exact fun p hp => Predicate.holds_mono hvw p (h p hp)

/-- Restriction only forgets: `keepingAt` is true wherever `v` is. -/
theorem keepingAt_ge (keep : Path → Bool) (v : Predicate → Bool) (a : Predicate)
    (h : v a = true) : keepingAt keep v a = true := by
  unfold keepingAt
  split <;> simp [h]

/-- Restricting twice keeps what both restrictions keep. -/
theorem keepingAt_keepingAt (keep keep' : Path → Bool) (v : Predicate → Bool) :
    keepingAt keep (keepingAt keep' v) = keepingAt (fun π => keep π && keep' π) v := by
  funext a
  have hall : a.readPaths.all (fun π => keep π && keep' π) =
      (a.readPaths.all keep && a.readPaths.all keep') := by
    induction a.readPaths with
    | nil => rfl
    | cons π ps ih =>
      simp only [List.all_cons, ih]
      cases keep π <;> cases keep' π <;> simp
  unfold keepingAt Predicate.readsOnly
  rw [hall]
  cases a.readPaths.all keep <;> cases a.readPaths.all keep' <;> simp

/-- Keeping every path keeps every atom. -/
theorem keepingAt_all (v : Predicate → Bool) : keepingAt (fun _ => true) v = v := by
  funext a
  simp [keepingAt, Predicate.readsOnly]

/-- An assignment reads a restriction to `keep` as it reads one to a wider `keep'`, where it already
makes every atom outside `keep` true. -/
theorem keepingAt_of_wider {keep keep' : Path → Bool} (hk : ∀ π, keep π = true → keep' π = true)
    (v : Predicate → Bool) : keepingAt keep (keepingAt keep' v) = keepingAt keep v := by
  rw [keepingAt_keepingAt]
  congr 1
  funext π
  cases h : keep π
  · rfl
  · simp [hk π h]

/-! ## Rows

A product records, for each value its type was joined from, that value's description read at the
product's paths: one **row**, a conjunction. Its rows read as their disjunction (`rowsHold`). A
positive merge appends two products' rows, and a negative one pairs them (`conjProd`).

Rows compare by containment with each conjunct read as an atom (`rowsEntail`): a row containing
another row implies it under every assignment. The comparison is sound for the disjunction's truth
(`rowsHold_of_rowsEntail`) and depends on no theory. A restriction substitutes truth values for
atoms, so it reads two comparable row lists alike.
-/

/-- Rows read as the disjunction of their conjunctions. -/
def rowsHold (v : Predicate → Bool) (L : List (List Predicate)) : Bool :=
  L.any (Predicate.allHold v)

/-- Every row of `L₁` contains a row of `L₂`, each conjunct read as an atom. -/
def rowsEntail (L₁ L₂ : List (List Predicate)) : Bool :=
  L₁.all fun h => L₂.any fun d => d.all (h.contains ·)

/-- Rows entail each other. -/
def rowsEquiv (L₁ L₂ : List (List Predicate)) : Bool := rowsEntail L₁ L₂ && rowsEntail L₂ L₁

theorem rowsEntail_iff {L₁ L₂ : List (List Predicate)} :
    rowsEntail L₁ L₂ = true ↔ ∀ h ∈ L₁, ∃ d ∈ L₂, ∀ a ∈ d, a ∈ h := by
  simp [rowsEntail, List.all_eq_true, List.any_eq_true]

theorem rowsHold_iff {v : Predicate → Bool} {L : List (List Predicate)} :
    rowsHold v L = true ↔ ∃ h ∈ L, Predicate.allHold v h = true := by
  simp [rowsHold, List.any_eq_true]

theorem rowsHold_of_rowsEntail {L₁ L₂ : List (List Predicate)} (h : rowsEntail L₁ L₂ = true)
    {v : Predicate → Bool} (h1 : rowsHold v L₁ = true) : rowsHold v L₂ = true := by
  obtain ⟨r, hr, hrv⟩ := rowsHold_iff.mp h1
  obtain ⟨d, hd, hdr⟩ := rowsEntail_iff.mp h r hr
  refine rowsHold_iff.mpr ⟨d, hd, ?_⟩
  rw [Predicate.allHold_iff] at hrv ⊢
  exact fun a ha => hrv a (hdr a ha)

theorem rowsHold_append (v : Predicate → Bool) (L₁ L₂ : List (List Predicate)) :
    rowsHold v (L₁ ++ L₂) = (rowsHold v L₁ || rowsHold v L₂) := by
  simp [rowsHold, List.any_append]

theorem rowsHold_conjProd (v : Predicate → Bool) (L₁ L₂ : List (List Predicate)) :
    rowsHold v (conjProd L₁ L₂) = (rowsHold v L₁ && rowsHold v L₂) := by
  have h : Predicate.allHold v = fun c => c.all (·.holds v) := rfl
  simp only [rowsHold, h]
  exact any_conjProd (·.holds v) L₁ L₂

theorem rowsHold_mono {v w : Predicate → Bool} (hvw : ∀ a, v a = true → w a = true)
    {L : List (List Predicate)} (h : rowsHold v L = true) : rowsHold w L = true := by
  obtain ⟨r, hr, hrv⟩ := rowsHold_iff.mp h
  exact rowsHold_iff.mpr ⟨r, hr, Predicate.allHold_mono hvw hrv⟩

theorem rowsEntail_refl (L : List (List Predicate)) : rowsEntail L L = true :=
  rowsEntail_iff.mpr fun h hh => ⟨h, hh, fun _ ha => ha⟩

theorem rowsEntail_trans {L₁ L₂ L₃ : List (List Predicate)} (h12 : rowsEntail L₁ L₂ = true)
    (h23 : rowsEntail L₂ L₃ = true) : rowsEntail L₁ L₃ = true := by
  rw [rowsEntail_iff] at h12 h23 ⊢
  intro h hh
  obtain ⟨d, hd, hdh⟩ := h12 h hh
  obtain ⟨e, he, hed⟩ := h23 d hd
  exact ⟨e, he, fun a ha => hdh a (hed a ha)⟩

theorem rowsEquiv_refl (L : List (List Predicate)) : rowsEquiv L L = true := by
  simp [rowsEquiv, rowsEntail_refl]

theorem rowsEquiv_symm {L₁ L₂ : List (List Predicate)} (h : rowsEquiv L₁ L₂ = true) :
    rowsEquiv L₂ L₁ = true := by
  simp only [rowsEquiv, Bool.and_eq_true] at h ⊢
  exact ⟨h.2, h.1⟩

theorem rowsEquiv_trans {L₁ L₂ L₃ : List (List Predicate)} (h12 : rowsEquiv L₁ L₂ = true)
    (h23 : rowsEquiv L₂ L₃ = true) : rowsEquiv L₁ L₃ = true := by
  simp only [rowsEquiv, Bool.and_eq_true] at h12 h23 ⊢
  exact ⟨rowsEntail_trans h12.1 h23.1, rowsEntail_trans h23.2 h12.2⟩

theorem rowsEntail_append_left {L₁ L₂ M : List (List Predicate)} :
    rowsEntail (L₁ ++ L₂) M = (rowsEntail L₁ M && rowsEntail L₂ M) := by
  simp [rowsEntail, List.all_append]

theorem rowsEntail_append_of_left {L M₁ M₂ : List (List Predicate)} (h : rowsEntail L M₁ = true) :
    rowsEntail L (M₁ ++ M₂) = true := by
  rw [rowsEntail_iff] at h ⊢
  intro r hr
  obtain ⟨d, hd, hdr⟩ := h r hr
  exact ⟨d, List.mem_append_left _ hd, hdr⟩

theorem rowsEntail_append_of_right {L M₁ M₂ : List (List Predicate)} (h : rowsEntail L M₂ = true) :
    rowsEntail L (M₁ ++ M₂) = true := by
  rw [rowsEntail_iff] at h ⊢
  intro r hr
  obtain ⟨d, hd, hdr⟩ := h r hr
  exact ⟨d, List.mem_append_right _ hd, hdr⟩

/-- Appending is commutative, associative and idempotent up to `rowsEquiv`. -/
theorem rowsEquiv_append_comm (L₁ L₂ : List (List Predicate)) :
    rowsEquiv (L₁ ++ L₂) (L₂ ++ L₁) = true := by
  simp only [rowsEquiv, rowsEntail_append_left, Bool.and_eq_true]
  exact ⟨⟨rowsEntail_append_of_right (rowsEntail_refl _),
      rowsEntail_append_of_left (rowsEntail_refl _)⟩,
    ⟨rowsEntail_append_of_right (rowsEntail_refl _), rowsEntail_append_of_left (rowsEntail_refl _)⟩⟩

theorem rowsEquiv_append_assoc (L₁ L₂ L₃ : List (List Predicate)) :
    rowsEquiv ((L₁ ++ L₂) ++ L₃) (L₁ ++ (L₂ ++ L₃)) = true := by
  rw [List.append_assoc]
  exact rowsEquiv_refl _

theorem rowsEquiv_append_self (L : List (List Predicate)) : rowsEquiv (L ++ L) L = true := by
  simp only [rowsEquiv, rowsEntail_append_left, Bool.and_eq_true, rowsEntail_refl, and_self,
    true_and]
  exact rowsEntail_append_of_left (rowsEntail_refl _)

theorem rowsEquiv_append_congr {L₁ L₁' L₂ L₂' : List (List Predicate)}
    (h1 : rowsEquiv L₁ L₁' = true) (h2 : rowsEquiv L₂ L₂' = true) :
    rowsEquiv (L₁ ++ L₂) (L₁' ++ L₂') = true := by
  simp only [rowsEquiv, rowsEntail_append_left, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨rowsEntail_append_of_left h1.1, rowsEntail_append_of_right h2.1⟩,
    ⟨rowsEntail_append_of_left h1.2, rowsEntail_append_of_right h2.2⟩⟩

/-- A row of a pairing contains a row of each operand. -/
theorem rowsEntail_conjProd_left (L₁ L₂ : List (List Predicate)) :
    rowsEntail (conjProd L₁ L₂) L₁ = true := by
  rw [rowsEntail_iff]
  intro r hr
  obtain ⟨x, hx, y, _, rfl⟩ := mem_conjProd.mp hr
  exact ⟨x, hx, fun a ha => List.mem_append_left _ ha⟩

theorem rowsEntail_conjProd_right (L₁ L₂ : List (List Predicate)) :
    rowsEntail (conjProd L₁ L₂) L₂ = true := by
  rw [rowsEntail_iff]
  intro r hr
  obtain ⟨x, _, y, hy, rfl⟩ := mem_conjProd.mp hr
  exact ⟨y, hy, fun a ha => List.mem_append_right _ ha⟩

/-- A pairing is entailed by what entails both operands, row by row. -/
theorem rowsEntail_conjProd_of {L M₁ M₂ : List (List Predicate)}
    (h : ∀ r ∈ L, ∃ x ∈ M₁, ∃ y ∈ M₂, ∀ a ∈ x ++ y, a ∈ r) :
    rowsEntail L (conjProd M₁ M₂) = true := by
  rw [rowsEntail_iff]
  intro r hr
  obtain ⟨x, hx, y, hy, hxy⟩ := h r hr
  exact ⟨x ++ y, mem_conjProd.mpr ⟨x, hx, y, hy, rfl⟩, hxy⟩

theorem rowsEquiv_conjProd_comm (L₁ L₂ : List (List Predicate)) :
    rowsEquiv (conjProd L₁ L₂) (conjProd L₂ L₁) = true := by
  have h : ∀ A B : List (List Predicate), rowsEntail (conjProd A B) (conjProd B A) = true := by
    intro A B
    refine rowsEntail_conjProd_of fun r hr => ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_conjProd.mp hr
    refine ⟨y, hy, x, hx, fun a ha => ?_⟩
    simp only [List.mem_append] at ha ⊢
    exact ha.symm
  simp [rowsEquiv, h]

theorem rowsEquiv_conjProd_assoc (L₁ L₂ L₃ : List (List Predicate)) :
    rowsEquiv (conjProd (conjProd L₁ L₂) L₃) (conjProd L₁ (conjProd L₂ L₃)) = true := by
  simp only [rowsEquiv, Bool.and_eq_true]
  constructor
  · refine rowsEntail_conjProd_of fun r hr => ?_
    obtain ⟨xy, hxy, z, hz, rfl⟩ := mem_conjProd.mp hr
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_conjProd.mp hxy
    exact ⟨x, hx, y ++ z, mem_conjProd.mpr ⟨y, hy, z, hz, rfl⟩, fun a ha => by
      simp only [List.mem_append, or_assoc] at ha ⊢
      exact ha⟩
  · refine rowsEntail_conjProd_of fun r hr => ?_
    obtain ⟨x, hx, yz, hyz, rfl⟩ := mem_conjProd.mp hr
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_conjProd.mp hyz
    exact ⟨x ++ y, mem_conjProd.mpr ⟨x, hx, y, hy, rfl⟩, z, hz, fun a ha => by
      simp only [List.mem_append, or_assoc] at ha ⊢
      exact ha⟩

theorem rowsEquiv_conjProd_self (L : List (List Predicate)) :
    rowsEquiv (conjProd L L) L = true := by
  simp only [rowsEquiv, Bool.and_eq_true, rowsEntail_conjProd_left, true_and]
  refine rowsEntail_conjProd_of fun r hr => ⟨r, hr, r, hr, fun a ha => ?_⟩
  simp only [List.mem_append, or_self] at ha
  exact ha

theorem rowsEquiv_conjProd_congr {L₁ L₁' L₂ L₂' : List (List Predicate)}
    (h1 : rowsEquiv L₁ L₁' = true) (h2 : rowsEquiv L₂ L₂' = true) :
    rowsEquiv (conjProd L₁ L₂) (conjProd L₁' L₂') = true := by
  have one : ∀ {A A' B B' : List (List Predicate)}, rowsEntail A A' = true →
      rowsEntail B B' = true → rowsEntail (conjProd A B) (conjProd A' B') = true := by
    intro A A' B B' hA hB
    rw [rowsEntail_iff] at hA hB
    refine rowsEntail_conjProd_of fun r hr => ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_conjProd.mp hr
    obtain ⟨x', hx', hxx⟩ := hA x hx
    obtain ⟨y', hy', hyy⟩ := hB y hy
    exact ⟨x', hx', y', hy', fun a ha => by
      simp only [List.mem_append] at ha ⊢
      exact ha.elim (fun h => .inl (hxx a h)) (fun h => .inr (hyy a h))⟩
  simp only [rowsEquiv, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨one h1.1 h2.1, one h1.2 h2.2⟩

/-- Keeping fewer paths makes more atoms true. -/
theorem keepingAt_mono_keep {keep keep' : Path → Bool}
    (hk : ∀ π, keep' π = true → keep π = true) (v : Predicate → Bool) (a : Predicate)
    (h : keepingAt keep v a = true) : keepingAt keep' v a = true := by
  unfold keepingAt at h ⊢
  by_cases h' : a.readsOnly keep' = true
  · have hw : a.readsOnly keep = true := by
      simp only [Predicate.readsOnly, List.all_eq_true] at h' ⊢
      exact fun π hπ => hk π (h' π hπ)
    simpa [h', hw] using h
  · simp [h']

/-! ## Writing rows as refinements

A product's materialized type carries its rows as refinements (`rowsRefinements`). The rows are
read through the product's tree (`Predicate.restrict`), and the description `F` its fields' types
already give is taken out: a conjunct that is a member of `F` is dropped, a row containing another
row is dropped (`minimalRows`), and the rows are dropped whole where `F` entails their disjunction
propositionally. What remains is one row's conjuncts, or the disjunction of the rows. Under an
assignment satisfying `F`, the refinements hold exactly where the restricted rows do
(`rowsRefinements_of_rowsHold`, `rowsHold_of_rowsRefinements`).
-/

/-- `p and q₁ and …`, nested to the right. -/
def Predicate.andOf : Predicate → List Predicate → Predicate
  | p, [] => p
  | p, q :: qs => .binop "and" p (Predicate.andOf q qs)

/-- `p or q₁ or …`, nested to the right. -/
def Predicate.orOf : Predicate → List Predicate → Predicate
  | p, [] => p
  | p, q :: qs => .binop "or" p (Predicate.orOf q qs)

theorem Predicate.holds_andOf (v : Predicate → Bool) :
    (p : Predicate) → (qs : List Predicate) →
      (Predicate.andOf p qs).holds v = Predicate.allHold v (p :: qs)
  | p, [] => by simp [Predicate.andOf, Predicate.allHold]
  | p, q :: qs => by
    have ih := Predicate.holds_andOf v q qs
    simp only [Predicate.andOf, Predicate.holds, if_true] at ih ⊢
    rw [ih]
    simp [Predicate.allHold]

theorem Predicate.holds_orOf (v : Predicate → Bool) :
    (p : Predicate) → (qs : List Predicate) →
      (Predicate.orOf p qs).holds v = (p :: qs).any (·.holds v)
  | p, [] => by simp [Predicate.orOf]
  | p, q :: qs => by
    have ih := Predicate.holds_orOf v q qs
    have hne : ("or" = "and") = False := by simp
    simp only [Predicate.orOf, Predicate.holds, hne, if_false, if_true] at ih ⊢
    rw [ih]
    simp

/-- One row, as a predicate: the conjunction of its conjuncts. -/
def rowPredicate : List Predicate → List Predicate
  | [] => []
  | q :: qs => [Predicate.andOf q qs]

/-- Whether every conjunct of `r` is one of `r'`. -/
def rowSub (r r' : List Predicate) : Bool := r.all (r'.contains ·)

/-- The rows no other row is contained in: a row containing another implies it, so the
disjunction keeps its truth (`rowsHold_minimalRows`). -/
def minimalRows : List (List Predicate) → List (List Predicate)
  | [] => []
  | r :: rs =>
    let rest := minimalRows rs
    if rest.any (rowSub · r) then rest
    else r :: rest.filter (fun r' => !rowSub r r')

theorem allHold_of_rowSub {v : Predicate → Bool} {r r' : List Predicate}
    (h : rowSub r r' = true) (h' : Predicate.allHold v r' = true) :
    Predicate.allHold v r = true := by
  simp only [rowSub, List.all_eq_true, List.contains_iff_mem] at h
  rw [Predicate.allHold_iff] at h' ⊢
  exact fun a ha => h' a (h a ha)

theorem rowsHold_minimalRows (v : Predicate → Bool) :
    (L : List (List Predicate)) → rowsHold v (minimalRows L) = rowsHold v L
  | [] => rfl
  | r :: rs => by
    have ih := rowsHold_minimalRows v rs
    simp only [minimalRows]
    split
    · rename_i hsub
      obtain ⟨m, hm, hmr⟩ := List.any_eq_true.mp hsub
      rw [ih]
      simp only [rowsHold, List.any_cons]
      cases hr : Predicate.allHold v r
      · rfl
      · have := allHold_of_rowSub hmr hr
        have : rowsHold v rs = true := by
          rw [← ih]
          exact rowsHold_iff.mpr ⟨m, hm, this⟩
        simpa [rowsHold] using this
    · simp only [rowsHold, List.any_cons]
      cases hr : Predicate.allHold v r
      · simp only [Bool.false_or]
        rw [← rowsHold, ← rowsHold, ← ih]
        simp only [rowsHold, List.any_filter]
        congr 1
        funext r'
        cases hs : rowSub r r'
        · simp
        · simp only [Bool.not_true, Bool.false_and]
          cases h' : Predicate.allHold v r'
          · rfl
          · rw [allHold_of_rowSub hs h'] at hr
            cases hr
      · rfl

theorem minimalRows_ne_nil : {L : List (List Predicate)} → L ≠ [] → minimalRows L ≠ []
  | r :: rs, _ => by
    simp only [minimalRows]
    split
    · rename_i hsub
      intro h
      rw [h] at hsub
      simp at hsub
    · simp

/-- Rows as one predicate, the disjunction of their conjunctions; nothing for no rows. Every row is
nonempty where it is read (`allHold_rowsPredicate`). -/
def rowsPredicate (rows : List (List Predicate)) : List Predicate :=
  match rows.flatMap rowPredicate with
  | [] => []
  | q :: qs => [Predicate.orOf q qs]

/-- The rows of `L` read through the paths `keep` names, without the members of `F`, before
`minimalRows`. -/
def restrictRows (keep : Path → Bool) (F : List Predicate) (L : List (List Predicate)) :
    List (List Predicate) :=
  L.map fun row => ((row.filterMap (·.restrict keep)).filter (fun q => !F.contains q)).eraseDups

/-- The refinements a product's rows `L` give it, read through the paths `keep` names, beside the
description `F` its fields' types give. -/
def rowsRefinements (keep : Path → Bool) (F : List Predicate) (L : List (List Predicate)) :
    List Predicate :=
  let rows := minimalRows (restrictRows keep F L)
  if rows.any (·.isEmpty) || propEntails F (rowsPredicate rows) then []
  else match rows with
    | [r] => r
    | _ => rowsPredicate rows

theorem allHold_rowPredicate (v : Predicate → Bool) :
    (r : List Predicate) → r ≠ [] → Predicate.allHold v (rowPredicate r) = Predicate.allHold v r
  | q :: qs, _ => by
    simp [rowPredicate, Predicate.allHold, Predicate.holds_andOf]

theorem allHold_rowsPredicate (v : Predicate → Bool) {rows : List (List Predicate)}
    (hne : rows ≠ []) (hrows : ∀ r ∈ rows, r ≠ []) :
    Predicate.allHold v (rowsPredicate rows) = rowsHold v rows := by
  have hflat : ∀ (rs : List (List Predicate)), (∀ r ∈ rs, r ≠ []) →
      (rs.flatMap rowPredicate).any (·.holds v) = rowsHold v rs := by
    intro rs hrs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have hr := allHold_rowPredicate v r (hrs r (by simp))
      simp only [List.flatMap_cons, List.any_append, rowsHold, List.any_cons]
      rw [ih (fun r' hr' => hrs r' (by simp [hr']))]
      congr 1
      obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil (hrs r (by simp))
      simpa [rowPredicate, Predicate.allHold] using hr
  unfold rowsPredicate
  split
  · rename_i hnil
    obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil (hrows r (by simp))
    simp [rowPredicate] at hnil
  · rename_i q qs hqs
    rw [← hflat rows hrows, hqs]
    simp [Predicate.allHold, Predicate.holds_orOf]

/-- A row of `L` holding under the restricted assignment holds, restricted. -/
theorem rowsHold_restrictRows {keep : Path → Bool} {F : List Predicate} {v : Predicate → Bool}
    {L : List (List Predicate)} (h : rowsHold (keepingAt keep v) L = true) :
    rowsHold v (restrictRows keep F L) = true := by
  obtain ⟨row, hrow, hv⟩ := rowsHold_iff.mp h
  refine rowsHold_iff.mpr ⟨_, List.mem_map_of_mem hrow, ?_⟩
  rw [Predicate.allHold_iff] at hv ⊢
  intro q hq
  have hq' := (List.mem_filter.mp (List.mem_eraseDups.mp hq)).1
  obtain ⟨c, hc, hcq⟩ := List.mem_filterMap.mp hq'
  have := Predicate.holds_restrict keep v c
  rw [hcq] at this
  simpa [restrictedHolds, hv c hc] using this

/-- Where `F` holds, a row restricted and holding holds of the restricted assignment. -/
theorem rowsHold_of_restrictRows {keep : Path → Bool} {F : List Predicate} {v : Predicate → Bool}
    (hF : Predicate.allHold v F = true) {L : List (List Predicate)}
    (h : rowsHold v (restrictRows keep F L) = true) : rowsHold (keepingAt keep v) L = true := by
  obtain ⟨row', hrow', hv⟩ := rowsHold_iff.mp h
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hrow'
  refine rowsHold_iff.mpr ⟨row, hrow, ?_⟩
  rw [Predicate.allHold_iff] at hv hF ⊢
  intro c hc
  have hr := Predicate.holds_restrict keep v c
  cases hcq : c.restrict keep with
  | none => rw [hcq] at hr; simpa [restrictedHolds] using hr.symm
  | some q =>
    rw [hcq] at hr
    rw [← hr]
    simp only [restrictedHolds]
    by_cases hqF : F.contains q = true
    · exact hF q (List.contains_iff_mem.mp hqF)
    · refine hv q (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨?_, by simpa using hqF⟩))
      exact List.mem_filterMap.mpr ⟨c, hc, hcq⟩

/-- Restricted rows that hold give the refinements. -/
theorem rowsRefinements_of_rowsHold {keep : Path → Bool} {F : List Predicate}
    {v : Predicate → Bool} {L : List (List Predicate)} (h : rowsHold (keepingAt keep v) L = true) :
    Predicate.allHold v (rowsRefinements keep F L) = true := by
  have hrows : rowsHold v (minimalRows (restrictRows keep F L)) = true := by
    rw [rowsHold_minimalRows]
    exact rowsHold_restrictRows h
  unfold rowsRefinements
  generalize minimalRows (restrictRows keep F L) = rows at hrows ⊢
  dsimp only
  by_cases hc : ((rows.any fun x => x.isEmpty) || propEntails F (rowsPredicate rows)) = true
  · rw [if_pos hc]
    rfl
  · rw [if_neg hc]
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    have hne : ∀ r ∈ rows, r ≠ [] := fun r hr he => by
      have := List.any_eq_false.mp hc.1 r hr
      simp [he] at this
    split
    · simpa [rowsHold] using hrows
    · rw [allHold_rowsPredicate v (by rintro rfl; simp [rowsHold] at hrows) hne]
      exact hrows

/-- Where `F` holds, the refinements of nonempty rows give the restricted rows. -/
theorem rowsHold_of_rowsRefinements {keep : Path → Bool} {F : List Predicate}
    {v : Predicate → Bool} {L : List (List Predicate)} (hL : L ≠ [])
    (hF : Predicate.allHold v F = true)
    (h : Predicate.allHold v (rowsRefinements keep F L) = true) :
    rowsHold (keepingAt keep v) L = true := by
  apply rowsHold_of_restrictRows hF
  rw [← rowsHold_minimalRows]
  have hne : minimalRows (restrictRows keep F L) ≠ [] :=
    minimalRows_ne_nil (by simpa [restrictRows] using hL)
  unfold rowsRefinements at h
  generalize minimalRows (restrictRows keep F L) = rows at h hne ⊢
  by_cases hemp : rows.any (·.isEmpty) = true
  · obtain ⟨r, hr, he⟩ := List.any_eq_true.mp hemp
    exact rowsHold_iff.mpr ⟨r, hr, by simp [List.isEmpty_iff.mp he, Predicate.allHold]⟩
  · have hnr : ∀ r ∈ rows, r ≠ [] := fun r hr he => by
      exact hemp (List.any_eq_true.mpr ⟨r, hr, by simp [he]⟩)
    by_cases hent : propEntails F (rowsPredicate rows) = true
    · have := (propEntails_iff.mp hent) v hF
      rwa [allHold_rowsPredicate v hne hnr] at this
    · dsimp only at h
      rw [if_neg (by simp only [Bool.or_eq_true, not_or]; exact ⟨hemp, hent⟩)] at h
      split at h
      · simpa [rowsHold] using h
      · rwa [allHold_rowsPredicate v hne hnr] at h

/-- A product's refinements give another's where the other's rows hold wherever these do, read
through no more paths. The rows of the first are nonempty, and its description `F` holds. -/
theorem rowsRefinements_of_rowsRefinements {keep keep' : Path → Bool} {F F' : List Predicate}
    {L L' : List (List Predicate)} (hk : ∀ π, keep' π = true → keep π = true) (hL : L ≠ [])
    (hLL : ∀ w, rowsHold w L = true → rowsHold w L' = true) {v : Predicate → Bool}
    (hF : Predicate.allHold v F = true)
    (h : Predicate.allHold v (rowsRefinements keep F L) = true) :
    Predicate.allHold v (rowsRefinements keep' F' L') = true :=
  rowsRefinements_of_rowsHold
    (rowsHold_mono (keepingAt_mono_keep hk v) (hLL _ (rowsHold_of_rowsRefinements hL hF h)))

/-! ## Restricting rows to a tree

A positive merge of two products restricts both sides' rows to the merged product's tree before it
appends them (`CompactTy.merge`), so a product's rows read only paths of its own tree
(`CompactTy.wellFormed`). The lemmas below are the laws of that restriction on spelling: a predicate
reading only kept paths restricts to itself, what a restriction keeps reads only kept paths,
restriction reads `keep` only at the paths the predicate reads, and restricting twice restricts to
the paths both restrictions keep. `rowsEquiv` compares rows by their conjuncts, so each law carries
over to it.
-/

theorem Predicate.readsOnly_binop (keep : Path → Bool) (op : String) (a b : Predicate) :
    (Predicate.binop op a b).readsOnly keep = (a.readsOnly keep && b.readsOnly keep) := by
  simp only [Predicate.readsOnly, Predicate.readPaths, List.all_append]

theorem Predicate.readsOnly_and (keep keep' : Path → Bool) (p : Predicate) :
    p.readsOnly (fun π => keep π && keep' π) = (p.readsOnly keep && p.readsOnly keep') := by
  simp only [Predicate.readsOnly]
  generalize p.readPaths = ps
  induction ps with
  | nil => rfl
  | cons π ps ih =>
    simp only [List.all_cons, ih]
    cases keep π <;> cases keep' π <;> simp

/-- A predicate reading only kept paths restricts to itself. -/
theorem Predicate.restrict_of_readsOnly (keep : Path → Bool) :
    (p : Predicate) → p.readsOnly keep = true → p.restrict keep = some p
  | .binop op a b, h => by
    rw [Predicate.readsOnly_binop, Bool.and_eq_true] at h
    have ha := Predicate.restrict_of_readsOnly keep a h.1
    have hb := Predicate.restrict_of_readsOnly keep b h.2
    by_cases hand : op = "and"
    · subst hand
      simp only [Predicate.restrict, ↓reduceIte, ha, hb]
    · by_cases hor : op = "or"
      · subst hor
        simp only [Predicate.restrict, if_neg hand, ↓reduceIte, ha, hb]
      · simp only [Predicate.restrict, if_neg hand, if_neg hor, Predicate.readsOnly_binop, h.1, h.2,
          Bool.and_self, ↓reduceIte]
  | .elem, h | .var _, h | .piBound _, h | .litInt _, h | .litBool _, h | .litStr _, h
  | .litUnit, h | .unop _ _, h | .proj _ _, h | .app _ _, h | .lam _, h | .boundVar _, h
  | .cast _ _, h => by
    simp only [Predicate.restrict, h, ↓reduceIte]

/-- What a restriction keeps reads only kept paths. -/
theorem Predicate.readsOnly_of_restrict (keep : Path → Bool) :
    (p : Predicate) → ∀ {q : Predicate}, p.restrict keep = some q → q.readsOnly keep = true
  | .binop op a b, q, h => by
    have ha := @Predicate.readsOnly_of_restrict keep a
    have hb := @Predicate.readsOnly_of_restrict keep b
    by_cases hand : op = "and"
    · subst hand
      simp only [Predicate.restrict, ↓reduceIte] at h
      rcases hra : a.restrict keep with _ | a' <;> rcases hrb : b.restrict keep with _ | b' <;>
        rw [hra, hrb] at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      · exact hb (h ▸ hrb)
      · exact ha (h ▸ hra)
      · subst h
        rw [Predicate.readsOnly_binop, ha hra, hb hrb, Bool.and_self]
    · by_cases hor : op = "or"
      · subst hor
        simp only [Predicate.restrict, if_neg hand, ↓reduceIte] at h
        rcases hra : a.restrict keep with _ | a' <;> rcases hrb : b.restrict keep with _ | b' <;>
          rw [hra, hrb] at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
        subst h
        rw [Predicate.readsOnly_binop, ha hra, hb hrb, Bool.and_self]
      · simp only [Predicate.restrict, if_neg hand, if_neg hor] at h
        split at h
        · cases h
          assumption
        · cases h
  | .elem, q, h | .var _, q, h | .piBound _, q, h | .litInt _, q, h | .litBool _, q, h
  | .litStr _, q, h | .litUnit, q, h | .unop _ _, q, h | .proj _ _, q, h | .app _ _, q, h
  | .lam _, q, h | .boundVar _, q, h | .cast _ _, q, h => by
    simp only [Predicate.restrict] at h
    split at h
    · cases h
      assumption
    · cases h

theorem Predicate.readsOnly_mono {keep keep' : Path → Bool}
    (hk : ∀ π, keep π = true → keep' π = true) {q : Predicate} (h : q.readsOnly keep = true) :
    q.readsOnly keep' = true := by
  simp only [Predicate.readsOnly, List.all_eq_true] at h ⊢
  exact fun π hπ => hk π (h π hπ)

theorem Predicate.readsOnly_congr {keep keep' : Path → Bool} {p : Predicate}
    (h : ∀ π ∈ p.readPaths, keep π = keep' π) : p.readsOnly keep = p.readsOnly keep' := by
  apply Bool.eq_iff_iff.mpr
  simp only [Predicate.readsOnly, List.all_eq_true]
  exact ⟨fun h' π hπ => by rw [← h π hπ]; exact h' π hπ,
    fun h' π hπ => by rw [h π hπ]; exact h' π hπ⟩

/-- Restriction reads `keep` only at the paths the predicate reads. -/
theorem Predicate.restrict_congr {keep keep' : Path → Bool} :
    (p : Predicate) → (∀ π ∈ p.readPaths, keep π = keep' π) →
      p.restrict keep = p.restrict keep'
  | .binop op a b, h => by
    have hab : (∀ π ∈ a.readPaths, keep π = keep' π) ∧ (∀ π ∈ b.readPaths, keep π = keep' π) := by
      simp only [Predicate.readPaths, List.mem_append] at h
      exact ⟨fun π hπ => h π (.inl hπ), fun π hπ => h π (.inr hπ)⟩
    have ha := Predicate.restrict_congr a hab.1
    have hb := Predicate.restrict_congr b hab.2
    have hro := Predicate.readsOnly_congr h
    simp only [Predicate.restrict, ha, hb, hro]
  | .elem, h | .var _, h | .piBound _, h | .litInt _, h | .litBool _, h | .litStr _, h
  | .litUnit, h | .unop _ _, h | .proj _ _, h | .app _ _, h | .lam _, h | .boundVar _, h
  | .cast _ _, h => by
    simp only [Predicate.restrict, Predicate.readsOnly_congr h]

/-- A predicate counting as `True` under a restriction counts as `True` under a narrower one. -/
theorem Predicate.restrict_eq_none_mono {keep keep' : Path → Bool}
    (hk : ∀ π, keep π = true → keep' π = true) :
    (p : Predicate) → p.restrict keep' = none → p.restrict keep = none
  | .binop op a b, h => by
    have ha := Predicate.restrict_eq_none_mono hk a
    have hb := Predicate.restrict_eq_none_mono hk b
    by_cases hand : op = "and"
    · subst hand
      simp only [Predicate.restrict, ↓reduceIte] at h ⊢
      rcases hra : a.restrict keep' with _ | a' <;> rcases hrb : b.restrict keep' with _ | b' <;>
        rw [hra, hrb] at h <;> simp only [reduceCtorEq] at h
      rw [ha hra, hb hrb]
    · by_cases hor : op = "or"
      · subst hor
        simp only [Predicate.restrict, if_neg hand, ↓reduceIte] at h ⊢
        rcases hra : a.restrict keep' with _ | a'
        · rw [ha hra]
        · rcases hrb : b.restrict keep' with _ | b'
          · rw [hb hrb]
            rcases a.restrict keep with _ | _ <;> rfl
          · rw [hra, hrb] at h
            cases h
      · simp only [Predicate.restrict, if_neg hand, if_neg hor] at h ⊢
        split at h
        · cases h
        · rename_i hn
          have hw : (Predicate.binop op a b).readsOnly keep = false := by
            cases hw : (Predicate.binop op a b).readsOnly keep
            · rfl
            · exact absurd (Predicate.readsOnly_mono hk hw) hn
          simp only [hw, Bool.false_eq_true, ↓reduceIte]
  | .elem, h | .var _, h | .piBound _, h | .litInt _, h | .litBool _, h | .litStr _, h
  | .litUnit, h | .unop _ _, h | .proj _ _, h | .app _ _, h | .lam _, h | .boundVar _, h
  | .cast _ _, h => by
    simp only [Predicate.restrict] at h ⊢
    split at h
    · cases h
    · rename_i hn
      split
      · rename_i hw
        exact absurd (Predicate.readsOnly_mono hk hw) hn
      · rfl

/-- A predicate restricted whole or not at all composes like a single atom. -/
theorem Predicate.restrict_restrict_whole {p : Predicate} {keep keep' : Path → Bool}
    (hr : ∀ k, p.restrict k = if p.readsOnly k then some p else none) :
    (p.restrict keep').bind (·.restrict keep) = p.restrict (fun π => keep π && keep' π) := by
  rw [hr keep', hr (fun π => keep π && keep' π), Predicate.readsOnly_and]
  cases h' : p.readsOnly keep' <;> cases h : p.readsOnly keep <;>
    simp only [Option.bind_none, Option.bind_some, hr keep, h, Bool.and_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- Restricting twice restricts to the paths both restrictions keep. -/
theorem Predicate.restrict_restrict (keep keep' : Path → Bool) :
    (p : Predicate) →
      (p.restrict keep').bind (·.restrict keep) = p.restrict (fun π => keep π && keep' π)
  | .binop op a b => by
    have ha := Predicate.restrict_restrict keep keep' a
    have hb := Predicate.restrict_restrict keep keep' b
    have hk' : ∀ π, (keep π && keep' π) = true → keep' π = true := fun π h => by
      simp only [Bool.and_eq_true] at h; exact h.2
    have hna := Predicate.restrict_eq_none_mono hk' a
    have hnb := Predicate.restrict_eq_none_mono hk' b
    by_cases hand : op = "and"
    · subst hand
      simp only [Predicate.restrict, ↓reduceIte]
      rcases hra : a.restrict keep' with _ | a' <;> rcases hrb : b.restrict keep' with _ | b' <;>
        simp only [hra, hrb, Option.bind_none, Option.bind_some] at ha hb ⊢
      · rw [hna hra, hnb hrb]
      · rw [hna hra, hb]
      · rw [← ha, hnb hrb]
        rcases a'.restrict keep with _ | _ <;> rfl
      · simp only [Predicate.restrict, ↓reduceIte, ← ha, ← hb]
    · by_cases hor : op = "or"
      · subst hor
        simp only [Predicate.restrict, if_neg hand, ↓reduceIte]
        rcases hra : a.restrict keep' with _ | a' <;> rcases hrb : b.restrict keep' with _ | b' <;>
          simp only [hra, hrb, Option.bind_none, Option.bind_some] at ha hb ⊢
        · rw [hna hra]
        · rw [hna hra]
        · rw [hnb hrb]
          rcases a.restrict (fun π => keep π && keep' π) with _ | _ <;> rfl
        · simp only [Predicate.restrict, if_neg hand, ↓reduceIte, ← ha, ← hb]
      · exact Predicate.restrict_restrict_whole fun k => by
          simp only [Predicate.restrict, if_neg hand, if_neg hor]
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ =>
    Predicate.restrict_restrict_whole fun k => by simp only [Predicate.restrict]

/-! ### Rows -/

theorem mem_restrictRows_row {keep : Path → Bool} {row : List Predicate} {q : Predicate} :
    q ∈ ((row.filterMap (·.restrict keep)).filter
        (fun q => !([] : List Predicate).contains q)).eraseDups
      ↔ ∃ c ∈ row, c.restrict keep = some q := by
  simp only [List.mem_eraseDups, List.mem_filter, List.contains_nil, Bool.not_false, and_true,
    List.mem_filterMap]

/-- Two row lists built row by row from one list, each row holding the same conjuncts, are
equivalent. -/
theorem rowsEquiv_map_of_mem {L : List (List Predicate)} {f g : List Predicate → List Predicate}
    (h : ∀ r ∈ L, ∀ q, q ∈ f r ↔ q ∈ g r) : rowsEquiv (L.map f) (L.map g) = true := by
  simp only [rowsEquiv, Bool.and_eq_true, rowsEntail_iff, List.mem_map]
  constructor
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨g r, ⟨r, hr, rfl⟩, fun a ha => (h r hr a).mpr ha⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨f r, ⟨r, hr, rfl⟩, fun a ha => (h r hr a).mp ha⟩

/-- Restriction is a congruence for `rowsEquiv`. -/
theorem rowsEquiv_restrictRows {keep : Path → Bool} {L L' : List (List Predicate)}
    (h : rowsEquiv L L' = true) :
    rowsEquiv (restrictRows keep [] L) (restrictRows keep [] L') = true := by
  have one : ∀ {L₁ L₂ : List (List Predicate)}, rowsEntail L₁ L₂ = true →
      rowsEntail (restrictRows keep [] L₁) (restrictRows keep [] L₂) = true := by
    intro L₁ L₂ h12
    rw [rowsEntail_iff] at h12 ⊢
    simp only [restrictRows, List.mem_map]
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨d, hd, hdr⟩ := h12 r hr
    refine ⟨_, ⟨d, hd, rfl⟩, fun q hq => ?_⟩
    obtain ⟨c, hc, hcq⟩ := mem_restrictRows_row.mp hq
    exact mem_restrictRows_row.mpr ⟨c, hdr c hc, hcq⟩
  simp only [rowsEquiv, Bool.and_eq_true] at h ⊢
  exact ⟨one h.1, one h.2⟩

/-- Rows read only kept paths restrict to rows equivalent to themselves. -/
theorem rowsEquiv_restrictRows_self {keep : Path → Bool} {L : List (List Predicate)}
    (h : ∀ r ∈ L, ∀ q ∈ r, q.readsOnly keep = true) :
    rowsEquiv (restrictRows keep [] L) L = true := by
  have key := rowsEquiv_map_of_mem (L := L) (g := id)
    (f := fun row => ((row.filterMap (·.restrict keep)).filter
      (fun q => !([] : List Predicate).contains q)).eraseDups) (fun r hr q => ?_)
  · simpa [restrictRows] using key
  rw [mem_restrictRows_row, id]
  constructor
  · rintro ⟨c, hc, hcq⟩
    rw [Predicate.restrict_of_readsOnly keep c (h r hr c hc)] at hcq
    cases hcq
    exact hc
  · exact fun hq => ⟨q, hq, Predicate.restrict_of_readsOnly keep q (h r hr q hq)⟩

/-- Rows restricted to two sets of paths that agree at every path the rows read are the same. -/
theorem restrictRows_congr {keep keep' : Path → Bool} {F : List Predicate}
    {L : List (List Predicate)}
    (hk : ∀ r ∈ L, ∀ c ∈ r, ∀ π ∈ c.readPaths, keep π = keep' π) :
    restrictRows keep F L = restrictRows keep' F L := by
  simp only [restrictRows]
  refine List.map_congr_left fun r hr => ?_
  have hrow : ∀ cs : List Predicate, (∀ c ∈ cs, c.restrict keep = c.restrict keep') →
      cs.filterMap (·.restrict keep) = cs.filterMap (·.restrict keep') := by
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.filterMap_cons, List.filterMap_cons, hcs c List.mem_cons_self,
        ih fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')]
  rw [hrow r fun c hc => Predicate.restrict_congr c (hk r hr c hc)]

/-- Rows restricted twice are rows restricted once, to any paths that agree with what both
restrictions keep at every path the rows read. -/
theorem rowsEquiv_restrictRows_restrictRows {keep keep' keep'' : Path → Bool}
    {L : List (List Predicate)}
    (hk : ∀ r ∈ L, ∀ c ∈ r, ∀ π ∈ c.readPaths, (keep π && keep' π) = keep'' π) :
    rowsEquiv (restrictRows keep [] (restrictRows keep' [] L))
      (restrictRows keep'' [] L) = true := by
  rw [← restrictRows_congr (keep := fun π => keep π && keep' π) hk]
  simp only [restrictRows, List.map_map]
  refine rowsEquiv_map_of_mem fun r hr q => ?_
  simp only [Function.comp_apply, mem_restrictRows_row]
  constructor
  · rintro ⟨c', ⟨c, hc, hcc'⟩, hc'q⟩
    refine ⟨c, hc, ?_⟩
    have := Predicate.restrict_restrict keep keep' c
    rw [hcc', Option.bind_some, hc'q] at this
    exact this.symm
  · rintro ⟨c, hc, hcq⟩
    have := Predicate.restrict_restrict keep keep' c
    rw [hcq] at this
    rcases hc' : c.restrict keep' with _ | c'
    · rw [hc', Option.bind_none] at this
      cases this
    · rw [hc', Option.bind_some] at this
      exact ⟨c', ⟨c, hc, hc'⟩, this⟩

theorem restrictRows_append (keep : Path → Bool) (F : List Predicate)
    (L1 L2 : List (List Predicate)) :
    restrictRows keep F (L1 ++ L2) = restrictRows keep F L1 ++ restrictRows keep F L2 := by
  simp [restrictRows]

/-- Restriction distributes over the pairing of rows. -/
theorem rowsEquiv_restrictRows_conjProd (keep : Path → Bool) (X Y : List (List Predicate)) :
    rowsEquiv (restrictRows keep [] (conjProd X Y))
      (conjProd (restrictRows keep [] X) (restrictRows keep [] Y)) = true := by
  let f : List Predicate → List Predicate := fun row =>
    ((row.filterMap (·.restrict keep)).filter
      (fun q => !([] : List Predicate).contains q)).eraseDups
  have hmem : ∀ (x y : List Predicate) (q : Predicate), q ∈ f (x ++ y) ↔ q ∈ f x ++ f y := by
    intro x y q
    simp only [f]
    rw [mem_restrictRows_row, List.mem_append, mem_restrictRows_row, mem_restrictRows_row]
    simp only [List.mem_append]
    constructor
    · rintro ⟨c, hc | hc, hcq⟩
      · exact .inl ⟨c, hc, hcq⟩
      · exact .inr ⟨c, hc, hcq⟩
    · rintro (⟨c, hc, hcq⟩ | ⟨c, hc, hcq⟩)
      · exact ⟨c, .inl hc, hcq⟩
      · exact ⟨c, .inr hc, hcq⟩
  have hR : ∀ L : List (List Predicate), restrictRows keep [] L = L.map f := fun _ => rfl
  rw [hR, hR, hR]
  simp only [rowsEquiv, Bool.and_eq_true, rowsEntail_iff, List.mem_map]
  constructor
  · rintro _ ⟨xy, hxy, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_conjProd.mp hxy
    exact ⟨_, mem_conjProd.mpr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, _,
      List.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩, fun q hq => (hmem x y q).mpr hq⟩
  · intro r hr
    obtain ⟨x', hx', y', hy', rfl⟩ := mem_conjProd.mp hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    exact ⟨_, ⟨x ++ y, mem_conjProd.mpr ⟨x, hx, y, hy, rfl⟩, rfl⟩,
      fun q hq => (hmem x y q).mp hq⟩

/-- Restricted rows read only kept paths. -/
theorem readsOnly_of_mem_restrictRows {keep : Path → Bool} {F : List Predicate}
    {L : List (List Predicate)} :
    ∀ r ∈ restrictRows keep F L, ∀ q ∈ r, q.readsOnly keep = true := by
  intro r hr q hq
  simp only [restrictRows, List.mem_map] at hr
  obtain ⟨row, -, rfl⟩ := hr
  obtain ⟨c, -, hcq⟩ := List.mem_filterMap.mp (List.mem_filter.mp (List.mem_eraseDups.mp hq)).1
  exact Predicate.readsOnly_of_restrict keep c hcq

/-- Rows restricted to `keep`, read under an assignment, hold as the rows do under the assignment
restricted to `keep`. -/
theorem rowsHold_restrictRows_iff (keep : Path → Bool) (v : Predicate → Bool)
    (L : List (List Predicate)) :
    rowsHold v (restrictRows keep [] L) = rowsHold (keepingAt keep v) L := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨rowsHold_of_restrictRows rfl, rowsHold_restrictRows⟩

/-- Restriction only forgets: rows that hold still hold restricted. -/
theorem rowsHold_restrictRows_of_rowsHold {keep : Path → Bool} {v : Predicate → Bool}
    {L : List (List Predicate)} (h : rowsHold v L = true) :
    rowsHold v (restrictRows keep [] L) = true := by
  rw [rowsHold_restrictRows_iff]
  exact rowsHold_mono (keepingAt_ge keep v) h


end CclFormal
