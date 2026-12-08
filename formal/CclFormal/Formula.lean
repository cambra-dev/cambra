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
def conjProd (xs ys : List (List Predicate)) : List (List Predicate) :=
  xs.flatMap fun x => ys.map fun y => x ++ y

theorem any_conjProd (v : Predicate → Bool) (xs ys : List (List Predicate)) :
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

theorem mem_conjProd {xs ys : List (List Predicate)} {c : List Predicate} :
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
`Predicate.lift π`, which makes its element the root's value at `π`. At a point that gives the value
at each path an integer, a comparison of the value at a path with an integer literal has a fixed
truth (`Predicate.boundIn`), as `boundAt` gives one at the element. `PathBoundEntails` is entailment
under every such reading coherent at every path (`PathCoherent`). `pathBoundEntails` decides it
with `candidates` at each path the comparisons read, and `entailsIn` decides each reading.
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

/-- Whether an atom compares by `lt` or `gt`: the `boundPath` atoms that hold where the value is
below the literal. -/
def Predicate.isLt : Predicate → Bool
  | .binop op _ _ => decide (op = "lt") || decide (op = "gt")
  | _ => false

/-- The path and the literal of a comparison of the root's value at a path with an integer literal,
by `𝑒 < 𝑛`, `𝑒 >= 𝑛` or `𝑛 > 𝑒`. `none` for every other predicate. -/
def Predicate.boundPath : Predicate → Option (Path × Int)
  | .binop op e f =>
      if op = "lt" ∨ op = "ge" then
        match f with
        | .litInt n => e.asPath.map (·, n)
        | _ => none
      else if op = "gt" then
        match e with
        | .litInt n => f.asPath.map (·, n)
        | _ => none
      else none
  | _ => none

/-- The truth of a `boundPath` atom when the value at each path `π` is the integer `ns π`, if it
has one. `none` for every other predicate, and where the atom's path has no integer. -/
def Predicate.boundIn (ns : Path → Option Int) (a : Predicate) : Option Bool :=
  match a.boundPath with
  | some (π, n) => (ns π).map fun m => if a.isLt then decide (m < n) else decide (n ≤ m)
  | none => none

/-- A comparison atom about the value at `π`, lifted to the root, reads the integer at `π`. -/
theorem Predicate.boundIn_lift {ns : Path → Option Int} {π : Path} {m : Int} (hm : ns π = some m)
    {a : Predicate} {b : Bool} (h : a.boundAt m = some b) : (a.lift π).boundIn ns = some b := by
  unfold Predicate.boundAt at h
  split at h
  · rename_i op n
    by_cases hl : op = "lt"
    · rw [if_pos hl] at h
      simp only [Predicate.boundIn, Predicate.lift, Predicate.boundPath, if_pos (Or.inl hl),
        Predicate.asPath_atPath, Option.map_some, hm, Predicate.isLt, decide_eq_true hl,
        Bool.true_or, if_true]
      exact h
    · rw [if_neg hl] at h
      by_cases hg : op = "ge"
      · rw [if_pos hg] at h
        have hgt : ¬ op = "gt" := by rw [hg]; decide
        simp only [Predicate.boundIn, Predicate.lift, Predicate.boundPath, if_pos (Or.inr hg),
          Predicate.asPath_atPath, Option.map_some, hm, Predicate.isLt, decide_eq_false hl,
          decide_eq_false hgt, Bool.false_or, Bool.false_eq_true, if_false]
        exact h
      · rw [if_neg hg] at h
        cases h
  · rename_i op n
    by_cases hg : op = "gt"
    · rw [if_pos hg] at h
      have hlg : ¬ (op = "lt" ∨ op = "ge") := by rw [hg]; decide
      simp only [Predicate.boundIn, Predicate.lift, Predicate.boundPath, if_neg hlg, if_pos hg,
        Predicate.asPath_atPath, Option.map_some, hm, Predicate.isLt, decide_eq_true hg,
        Bool.or_true, if_true]
      exact h
    · rw [if_neg hg] at h
      cases h
  · cases h

/-- The integers `o` and `o'` read a comparison with `n` alike: both are absent, or both present
and on the same side of `n`. -/
def agreeAt (n : Int) (o o' : Option Int) : Prop :=
  o.isSome = o'.isSome ∧ ∀ m m', o = some m → o' = some m' → (m < n ↔ m' < n)

/-- Two readings that agree at an atom's path, about its literal, read the atom alike. -/
theorem Predicate.boundIn_congr {ns ns' : Path → Option Int} (a : Predicate)
    (h : ∀ π n, a.boundPath = some (π, n) → agreeAt n (ns π) (ns' π)) :
    a.boundIn ns = a.boundIn ns' := by
  unfold Predicate.boundIn
  cases hb : a.boundPath with
  | none => rfl
  | some pn =>
      obtain ⟨π, n⟩ := pn
      obtain ⟨hs, hlt⟩ := h π n hb
      dsimp only
      cases hm : ns π with
      | none =>
          cases hm' : ns' π with
          | none => rfl
          | some _ => rw [hm, hm'] at hs; cases hs
      | some m =>
          cases hm' : ns' π with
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

/-- The assignment reading each `boundPath` atom at the integers `ns` gives the paths, and every
other atom by `v`. -/
def Predicate.readIn (v : Predicate → Bool) (ns : Path → Option Int) (a : Predicate) : Bool :=
  (a.boundIn ns).getD (v a)

theorem Predicate.readIn_readIn (v : Predicate → Bool) (ns : Path → Option Int) :
    Predicate.readIn (Predicate.readIn v ns) ns = Predicate.readIn v ns := by
  funext a
  unfold Predicate.readIn
  cases a.boundIn ns <;> rfl

/-! ### Coherence at every path

The value at each path is a value, so the atoms about it are coherent as the root's are: read at
each path `π` through `lift`, the assignment is coherent (`PathCoherent`). The `==` atoms at a path
are `Predicate.pathEquals`'s, the root's `elemEquals` lifted there, and the bounds at a path are
the `boundPath` atoms that hold below their literal, the root's `elemBelow` lifted there.
-/

/-- Coherent at every path: read at each path through `lift`, the assignment is coherent. -/
def PathCoherent (v : Predicate → Bool) : Prop := ∀ π, Coherent fun a => v (a.lift π)

theorem PathCoherent.coherent {v : Predicate → Bool} (h : PathCoherent v) : Coherent v := by
  have hv : (fun a => v (a.lift [])) = v := funext fun a => by rw [Predicate.lift_nil]
  exact hv ▸ h []

theorem PathCoherent.allFalse : PathCoherent fun _ => false := fun _ => Coherent.allFalse

/-- The path and the literal `𝑙` of an atom `__elem.π == 𝑙` or `𝑙 == __elem.π`. -/
def Predicate.pathEquals : Predicate → Option (Path × Predicate)
  | .binop op a b =>
      if op = "eq" then
        if b.isLit = true then a.asPath.map (·, b)
        else if a.isLit = true then b.asPath.map (·, a)
        else none
      else none
  | _ => none

theorem Predicate.lift_of_isLit {l : Predicate} (h : l.isLit = true) (π : Path) :
    l.lift π = l := by
  cases l <;> first | rfl | exact nomatch h

theorem Predicate.asPath_of_isLit {l : Predicate} (h : l.isLit = true) : l.asPath = none := by
  cases l <;> first | rfl | exact nomatch h

theorem Predicate.isLit_atPath (π : Path) : (Predicate.atPath π).isLit = false := by
  cases h : (Predicate.atPath π).isLit
  · rfl
  · have := Predicate.asPath_of_isLit h
    rw [Predicate.asPath_atPath] at this
    exact nomatch this

/-- An atom `__elem == 𝑙` read at `π` is an `==` atom at `π`, and compares no path with an
integer. -/
theorem Predicate.lift_of_elemEquals {a l : Predicate} (h : a.elemEquals = some l) (π : Path) :
    (a.lift π).pathEquals = some (π, l) ∧ (a.lift π).boundPath = none := by
  match a, h with
  | .binop op x y, h =>
      have hop := Predicate.op_of_elemEquals h
      subst hop
      have hbp : (Predicate.binop "eq" (x.lift π) (y.lift π)).boundPath = none := by
        dsimp only [Predicate.boundPath]
        rw [if_neg (by decide), if_neg (by decide)]
      dsimp only [Predicate.elemEquals] at h
      rw [if_pos rfl] at h
      by_cases h1 : (x.isElem && y.isLit) = true
      · rw [if_pos h1] at h
        cases h
        rw [Bool.and_eq_true] at h1
        obtain ⟨he, hlit⟩ := h1
        obtain rfl := Predicate.eq_elem_of_isElem he
        refine ⟨?_, hbp⟩
        dsimp only [Predicate.lift, Predicate.pathEquals]
        rw [Predicate.lift_of_isLit hlit, if_pos rfl, if_pos hlit, Predicate.asPath_atPath]
        rfl
      · rw [if_neg h1] at h
        by_cases h2 : (y.isElem && x.isLit) = true
        · rw [if_pos h2] at h
          cases h
          rw [Bool.and_eq_true] at h2
          obtain ⟨he, hlit⟩ := h2
          obtain rfl := Predicate.eq_elem_of_isElem he
          refine ⟨?_, hbp⟩
          dsimp only [Predicate.lift, Predicate.pathEquals]
          rw [Predicate.lift_of_isLit hlit, if_pos rfl, Predicate.isLit_atPath, if_neg (by decide),
            if_pos hlit, Predicate.asPath_atPath]
          rfl
        · rw [if_neg h2] at h
          exact nomatch h

/-- A bound `__elem < 𝑛` read at `π` compares the value at `π` with `𝑛`, and holds below it. -/
theorem Predicate.lift_of_elemBelow {a : Predicate} {n : Int} (h : a.elemBelow = some n)
    (π : Path) : (a.lift π).boundPath = some (π, n) ∧ (a.lift π).isLt = true := by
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
          refine ⟨?_, ?_⟩
          · dsimp only [Predicate.lift, Predicate.boundPath]
            rw [if_pos (Or.inl rfl), Predicate.asPath_atPath]
            rfl
          · dsimp only [Predicate.lift, Predicate.isLt]
            rw [decide_eq_true rfl, Bool.true_or]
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
            refine ⟨?_, ?_⟩
            · dsimp only [Predicate.lift, Predicate.boundPath]
              rw [if_neg (by decide), if_pos rfl, Predicate.asPath_atPath]
              rfl
            · dsimp only [Predicate.lift, Predicate.isLt]
              rw [decide_eq_true rfl, Bool.or_true]
          · rw [if_neg hy] at h
            exact nomatch h
        · rw [if_neg hg] at h
          exact nomatch h

/-- A bound `__elem < 𝑛` read at `π` reads the integer at `π`, where it has one. -/
theorem Predicate.boundIn_lift_of_elemBelow {a : Predicate} {n : Int} (h : a.elemBelow = some n)
    (π : Path) (ns : Path → Option Int) :
    (a.lift π).boundIn ns = (ns π).map fun m => decide (m < n) := by
  obtain ⟨hp, hl⟩ := Predicate.lift_of_elemBelow h π
  unfold Predicate.boundIn
  rw [hp]
  simp only [hl, if_true]

/-- An `==` atom at `π` is an atom `__elem == 𝑙` read at `π`. -/
theorem Predicate.eq_lift_of_pathEquals {b l : Predicate} {π : Path}
    (h : b.pathEquals = some (π, l)) : ∃ a : Predicate, a.elemEquals = some l ∧ b = a.lift π := by
  match b, h with
  | .binop op x y, h =>
      dsimp only [Predicate.pathEquals] at h
      by_cases ho : op = "eq"
      · rw [if_pos ho] at h
        subst ho
        by_cases hy : y.isLit = true
        · rw [if_pos hy] at h
          cases hx : x.asPath with
          | none => rw [hx] at h; exact nomatch h
          | some σ =>
              rw [hx] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨.binop "eq" .elem y, ?_, ?_⟩
              · dsimp only [Predicate.elemEquals]
                rw [if_pos rfl, if_pos (show (Predicate.elem.isElem && y.isLit) = true by
                  rw [hy]; rfl)]
              · dsimp only [Predicate.lift]
                rw [Predicate.lift_of_isLit hy, Predicate.eq_atPath_of_asPath hx]
        · rw [if_neg hy] at h
          by_cases hx : x.isLit = true
          · rw [if_pos hx] at h
            cases hy' : y.asPath with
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
                · dsimp only [Predicate.lift]
                  rw [Predicate.lift_of_isLit hx, Predicate.eq_atPath_of_asPath hy']
          · rw [if_neg hx] at h
            exact nomatch h
      · rw [if_neg ho] at h
        exact nomatch h

/-- A bound at `π` that holds below its literal is a bound `__elem < 𝑛` read at `π`. -/
theorem Predicate.eq_lift_of_boundPath_isLt {b : Predicate} {π : Path} {n : Int}
    (h : b.boundPath = some (π, n)) (hl : b.isLt = true) :
    ∃ a : Predicate, a.elemBelow = some n ∧ b = a.lift π := by
  match b, h with
  | .binop op x y, h =>
      dsimp only [Predicate.boundPath] at h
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
        cases hx : x.asPath with
        | none => rw [hx] at h; exact nomatch h
        | some σ =>
            rw [hx] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨.binop "lt" .elem (.litInt k), ?_, ?_⟩
            · dsimp only [Predicate.elemBelow, Predicate.isElem]
              rw [if_pos rfl, if_pos rfl]
              rfl
            · simp only [Predicate.lift, Predicate.eq_atPath_of_asPath hx]
      · rw [if_neg hlg] at h
        by_cases hg : op = "gt"
        · rw [if_pos hg] at h
          subst hg
          obtain ⟨k, rfl⟩ : ∃ k, x = .litInt k := by
            cases x <;> first | exact ⟨_, rfl⟩ | exact nomatch h
          cases hy : y.asPath with
          | none => rw [hy] at h; exact nomatch h
          | some σ =>
              rw [hy] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨.binop "gt" (.litInt k) .elem, ?_, ?_⟩
              · dsimp only [Predicate.elemBelow, Predicate.isElem]
                rw [if_neg (by decide), if_pos rfl, if_pos rfl]
                rfl
              · simp only [Predicate.lift, Predicate.eq_atPath_of_asPath hy]
        · rw [if_neg hg] at h
          exact nomatch h

/-- Reading the comparison atoms at integers keeps an assignment coherent at every path: the `==`
atoms are its own, and the bounds at a path read at the integer there, where it has one, hold of
every wider bound. -/
theorem PathCoherent.readIn {v : Predicate → Bool} (hv : PathCoherent v)
    (ns : Path → Option Int) : PathCoherent (Predicate.readIn v ns) := fun π =>
  { equals := fun hl hl' ha hb => by
      unfold Predicate.readIn Predicate.boundIn at ha hb
      rw [(Predicate.lift_of_elemEquals hl π).2] at ha
      rw [(Predicate.lift_of_elemEquals hl' π).2] at hb
      exact (hv π).equals hl hl' ha hb
    below := fun {_ _ k n} hk hn hkn ha => by
      unfold Predicate.readIn at ha ⊢
      rw [Predicate.boundIn_lift_of_elemBelow hk] at ha
      rw [Predicate.boundIn_lift_of_elemBelow hn]
      cases hr : ns π with
      | none =>
          rw [hr] at ha
          exact (hv π).below hk hn hkn ha
      | some m =>
          rw [hr] at ha
          exact decide_eq_true (Int.lt_of_lt_of_le (of_decide_eq_true ha) hkn) }

/-- `H` entails `D` under every coherent reading of the comparison atoms at integers, where each
path of `R` has an integer and any other path may have none. -/
def PathBoundEntails (R : List Path) (H D : List Predicate) : Prop :=
  ∀ v ns, PathCoherent (Predicate.readIn v ns) → (∀ π ∈ R, (ns π).isSome) →
    Predicate.allHold (Predicate.readIn v ns) H = true →
    Predicate.allHold (Predicate.readIn v ns) D = true

theorem PathBoundEntails.of_prop {R : List Path} {H D : List Predicate} (h : PropEntails H D) :
    PathBoundEntails R H D :=
  fun v ns _ _ => h (Predicate.readIn v ns)

theorem PathBoundEntails.of_coherent {R : List Path} {H D : List Predicate}
    (h : CoherentEntails H D) : PathBoundEntails R H D :=
  fun v ns hc _ => h (Predicate.readIn v ns) hc.coherent

theorem PathBoundEntails.refl (R : List Path) (H : List Predicate) : PathBoundEntails R H H :=
  fun _ _ _ _ h => h

/-- Two readings that read every atom of a set's normal form alike read the set alike. -/
theorem allHold_readIn_congr (v : Predicate → Bool) {ns ns' : Path → Option Int}
    (H : List Predicate) (h : ∀ a ∈ (dnfAll H).flatten, a.boundIn ns = a.boundIn ns') :
    Predicate.allHold (Predicate.readIn v ns) H = Predicate.allHold (Predicate.readIn v ns') H := by
  rw [Predicate.allHold_eq_dnfAll, Predicate.allHold_eq_dnfAll]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨conj, hconj, hall⟩
    refine ⟨conj, hconj, fun a ha => ?_⟩
    have := hall a ha
    simpa [Predicate.readIn, h a (List.mem_flatten.mpr ⟨conj, hconj, ha⟩)] using this
  · rintro ⟨conj, hconj, hall⟩
    refine ⟨conj, hconj, fun a ha => ?_⟩
    have := hall a ha
    simpa [Predicate.readIn, h a (List.mem_flatten.mpr ⟨conj, hconj, ha⟩)] using this

/-- Whether every two `==` atoms of a conjunction at one path name one literal. -/
def pinsAgreeIn (c : List Predicate) : Bool :=
  c.all fun a => c.all fun b =>
    match a.pathEquals, b.pathEquals with
    | some (π, l), some (σ, l') => !decide (π = σ) || decide (l = l')
    | _, _ => true

theorem pinsAgreeIn_iff {c : List Predicate} :
    pinsAgreeIn c = true ↔ ∀ a ∈ c, ∀ b ∈ c, ∀ π l l', a.pathEquals = some (π, l) →
      b.pathEquals = some (π, l') → l = l' := by
  unfold pinsAgreeIn
  simp only [List.all_eq_true]
  constructor
  · intro h a ha b hb π l l' hl hl'
    have := h a ha b hb
    rw [hl, hl'] at this
    simpa using this
  · intro h a ha b hb
    cases hl : a.pathEquals with
    | none => rfl
    | some pl =>
        cases hl' : b.pathEquals with
        | none => rfl
        | some pl' =>
            obtain ⟨π, l⟩ := pl
            obtain ⟨σ, l'⟩ := pl'
            by_cases hπσ : π = σ
            · subst hπσ
              simp [h a ha b hb π l l' hl hl']
            · simp [hπσ]

/-- Under an assignment coherent at every path, the `==` atoms a conjunction holds agree at each
path. -/
theorem pinsAgreeIn_of_pathCoherent {w : Predicate → Bool} (hw : PathCoherent w)
    {c : List Predicate} (hc : c.all w = true) : pinsAgreeIn c = true :=
  pinsAgreeIn_iff.mpr fun a ha b hb π l l' hl hl' => by
    obtain ⟨a₀, ha₀, rfl⟩ := Predicate.eq_lift_of_pathEquals hl
    obtain ⟨b₀, hb₀, rfl⟩ := Predicate.eq_lift_of_pathEquals hl'
    exact (hw π).equals ha₀ hb₀ (List.all_eq_true.mp hc _ ha) (List.all_eq_true.mp hc _ hb)

/-- Whether a conjunction holds a bound at `π` that holds below a literal at most `𝑛`. -/
def boundsImplyIn (c : List Predicate) (π : Path) (n : Int) : Bool :=
  c.any fun b =>
    b.isLt && match b.boundPath with
      | some (σ, m) => decide (σ = π) && decide (m ≤ n)
      | none => false

theorem boundsImplyIn_iff {c : List Predicate} {π : Path} {n : Int} :
    boundsImplyIn c π n = true ↔
      ∃ b ∈ c, ∃ m, b.boundPath = some (π, m) ∧ b.isLt = true ∧ m ≤ n := by
  unfold boundsImplyIn
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, hb, h⟩
    rw [Bool.and_eq_true] at h
    obtain ⟨hlt, h⟩ := h
    cases hp : b.boundPath with
    | none => rw [hp] at h; exact nomatch h
    | some sm =>
        obtain ⟨σ, m⟩ := sm
        rw [hp] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, hmn⟩ := h
        exact ⟨b, hb, m, hp, hlt, hmn⟩
  · rintro ⟨b, hb, m, hp, hlt, hmn⟩
    refine ⟨b, hb, ?_⟩
    simp [hp, hlt, hmn]

/-- The assignment making true the conjuncts of `c` and each bound at a path that `c`'s bounds
there imply. Where the `==` atoms of `c` agree at each path, it is the least assignment coherent at
every path that `c` holds under. -/
def impliedIn (c : List Predicate) (a : Predicate) : Bool :=
  c.contains a || (a.isLt && match a.boundPath with
    | some (π, n) => boundsImplyIn c π n
    | none => false)

/-- Under an assignment coherent at every path satisfying the conjunction `c`, each atom the implied
assignment of `c` makes true holds. -/
theorem holds_of_impliedIn {w : Predicate → Bool} (hw : PathCoherent w) {c : List Predicate}
    {a : Predicate} (hc : c.all w = true) (ha : impliedIn c a = true) : w a = true := by
  unfold impliedIn at ha
  rcases Bool.or_eq_true_iff.mp ha with hmem | himp
  · exact List.all_eq_true.mp hc a (List.contains_iff_mem.mp hmem)
  · rw [Bool.and_eq_true] at himp
    obtain ⟨hlt, himp⟩ := himp
    cases hp : a.boundPath with
    | none => rw [hp] at himp; exact nomatch himp
    | some pn =>
        obtain ⟨π, n⟩ := pn
        rw [hp] at himp
        obtain ⟨b, hb, m, hbp, hblt, hmn⟩ := boundsImplyIn_iff.mp himp
        obtain ⟨a₀, ha₀, rfl⟩ := Predicate.eq_lift_of_boundPath_isLt hp hlt
        obtain ⟨b₀, hb₀, rfl⟩ := Predicate.eq_lift_of_boundPath_isLt hbp hblt
        exact (hw π).below hb₀ ha₀ hmn (List.all_eq_true.mp hc _ hb)

/-- The implied assignment of a conjunction whose `==` atoms agree at each path, read at integers,
is coherent at every path. -/
theorem pathCoherent_impliedIn {c : List Predicate} (hc : pinsAgreeIn c = true)
    (ns : Path → Option Int) : PathCoherent (Predicate.readIn (impliedIn c) ns) := fun π =>
  have hmem : ∀ {x m : Predicate}, x.elemEquals = some m →
      Predicate.readIn (impliedIn c) ns (x.lift π) = true → x.lift π ∈ c := by
    intro x m hx h
    have hbp := (Predicate.lift_of_elemEquals hx π).2
    unfold Predicate.readIn Predicate.boundIn impliedIn at h
    simp only [hbp, Option.getD_none, Bool.and_false, Bool.or_false] at h
    exact List.contains_iff_mem.mp h
  { equals := fun hl hl' ha hb =>
      pinsAgreeIn_iff.mp hc _ (hmem hl ha) _ (hmem hl' hb) π _ _
        (Predicate.lift_of_elemEquals hl π).1 (Predicate.lift_of_elemEquals hl' π).1
    below := fun {_ _ m n} hm hn hmn ha => by
      unfold Predicate.readIn at ha ⊢
      rw [Predicate.boundIn_lift_of_elemBelow hm] at ha
      rw [Predicate.boundIn_lift_of_elemBelow hn]
      cases hr : ns π with
      | some k =>
          rw [hr] at ha
          exact decide_eq_true (Int.lt_of_lt_of_le (of_decide_eq_true ha) hmn)
      | none =>
          rw [hr] at ha
          obtain ⟨hap, halt⟩ := Predicate.lift_of_elemBelow hm π
          obtain ⟨hbp, hblt⟩ := Predicate.lift_of_elemBelow hn π
          have himp : boundsImplyIn c π n = true := by
            change impliedIn c _ = true at ha
            unfold impliedIn at ha
            rcases Bool.or_eq_true_iff.mp ha with hm' | h
            · exact boundsImplyIn_iff.mpr ⟨_, List.contains_iff_mem.mp hm', m, hap, halt, hmn⟩
            · simp only [hap, halt, Bool.true_and] at h
              obtain ⟨b', hb', k, hk, hklt, hkm⟩ := boundsImplyIn_iff.mp h
              exact boundsImplyIn_iff.mpr ⟨b', hb', k, hk, hklt, Int.le_trans hkm hmn⟩
          change impliedIn c _ = true
          unfold impliedIn
          simp only [hbp, hblt, himp, Bool.true_and, Bool.or_true] }

/-- Entailment under the reading `ns`: each disjunct of `H` whose `==` atoms agree at each path
(`pinsAgreeIn`) and whose comparison atoms hold under `ns` implies a disjunct of `D` whose
comparison atoms hold under `ns`. Each other atom of that disjunct is a conjunct of `H`'s, or a
bound its bounds at the same path imply. -/
def entailsIn (ns : Path → Option Int) (H D : List Predicate) : Bool :=
  ((dnfAll H).filter pinsAgreeIn).all fun h =>
    !(h.all fun a => (a.boundIn ns).getD true) ||
      (dnfAll D).any fun d => d.all fun a => (a.boundIn ns).getD (impliedIn h a)

theorem entailsIn_iff {ns : Path → Option Int} {H D : List Predicate} :
    entailsIn ns H D = true ↔ ∀ v, PathCoherent (Predicate.readIn v ns) →
      Predicate.allHold (Predicate.readIn v ns) H = true →
      Predicate.allHold (Predicate.readIn v ns) D = true := by
  constructor
  · intro h v hcoh hv
    rw [Predicate.allHold_eq_dnfAll] at hv ⊢
    obtain ⟨conj, hconj, hcv⟩ := List.any_eq_true.mp hv
    have hb : (conj.all fun a => (a.boundIn ns).getD true) = true := by
      refine List.all_eq_true.mpr fun a ha => ?_
      have := List.all_eq_true.mp hcv a ha
      simp only [Predicate.readIn] at this
      cases hba : a.boundIn ns with
      | none => rfl
      | some b => simpa [hba] using this
    have hd := List.all_eq_true.mp h conj
      (List.mem_filter.mpr ⟨hconj, pinsAgreeIn_of_pathCoherent hcoh hcv⟩)
    simp only [hb, Bool.not_true, Bool.false_or] at hd
    obtain ⟨d, hd, hdc⟩ := List.any_eq_true.mp hd
    refine List.any_eq_true.mpr ⟨d, hd, List.all_eq_true.mpr fun a ha => ?_⟩
    have had := List.all_eq_true.mp hdc a ha
    cases hba : a.boundIn ns with
    | none =>
        rw [hba] at had
        exact holds_of_impliedIn hcoh hcv had
    | some b =>
        rw [hba] at had
        simp only [Predicate.readIn, hba]
        exact had
  · intro h
    refine List.all_eq_true.mpr fun conj hmem => ?_
    obtain ⟨hconj, hpins⟩ := List.mem_filter.mp hmem
    cases hb : (conj.all fun a => (a.boundIn ns).getD true)
    · rfl
    · simp only [Bool.not_true, Bool.false_or]
      -- The least assignment coherent at every path that `conj` holds under satisfies `H`, so it
      -- satisfies `D`.
      have hv : Predicate.allHold (Predicate.readIn (impliedIn conj) ns) H = true := by
        rw [Predicate.allHold_eq_dnfAll]
        refine List.any_eq_true.mpr ⟨conj, hconj, List.all_eq_true.mpr fun a ha => ?_⟩
        have := List.all_eq_true.mp hb a ha
        simp only [Predicate.readIn]
        cases hba : a.boundIn ns with
        | none =>
            change impliedIn conj a = true
            unfold impliedIn
            rw [List.contains_iff_mem.mpr ha, Bool.true_or]
        | some b => simpa [hba] using this
      have hD := h _ (pathCoherent_impliedIn hpins ns) hv
      rw [Predicate.allHold_eq_dnfAll] at hD
      obtain ⟨d, hd, hdv⟩ := List.any_eq_true.mp hD
      exact List.any_eq_true.mpr ⟨d, hd, hdv⟩

/-- The atoms of two sets' normal forms. -/
def pathAtoms (H D : List Predicate) : List Predicate := (dnfAll H).flatten ++ (dnfAll D).flatten

/-- The paths the comparison atoms of `atoms` read. -/
def boundPaths (atoms : List Predicate) : List Path :=
  atoms.filterMap fun a => a.boundPath.map (·.1)

/-- The literals the comparison atoms of `atoms` compare the value at `π` with. -/
def pathThresholds (atoms : List Predicate) (π : Path) : List Int :=
  atoms.filterMap fun a => match a.boundPath with
    | some (σ, n) => if σ = π then some n else none
    | none => none

/-- The readings to try at `π`: an integer for each way one can fall among the literals `ts`, and
no integer where `π` is not among the paths `R` that must have one. -/
def pathOptions (R : List Path) (ts : List Int) (π : Path) : List (Option Int) :=
  (candidates ts).map some ++ (if π ∈ R then [] else [none])

/-- Every reading that takes one of the listed options at each listed path, and the integer 0 at
every other path. -/
def assignments : List (Path × List (Option Int)) → List (Path → Option Int)
  | [] => [fun _ => some 0]
  | (π, os) :: rest =>
      (assignments rest).flatMap fun f => os.map fun o => fun σ => if σ = π then o else f σ

theorem exists_assignment (g : Path → Option Int) (rel : Path → Option Int → Option Int → Prop) :
    (L : List (Path × List (Option Int))) → (∀ e ∈ L, ∃ o ∈ e.2, rel e.1 (g e.1) o) →
      ∃ f ∈ assignments L, ∀ e ∈ L, rel e.1 (g e.1) (f e.1)
  | [], _ => ⟨_, List.mem_singleton_self _, fun _ he => absurd he List.not_mem_nil⟩
  | (π, os) :: rest, h => by
      obtain ⟨f0, hf0, hrest⟩ :=
        exists_assignment g rel rest fun e he => h e (List.mem_cons_of_mem _ he)
      obtain ⟨o, ho, hrel⟩ := h (π, os) (List.mem_cons_self ..)
      refine ⟨fun σ => if σ = π then o else f0 σ,
        List.mem_flatMap.mpr ⟨f0, hf0, List.mem_map.mpr ⟨o, ho, rfl⟩⟩, ?_⟩
      intro e he
      by_cases hπ : e.1 = π
      · simp only [hπ, if_true]
        exact hrel
      · simp only [hπ, if_false]
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd rfl hπ
        · exact hrest e he

theorem assignments_isSome {σ : Path} :
    (L : List (Path × List (Option Int))) → (∀ e ∈ L, e.1 = σ → ∀ o ∈ e.2, o.isSome) →
      ∀ f ∈ assignments L, (f σ).isSome
  | [], _, f, hf => by
      rw [assignments, List.mem_singleton] at hf
      subst hf
      rfl
  | (π, os) :: rest, h, f, hf => by
      obtain ⟨f0, hf0, hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hf
      by_cases hσ : σ = π
      · simp only [hσ, if_true]
        exact h (π, os) (List.mem_cons_self ..) hσ.symm o ho
      · simp only [hσ, if_false]
        exact assignments_isSome rest (fun e he => h e (List.mem_cons_of_mem _ he)) f0 hf0

/-- The readings `pathBoundEntails` tries: an option at each path a comparison atom reads. Each path
and each of its literals is listed once, so the readings number the product over the paths read of
twice their distinct literals, plus one. -/
def pathAssignments (R : List Path) (H D : List Predicate) : List (Path → Option Int) :=
  assignments ((boundPaths (pathAtoms H D)).eraseDups.map fun π =>
    (π, pathOptions R (pathThresholds (pathAtoms H D) π).eraseDups π))

/-- Decide `PathBoundEntails`: entailment under each reading `pathAssignments` lists. -/
def pathBoundEntails (R : List Path) (H D : List Predicate) : Bool :=
  (pathAssignments R H D).all fun ns => entailsIn ns H D

theorem pathBoundEntails_iff {R : List Path} {H D : List Predicate} :
    pathBoundEntails R H D = true ↔ PathBoundEntails R H D := by
  constructor
  · intro h v ns hcoh hR hH
    -- A listed reading falls among each path's literals as `ns` does, so it reads every atom of
    -- the two sets alike.
    let rel : Path → Option Int → Option Int → Prop :=
      fun π o o' => ∀ n ∈ pathThresholds (pathAtoms H D) π, agreeAt n o o'
    have hex : ∀ e ∈ (boundPaths (pathAtoms H D)).eraseDups.map (fun π =>
        (π, pathOptions R (pathThresholds (pathAtoms H D) π).eraseDups π)),
        ∃ o ∈ e.2, rel e.1 (ns e.1) o := by
      intro e he
      obtain ⟨π, _, rfl⟩ := List.mem_map.mp he
      cases hm : ns π with
      | none =>
          have hπ : π ∉ R := fun hπ => by simpa [hm] using hR π hπ
          refine ⟨none, by simp [pathOptions, hπ], fun n _ => ⟨rfl, fun _ _ h => by cases h⟩⟩
      | some m =>
          obtain ⟨c, hc, hct⟩ := exists_candidate m (pathThresholds (pathAtoms H D) π).eraseDups
          refine ⟨some c, List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), ?_⟩
          intro n hn
          refine ⟨rfl, fun m' c' hm' hc' => ?_⟩
          cases hm'
          cases hc'
          exact hct n (List.mem_eraseDups.mpr hn)
    obtain ⟨f, hf, hagree⟩ := exists_assignment ns rel _ hex
    have hcongr : ∀ X, (∀ a ∈ (dnfAll X).flatten, a ∈ pathAtoms H D) →
        ∀ a ∈ (dnfAll X).flatten, a.boundIn ns = a.boundIn f := by
      intro X hX a ha
      refine Predicate.boundIn_congr a fun π n hb => ?_
      have hπ : π ∈ (boundPaths (pathAtoms H D)).eraseDups :=
        List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨a, hX a ha, by simp [hb]⟩)
      have hn : n ∈ pathThresholds (pathAtoms H D) π :=
        List.mem_filterMap.mpr ⟨a, hX a ha, by simp [hb]⟩
      exact hagree (π, _) (List.mem_map.mpr ⟨π, hπ, rfl⟩) n hn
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
    intro π hπ
    refine assignments_isSome _ (fun e he hσ o ho => ?_) f hf
    obtain ⟨σ, _, rfl⟩ := List.mem_map.mp he
    simp only at hσ
    subst hσ
    simp only [pathOptions, hπ, if_true, List.append_nil] at ho
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ho
    rfl

instance (R : List Path) (H D : List Predicate) : Decidable (PathBoundEntails R H D) :=
  decidable_of_iff _ pathBoundEntails_iff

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
