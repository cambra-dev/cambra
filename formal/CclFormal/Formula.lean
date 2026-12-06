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

end CclFormal
