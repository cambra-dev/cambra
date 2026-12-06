import CclFormal.WellTypedTermsAreSafe

/-!
# The theory of evaluation

`Theory.evaluation` reads every predicate as `Predicate.evalRead` evaluates it. A point gives a
literal, or none, at each location (a path of the element or of an enclosing binder's value) and to
each free name. An atom holds at a point where it evaluates to `true`. The value at a path is of a
primitive base where it is a literal of that base's type, and a point's integer at a path is the
literal there where it is an `Int`, so `0..𝑛` holds the `Int`s from 0 below `𝑛`.

The theory reads the term calculus's values (`Theory.evaluation.valueReading`), so refinement
soundness holds in it (`refinement_soundness_in_evaluation`). The differential oracle checks the
solver's answers against it (`Main.lean`): a point in the context and the type that holds the held
refinements and fails the demand refutes a `true` answer (`refutes_entails`), and
`searchRefutation` looks for one among a few points built from the predicates' own literals. A
search that finds none proves nothing.
-/

namespace CclFormal

/-! ## The theory -/

/-- A point of the theory of evaluation: a literal, or none, at each location and for each free
name. -/
abbrev EvalPoint := (Loc → Option Lit) × Env

/-- Evaluate a predicate at a point. -/
abbrev evalAt (p : EvalPoint) (q : Predicate) : Option Lit :=
  Predicate.evalRead p.2 p.1 q

/-- The point whose element is `p`'s binder `piBound 0`, and whose binder `𝑘` is `p`'s binder
`𝑘 + 1`. -/
def evalBinder (p : EvalPoint) : EvalPoint := (p.1 ∘ Loc.outer, p.2)

/-- The point whose element is `p`'s and whose binder `piBound 𝑗` is `p`'s value at `ρ 𝑗`. -/
def evalReread (p : EvalPoint) (ρ : Nat → Loc) : EvalPoint := (fun l => p.1 (l.relocate ρ), p.2)

theorem iterBinder_evalBinder (p : EvalPoint) :
    (r : Nat) → iterBinder evalBinder r p = (fun l => p.1 (l.1 + r, l.2), p.2)
  | 0 => rfl
  | r + 1 => by
      rw [iterBinder, iterBinder_evalBinder (evalBinder p) r]
      rfl

/-- The theory of evaluation: an atom holds where it evaluates to `true`. The value at a path is of
a primitive base where it is a literal of the base's type, and its integer is the literal's where
it is an `Int`. -/
def Theory.evaluation : Theory where
  Point := EvalPoint
  atom p q := evalAt p q == some (.bool true)
  prim p π b := (p.1 (0, π)).any (·.base == b) = true
  num p π := ((p.1 (0, π)).bind Lit.intValue).getD 0
  atom_boundAt p π a b hp h := by
    obtain ⟨read, env⟩ := p
    obtain ⟨k, hk⟩ : ∃ k, read (0, π) = some (.int k) := by
      cases hr : read (0, π) with
      | none => simp [hr] at hp
      | some l =>
          cases l with
          | int k => exact ⟨k, rfl⟩
          | _ => simp [hr, Lit.base] at hp
    simp only [hk, Option.bind_some, Lit.intValue, Option.getD_some] at h
    show (Predicate.evalRead env read (a.lift π) == some (.bool true)) = b
    rw [Predicate.evalRead_lift, Predicate.evalRead_of_boundAt (by simpa using hk) a h]
    cases b <;> rfl
  num_onto π m :=
    ⟨(fun l => if l = (0, π) then some (.int m) else none, fun _ => none), by simp [Lit.base],
      by simp [Lit.intValue]⟩
  atom_coherent p := (Predicate.locCoherent_evalRead p.2 p.1).pathCoherent
  binder := evalBinder
  atom_binder p a := by
    show (Predicate.evalRead p.2 (p.1 ∘ Loc.outer) a == _) = (Predicate.evalRead p.2 p.1 a.atBinder == _)
    rw [Predicate.evalRead_atBinder]
  reread := evalReread
  atom_reread p ρ a := by
    show (Predicate.evalRead p.2 (fun l => p.1 (l.relocate ρ)) a == _) =
      (Predicate.evalRead p.2 p.1 (a.relocate ρ) == _)
    rw [Predicate.evalRead_relocate]
  prim_reread p ρ l b := by
    rw [iterBinder_evalBinder, iterBinder_evalBinder]
    show ((p.1 (Loc.relocate ρ (0 + l.1, l.2))).any (·.base == b) = true) ↔
      ((p.1 (0 + (l.relocate ρ).1, (l.relocate ρ).2)).any (·.base == b) = true)
    rw [Nat.zero_add, Nat.zero_add]
  num_reread p ρ l := by
    rw [iterBinder_evalBinder, iterBinder_evalBinder]
    show ((p.1 (Loc.relocate ρ (0 + l.1, l.2))).bind Lit.intValue).getD 0 =
      ((p.1 (0 + (l.relocate ρ).1, (l.relocate ρ).2)).bind Lit.intValue).getD 0
    rw [Nat.zero_add, Nat.zero_add]
  atom_not p x := by
    show (evalAt p (.unop "not" x) == some (.bool true)) =
      !(x.holds fun q => evalAt p q == some (.bool true))
    rw [Predicate.holds_evalRead (fun _ => rfl) x]
    simp only [evalAt, Predicate.evalRead]
    generalize Predicate.evalRead p.2 p.1 x = r
    rcases r with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rfl

/-- The theory of evaluation reads every list of values: their literals at their locations, and no
value for a free name, as `Predicate.evalIn` reads them. -/
def Theory.evaluation.valueReading : Theory.evaluation.ValueReading where
  pt vs := (Term.litIn vs, fun _ => none)
  atom_eval _ _ _ := rfl
  prim_lit v vs _ _ π b := by
    show (Term.litIn (v :: vs) (0, π)).any (·.base == b) = true ↔ _
    simp only [Term.litIn, List.getElem?_cons_zero, Option.bind_some]
    cases v.litAt π <;> simp
  binder_pt v vs _ _ := by
    refine Prod.ext (funext fun l => ?_) rfl
    show Term.litIn (v :: vs) (Loc.outer l) = Term.litIn vs l
    simp [Term.litIn, Loc.outer]

/-- **Refinement soundness in the theory of evaluation**: a closed term typed at a refinement under
`Subtyping Theory.evaluation` evaluates only to values satisfying it. -/
theorem refinement_soundness_in_evaluation {e v : Term} {T : Ty} {refinements : List Predicate}
    (h : HasTy Theory.evaluation [] e (.refined T refinements)) (hs : Term.Steps e v)
    (hv : v.IsVal) : Term.refinementsHold refinements v = true :=
  refinement_soundness Theory.evaluation.valueReading h hs hv

/-- In the theory of evaluation a predicate holds at a point exactly when it evaluates to `true`
there, `and`, `or` and `not` included. -/
theorem Theory.evaluation.holds_atom (p : EvalPoint) (q : Predicate) :
    q.holds (Theory.evaluation.atom p) = (evalAt p q == some (.bool true)) :=
  Predicate.holds_evalRead (fun _ => rfl) q

/-! ## Refuting an answer -/

/-- `Theory.inLeaf` in the theory of evaluation, decided. -/
def readInLeaf (p : EvalPoint) (π : Path) : Ty → Bool
  | .base b => (p.1 (0, π)).any (·.base == b)
  | .uintRange n =>
      match p.1 (0, π) with
      | some (.int k) => decide (0 ≤ k ∧ k < n)
      | _ => false
  | _ => true

/-- `Theory.inBase` in the theory of evaluation, decided. -/
def readInBase (p : EvalPoint) (t : Ty) : Bool :=
  (t.leaves []).all fun e => readInLeaf p e.1 e.2

theorem readInLeaf_iff (p : EvalPoint) (π : Path) (l : Ty) :
    readInLeaf p π l = true ↔ Theory.evaluation.inLeaf p π l := by
  obtain ⟨read, env⟩ := p
  cases l with
  | base b => exact Iff.rfl
  | uintRange n =>
      simp only [readInLeaf, Theory.inLeaf, Theory.below, Theory.evaluation]
      cases read (0, π) with
      | none => simp
      | some l => cases l <;> simp [Lit.base, Lit.intValue]
  | _ => simp [readInLeaf, Theory.inLeaf]

theorem readInBase_iff (p : EvalPoint) (t : Ty) :
    readInBase p t = true ↔ Theory.evaluation.inBase p t := by
  simp only [readInBase, List.all_eq_true, Theory.inBase]
  exact forall₂_congr fun e _ => readInLeaf_iff p e.1 e.2

/-- Two literals of one type. -/
def Lit.sameType : Lit → Lit → Bool
  | .int _, .int _ | .bool _, .bool _ | .str _, .str _ | .unit, .unit => true
  | _, _ => false

/-- Whether a predicate compares and negates at `p` as the solver does: every `eq` and `ne` it
evaluates compares two literals of one type, and every `not` negates a `Bool`. The solver gives
every name one type, so it reasons about no point that gives a name a literal of another type and
compares it there. Evaluation reads `not` as two-valued (`Theory.atom_not`), so a `not` whose
operand does not evaluate holds; the solver negates a `Bool` that holds or fails at every point.
Where every `not` negates a `Bool`, evaluation is Kleene's three-valued reading, and a result it
decides is the result at every point the solver reads with the undecided atoms settled. -/
def Predicate.typedAt (p : EvalPoint) : Predicate → Bool
  | .unop op a =>
      a.typedAt p &&
        (op != "not" ||
          match evalAt p a with
          | some (.bool _) => true
          | _ => false)
  | .binop op a b =>
      a.typedAt p && b.typedAt p &&
        (!(op == "eq" || op == "ne") ||
          match evalAt p a, evalAt p b with
          | some x, some y => x.sameType y
          | _, _ => true)
  | _ => true

/-- Whether `p` is in `t` and satisfies its refinements read in `Δ`, each of which compares and
negates at `p` as the solver does (`Predicate.typedAt`). -/
def readInTypeIn (p : EvalPoint) (Δ : List Binder) (t : Ty) : Bool :=
  readInBase p t && Predicate.allHold (Theory.evaluation.atom p) (t.refinementsIn Δ) &&
    (t.refinementsIn Δ).all (·.typedAt p)

/-- `Theory.inBinders` in the theory of evaluation, decided, with each entry's refinements
comparing and negating as the solver does. -/
def readInBinders : EvalPoint → List Binder → Bool
  | _, [] => true
  | p, .dom d :: Δ => readInTypeIn (evalBinder p) Δ d && readInBinders (evalBinder p) Δ
  | p, .root x :: Δ => readInTypeIn (evalBinder p) Δ x && readInBinders (evalBinder p) Δ
  | p, .alias _ :: Δ => readInBinders p Δ

theorem inBinders_of_readInBinders : (Δ : List Binder) → (p : EvalPoint) →
    readInBinders p Δ = true → Theory.evaluation.inBinders p Δ
  | [], _, _ => trivial
  | .dom d :: Δ, p, h => by
      simp only [readInBinders, readInTypeIn, Bool.and_eq_true] at h
      exact ⟨⟨(readInBase_iff _ d).mp h.1.1.1, h.1.1.2⟩, inBinders_of_readInBinders Δ _ h.2⟩
  | .root x :: Δ, p, h => by
      simp only [readInBinders, readInTypeIn, Bool.and_eq_true] at h
      exact ⟨⟨(readInBase_iff _ x).mp h.1.1.1, h.1.1.2⟩, inBinders_of_readInBinders Δ _ h.2⟩
  | .alias _ :: Δ, p, h => inBinders_of_readInBinders Δ p h

/-- Whether the point `p` refutes the answer that `H` entails `D` at the type `t` in the context
`Δ`: `p`'s binders hold values of `Δ`'s entries, `p` is in `t`, `H` evaluates to `true` at it, and
some predicate of `D` evaluates to `false`, the two sets read in `Δ`. Each predicate compares and
negates as the solver does (`Predicate.typedAt`).

A predicate that does not evaluate at `p` refutes nothing: evaluation interprets a fragment of the
predicates, and the solver reasons about the rest. -/
def refutes (p : EvalPoint) (Δ : List Binder) (t : Ty) (H D : List Predicate) : Bool :=
  readInBinders p Δ && readInBase p t &&
    Predicate.allHold (Theory.evaluation.atom p) (H.map (·.relocate (ctxLoc Δ))) &&
    ((H ++ D).map (·.relocate (ctxLoc Δ))).all (·.typedAt p) &&
    (D.map (·.relocate (ctxLoc Δ))).any fun q => evalAt p q == some (.bool false)

/-- A predicate that evaluates to `false` at a point does not hold there. -/
theorem not_allHold_of_false {p : EvalPoint} {D : List Predicate}
    (h : (D.any fun q => evalAt p q == some (.bool false)) = true) :
    Predicate.allHold (Theory.evaluation.atom p) D = false := by
  obtain ⟨q, hq, hf⟩ := List.any_eq_true.mp h
  apply Bool.eq_false_iff.mpr
  intro hall
  have hh := (Predicate.allHold_iff _ _).mp hall q hq
  rw [Theory.evaluation.holds_atom, beq_iff_eq.mp hf] at hh
  exact absurd hh (by decide)

theorem refutes_entails {p : EvalPoint} {Δ : List Binder} {t : Ty} {H D : List Predicate}
    (h : refutes p Δ t H D = true) : ¬ Theory.evaluation.Entails Δ t H D := by
  simp only [refutes, Bool.and_eq_true] at h
  intro hent
  have hD := hent p (inBinders_of_readInBinders Δ p h.1.1.1.1) ((readInBase_iff p t).mp h.1.1.1.2)
    h.1.1.2
  rw [not_allHold_of_false h.2] at hD
  exact Bool.false_ne_true hD

/-! ## Searching for a refutation -/

/-- The literals a predicate's evaluated positions spell. -/
def Predicate.evaluatedLits : Predicate → List Lit
  | .litInt n => [.int n]
  | .litBool b => [.bool b]
  | .litStr s => [.str s]
  | .litUnit => [.unit]
  | .unop _ a => a.evaluatedLits
  | .binop _ a b => a.evaluatedLits ++ b.evaluatedLits
  | _ => []

/-- The free names a predicate's evaluated positions read: what a point has to give a value for. -/
def Predicate.evaluatedNames : Predicate → List String
  | .var x => [x]
  | .unop _ a => a.evaluatedNames
  | .binop _ a b => a.evaluatedNames ++ b.evaluatedNames
  | _ => []

/-- The locations a predicate's evaluated positions read. -/
def Predicate.evaluatedLocs : Predicate → List Loc
  | .unop _ a => a.evaluatedLocs
  | .binop _ a b => a.evaluatedLocs ++ b.evaluatedLocs
  | q => q.asLoc.toList

/-- The types of a context's binders, innermost first. -/
def contextTypes : List Binder → List Ty
  | [] => []
  | .dom d :: Δ => d :: contextTypes Δ
  | .root x :: Δ => x :: contextTypes Δ
  | .alias _ :: Δ => contextTypes Δ

/-- The leaves of a context's binder values at their locations, the first binder's at root `𝑟`. -/
def contextLeaves : Nat → List Binder → List (Loc × Ty)
  | _, [] => []
  | r, .dom d :: Δ => (d.leaves []).map (fun e => ((r, e.1), e.2)) ++ contextLeaves (r + 1) Δ
  | r, .root x :: Δ => (x.leaves []).map (fun e => ((r, e.1), e.2)) ++ contextLeaves (r + 1) Δ
  | r, .alias _ :: Δ => contextLeaves r Δ

/-- A candidate point: a literal at each location it names, and one for each free name it names. A
location or name it does not name holds none. -/
abbrev Candidate := List (Loc × Lit) × List (String × Lit)

def Candidate.point (c : Candidate) : EvalPoint :=
  (fun l => c.1.lookup l, fun x => c.2.lookup x)

/-- The literals a search tries: a few small `Int`s, each `Int` the predicates spell and its two
neighbours, the edges of the types' ranges, both `Bool`s, the empty `String`, unit, and every other
literal the predicates spell. -/
def candidateLits (ts : List Ty) (ps : List Predicate) : List Lit :=
  let lits := ps.flatMap (·.evaluatedLits)
  let edges : List Int := ts.flatMap fun t => (t.leaves []).flatMap fun
    | (_, .uintRange n) => [(n : Int) - 1, (n : Int)]
    | _ => []
  let spelled : List Int := lits.filterMap fun
    | .int n => some n
    | _ => none
  let ints : List Int := [-1, 0, 1, 2] ++ edges ++ spelled.flatMap (fun n => [n - 1, n, n + 1])
  let others := lits.filter fun
    | .int _ => false
    | _ => true
  ((ints.map Lit.int) ++ [Lit.bool true, Lit.bool false, Lit.str "", Lit.unit] ++ others).eraseDups

/-- Every way of giving each slot a literal from its own pool, at most `budget` of them. -/
def assignmentsBy {κ : Type} (budget : Nat) : List (κ × List Lit) → List (List (κ × Lit))
  | [] => [[]]
  | (k, pool) :: rest =>
      let tail := assignmentsBy budget rest
      (pool.flatMap fun l => tail.map ((k, l) :: ·)).take budget

/-- The candidates a search tries for the answer that `H` entails `D` at `t` in the context `Δ`:
each leaf of the element and of the binders that the theory reads takes the literals the search
tries that are in it, and a location past the context or a free name takes any of them, at most
65536 candidates in all. -/
def refutationCandidates (Δ : List Binder) (t : Ty) (H D : List Predicate) : List Candidate :=
  let ps := (H ++ D).map (·.relocate (ctxLoc Δ))
  let tys := t :: contextTypes Δ
  let pool := candidateLits tys (ps ++ tys.flatMap (·.liftedRefinements []))
  let leaves := (t.leaves []).map (fun e => ((0, e.1), e.2)) ++ contextLeaves 1 Δ
  let slots := (leaves.filter (·.2.isReadLeaf)).map fun e =>
    (e.1, pool.filter fun l => readInLeaf (fun _ => some l, fun _ => none) [] e.2)
  let past := ((ps.flatMap (·.evaluatedLocs)).eraseDups.filter fun l =>
    (contextTypes Δ).length < l.1).map (·, pool)
  let names := (ps.flatMap (·.evaluatedNames)).eraseDups
  let atLocs := assignmentsBy 4096 (slots ++ past)
  let atNames := assignmentsBy (65536 / max 1 atLocs.length) (names.map (·, pool))
  atLocs.flatMap fun a => atNames.map fun r => (a, r)

/-- A candidate that refutes the answer that `H` entails `D` at `t` in `Δ`, if the search finds one. -/
def searchRefutation (Δ : List Binder) (t : Ty) (H D : List Predicate) : Option Candidate :=
  (refutationCandidates Δ t H D).find? fun c => refutes c.point Δ t H D

theorem searchRefutation_refutes {Δ : List Binder} {t : Ty} {H D : List Predicate} {c : Candidate}
    (h : searchRefutation Δ t H D = some c) : refutes c.point Δ t H D = true :=
  List.find?_some (p := fun c : Candidate => refutes c.point Δ t H D) h

/- The search refutes a wrong answer and finds nothing against a right one. -/
#guard (searchRefutation [] (.base .int) [.binop "gt" .elem (.litInt 1)]
  [.binop "gt" .elem (.litInt 2)]).isSome
#guard (searchRefutation [] (.base .int) [.binop "gt" .elem (.litInt 2)]
  [.binop "gt" .elem (.litInt 1)]).isNone
#guard (searchRefutation [] (.base .int) [.binop "lt" .elem (.litInt 4)] (rangeBound 3)).isSome
#guard (searchRefutation [] (.uintRange 3) [] (rangeBound 3)).isNone
#guard (searchRefutation [] (.base .int) [.binop "eq" .elem (.var "x")]
  [.binop "eq" (.var "x") .elem]).isNone
/- A point giving a name a literal of another type than its comparisons read refutes nothing, and
neither does a predicate that does not evaluate. -/
#guard (searchRefutation [] (.base .int) []
  [.binop "or" (.binop "eq" (.var "x") (.litBool true))
    (.binop "eq" (.var "x") (.litBool false))]).isNone
#guard (searchRefutation [] (.base .int) []
  [.binop "eq" (.app .elem .elem) (.app .elem .elem)]).isNone
/- A `not` refutes only where it negates a `Bool`: at no point the solver reads do `__elem < x` and
`__elem >= x` both fail, though both fail to evaluate where `x` is a `Bool`. -/
#guard (searchRefutation [] (.base .int)
  [.unop "not" (.binop "lt" .elem (.var "x")), .unop "not" (.binop "ge" .elem (.var "x"))]
  [.binop "lt" .elem (.litInt 0)]).isNone
/- At a product the search reads each position. -/
#guard (searchRefutation [] (.tuple [.base .int, .base .int]) []
  [.binop "eq" (.proj .elem (.idx 0)) (.proj .elem (.idx 1))]).isSome
#guard (searchRefutation [] (.tuple [.uintRange 1, .base .int]) []
  [.binop "eq" (.proj .elem (.idx 0)) (.litInt 0)]).isNone
#guard (searchRefutation [] (.tuple [.base .int, .base .int])
  [.binop "or"
    (.binop "and" (.binop "eq" (.proj .elem (.idx 0)) (.litInt 0))
      (.binop "eq" (.proj .elem (.idx 1)) (.litInt 0)))
    (.binop "and" (.binop "eq" (.proj .elem (.idx 0)) (.litInt 1))
      (.binop "eq" (.proj .elem (.idx 1)) (.litInt 1)))]
  [.binop "eq" (.proj .elem (.idx 0)) (.proj .elem (.idx 1))]).isNone
/- A binder's value is one of its type's: under `(x: {Int | __elem >= 5})` the binder is at least 0,
and under `(x: Int)` it need not be. -/
#guard (searchRefutation [.dom (.refined (.base .int) [.binop "ge" .elem (.litInt 5)])] (.base .int)
  [] [.binop "ge" (.piBound 0) (.litInt 0)]).isNone
#guard (searchRefutation [.dom (.base .int)] (.base .int) []
  [.binop "ge" (.piBound 0) (.litInt 0)]).isSome
/- A context's alias reads its root's value at a path: with the root a pair whose position 0 is at
least 5, the alias of position 0 is at least 0. -/
#guard (searchRefutation
  [.alias [.idx 0], .root (.tuple [.refined (.base .int) [.binop "ge" .elem (.litInt 5)], .base .int])]
  (.base .int) [] [.binop "ge" (.piBound 0) (.litInt 0)]).isNone

end CclFormal
