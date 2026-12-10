import CclFormal.TypeKind

namespace CclFormal

/-- Types with named Σ binders over concrete classifiers. -/
inductive WitnessType where
  | concrete (ty : Ty)
  | reference (name : Nat)
  | pair (left right : WitnessType)
  | sum (name : Nat) (kind : TypeKind) (body : WitnessType)

inductive WitnessReference where
  | bound (depth : Nat)
  | free (name : Nat)
deriving DecidableEq

def WitnessReference.read (scope : List Nat) (name : Nat) : WitnessReference :=
  match scope.findIdx? (· == name) with
  | some depth => .bound depth
  | none => .free name

inductive WitnessCorresponds : List Nat → List Nat → WitnessType → WitnessType → Prop where
  | concrete {ls rs ty} : WitnessCorresponds ls rs (.concrete ty) (.concrete ty)
  | reference {ls rs l r} : WitnessReference.read ls l = WitnessReference.read rs r →
      WitnessCorresponds ls rs (.reference l) (.reference r)
  | pair {ls rs a b c d} :
      WitnessCorresponds ls rs a c → WitnessCorresponds ls rs b d →
      WitnessCorresponds ls rs (.pair a b) (.pair c d)
  | sum {ls rs l r kind a b} :
      WitnessCorresponds (l :: ls) (r :: rs) a b →
      WitnessCorresponds ls rs (.sum l kind a) (.sum r kind b)

def witnessComparison (ls rs : List Nat) : WitnessType → WitnessType → Bool
  | .concrete a, .concrete b => a == b
  | .reference l, .reference r =>
      decide (WitnessReference.read ls l = WitnessReference.read rs r)
  | .pair a b, .pair c d => witnessComparison ls rs a c && witnessComparison ls rs b d
  | .sum l a left, .sum r b right =>
      decide (a = b) && witnessComparison (l :: ls) (r :: rs) left right
  | _, _ => false

theorem witnessComparison_iff (ls rs : List Nat) (lhs rhs : WitnessType) :
    witnessComparison ls rs lhs rhs = true ↔ WitnessCorresponds ls rs lhs rhs := by
  induction lhs generalizing ls rs rhs with
  | concrete ty =>
      cases rhs <;> simp [witnessComparison] <;> try (intro h; cases h)
      exact ⟨fun h => by cases h; exact .concrete, fun h => by cases h; rfl⟩
  | reference l =>
      cases rhs <;> simp [witnessComparison] <;> try (intro h; cases h)
      exact ⟨.reference, fun h => by cases h; assumption⟩
  | pair a b ha hb =>
      cases rhs <;> simp [witnessComparison, ha, hb] <;> try (intro h; cases h)
      exact ⟨fun h => .pair h.1 h.2, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩
  | sum l kind a ih =>
      cases rhs <;> simp [witnessComparison, ih] <;> try (intro h; cases h)
      constructor
      · rintro ⟨rfl, h⟩
        exact .sum ‹_›
      · intro h
        cases h
        exact ⟨rfl, ‹_›⟩

end CclFormal
