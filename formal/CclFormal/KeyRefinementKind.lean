import CclFormal.TypeKind

/-!
# Refinement-preserving key kinds

`RefinementsOf(K)` admits a subtype of `K` with the same comparison carrier.
A carrier preserves record fields and tuple width. It removes refinement predicates
and reads a range as `UInt`. Equality at the carrier requires an `Equatable`
instance. This module specifies membership and containment for `RefinementsOf`.
-/

namespace CclFormal

private def carrierTagLE : FieldKey → FieldKey → Bool
  | .idx a, .idx b => decide (a ≤ b)
  | .idx _, .name _ => true
  | .name _, .idx _ => false
  | .name a, .name b => decide (a ≤ b)

mutual
  def comparisonCarrier : Ty → Ty
    | .refined t _ => comparisonCarrier t
    | .uintRange _ => .base .uint
    | .tuple ts => .tuple (carrierSequence ts)
    | .openTuple ts => .openTuple (carrierSequence ts)
    | .record fs => .record ((carrierFields fs).mergeSort fun a b => decide (a.1 ≤ b.1))
    | .variant ts => .variant ((carrierTags ts).mergeSort fun a b => carrierTagLE a.1 b.1)
    | .fn _ kind d c => .fn none kind (comparisonCarrier d) (comparisonCarrier c)
    | t => t
  termination_by t => sizeOf t
  decreasing_by all_goals (simp_wf <;> omega)

  def carrierSequence : List Ty → List Ty
    | [] => []
    | t :: ts => comparisonCarrier t :: carrierSequence ts
  termination_by ts => sizeOf ts
  decreasing_by all_goals (simp_wf <;> omega)

  def carrierFields : List (String × Ty) → List (String × Ty)
    | [] => []
    | (name, t) :: ts => (name, comparisonCarrier t) :: carrierFields ts
  termination_by ts => sizeOf ts
  decreasing_by all_goals (simp_wf <;> omega)

  def carrierTags : List (FieldKey × Ty) → List (FieldKey × Ty)
    | [] => []
    | (tag, t) :: ts => (tag, comparisonCarrier t) :: carrierTags ts
  termination_by ts => sizeOf ts
  decreasing_by all_goals (simp_wf <;> omega)
end

/-- Membership in `RefinementsOf(k)` requires subtyping and equality of carriers. -/
def RefinementMember (k d : Ty) : Prop :=
  Subtyping d k ∧ comparisonCarrier d = comparisonCarrier k

/-- Whether a resolved candidate is admitted. -/
def refinementMemberCheck (k d : Ty) : Bool :=
  subtypeCheck d k && (comparisonCarrier d == comparisonCarrier k)

theorem refinementMemberCheck_iff (k d : Ty) :
    refinementMemberCheck k d = true ↔ RefinementMember k d := by
  simp only [refinementMemberCheck, Bool.and_eq_true, RefinementMember,
    subtypeCheck_iff_subtyping]
  change (_ ∧ Ty.beq _ _ = true) ↔ _
  rw [Ty.beq_iff]

theorem refinementMember_refl {k : Ty} (hk : k.WellFormed) : RefinementMember k k :=
  ⟨Subtyping.refl k hk, rfl⟩

theorem refinementMember_trans {a b c : Ty}
    (ha : a.WellFormed) (hb : b.WellFormed) (hc : c.WellFormed)
    (hab : RefinementMember b a) (hbc : RefinementMember c b) : RefinementMember c a :=
  ⟨subtyping_trans ha hb hc hab.1 hbc.1, hab.2.trans hbc.2⟩

/-- Containment of two refinement kinds is the refinement-preserving edge of their bounds. -/
theorem refinementKind_containment {a b : Ty} (ha : a.WellFormed) (hb : b.WellFormed) :
    (∀ d, d.WellFormed → RefinementMember a d → RefinementMember b d) ↔
      RefinementMember b a := by
  constructor
  · intro h
    exact h a ha (refinementMember_refl ha)
  · intro h d hd had
    exact refinementMember_trans hd ha hb had h

/-- These kinds are contained in ordinary subtype bounds whenever their bound is below it. -/
theorem refinementKind_in_subtypes {a b d : Ty}
    (ha : a.WellFormed) (hb : b.WellFormed) (hd : d.WellFormed)
    (hab : Subtyping a b) (had : RefinementMember a d) :
    Admits (.subtypesOf b) d :=
  .subtypesOf (subtyping_trans hd ha hb had.1 hab)

def keyX : Ty := .record [("x", .base .int)]
def keyXY : Ty := .record [("x", .base .int), ("y", .base .int)]
def narrowedX : Ty := .record [("x", .refined (.base .int) [.litBool true])]

-- A narrower refinement does not change the carrier; a wider record does.
#guard subtypeCheck keyXY keyX
#guard !refinementMemberCheck keyX keyXY
#guard refinementMemberCheck keyXY (.record [("y", .base .int), ("x", .base .int)])
#guard refinementMemberCheck keyX narrowedX
#guard refinementMemberCheck (.base .uint) (.uintRange 3)
#guard !(refinementMemberCheck (.base .int) (.uintRange 3))
#guard comparisonCarrier (.tuple [keyXY, .uintRange 2]) !=
    comparisonCarrier (.tuple [keyX, .base .uint])

/-- Dense ranges have a fixed carrier, not just a subtype bound. -/
theorem ranges_in_uint_refinement_kind (n : Nat) :
    RefinementMember (.base .uint) (.uintRange n) :=
  ⟨.uintRangeUInt n, by simp [comparisonCarrier]⟩

-- The old kind order does not express this semantic containment. Adding the new kind
-- requires reconciling the old UIntRanges/SubtypesOf row before extending its lattice.
theorem ranges_in_uint_subtypes (d : Ty) (h : Admits .uintRanges d) :
    Admits (.subtypesOf (.base .uint)) d := by
  cases h with
  | uintRanges => exact .subtypesOf (.uintRangeUInt _)

theorem old_kind_order_omits_uint_ranges :
    ¬ ContainedIn .uintRanges (.subtypesOf (.base .uint)) := by
  intro h
  cases h


/-- Witness classifiers after resolving their type parameters. -/
inductive WitnessKind where
  | leaf (kind : TypeKind)
  | refinementsOf (bound : Ty)
  | union (a b : WitnessKind)
  | intersection (a b : WitnessKind)

namespace WitnessKind

def admits : WitnessKind → Ty → Prop
  | .leaf k, t => Admits k t
  | .refinementsOf k, t => RefinementMember k t
  | .union a b, t => admits a t ∨ admits b t
  | .intersection a b, t => admits a t ∧ admits b t

def admitsBool : WitnessKind → Ty → Bool
  | .leaf k, t => admitsCheck k t
  | .refinementsOf k, t => refinementMemberCheck k t
  | .union a b, t => admitsBool a t || admitsBool b t
  | .intersection a b, t => admitsBool a t && admitsBool b t

theorem admitsBool_iff (k : WitnessKind) (t : Ty) :
    admitsBool k t = true ↔ admits k t := by
  induction k with
  | leaf k => exact admitsCheck_iff_admits k t
  | refinementsOf k => exact refinementMemberCheck_iff k t
  | union a b ha hb => simp [admitsBool, admits, ha, hb]
  | intersection a b ha hb => simp [admitsBool, admits, ha, hb]

def contained (a b : WitnessKind) : Prop :=
  ∀ t, admits a t → admits b t

theorem union_is_least_upper_bound (a b : WitnessKind) :
    contained a (.union a b) ∧ contained b (.union a b) ∧
    ∀ c, contained a c → contained b c → contained (.union a b) c := by
  exact ⟨fun _ h => Or.inl h, fun _ h => Or.inr h, fun _ ha hb t h =>
    Or.elim h (ha t) (hb t)⟩

theorem intersection_is_greatest_lower_bound (a b : WitnessKind) :
    contained (.intersection a b) a ∧ contained (.intersection a b) b ∧
    ∀ c, contained c a → contained c b → contained c (.intersection a b) := by
  exact ⟨fun _ h => h.1, fun _ h => h.2, fun _ ha hb t h => ⟨ha t h, hb t h⟩⟩

theorem merge_admitsBool (join : Bool) (a b : WitnessKind) (t : Ty) :
    admitsBool (if join then .union a b else .intersection a b) t = true ↔
    (if join then admits a t ∨ admits b t else admits a t ∧ admits b t) := by
  cases join <;> simp [admitsBool_iff, admits]

/-- A shorter dense prefix is in the intersection. A longer one is outside it. -/
theorem bounded_ranges (m n : Nat) :
    admits (.intersection (.leaf .uintRanges) (.refinementsOf (.uintRange n))) (.uintRange m)
    ↔ m ≤ n := by
  constructor
  · intro h
    have hc := (subtypeCheck_iff_subtyping _ _).mpr h.2.1
    simpa [subtypeCheck] using hc
  · intro h
    exact ⟨.uintRanges, .uintRange h, by simp [comparisonCarrier]⟩

end WitnessKind

end CclFormal
