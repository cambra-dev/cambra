import CclFormal.Subtyping
import CclFormal.SubtypingIsReflexive
import CclFormal.SubtypingIsTransitive
import CclFormal.SubtypeCheckDecidesSubtyping

/-!
# Type classifiers

A kind classifies types. Containment preserves membership. The order gives the kind premise
of the Σ rule. Union and intersection give the least upper and greatest lower bounds.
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

inductive TypeKind (payload : Type := Ty) where
  | candidates (ds : List payload)
  | uintRanges
  | subtypesOf (bound : payload)
  | refinementsOf (bound : payload)
  | sameCarrierAs (bound : payload)
  | everyType
  | union (a b : TypeKind payload)
  | intersection (a b : TypeKind payload)
deriving Repr, DecidableEq

def TypeKind.mapTypes (f : α → β) : TypeKind α → TypeKind β
  | .candidates ds => .candidates (ds.map f)
  | .uintRanges => .uintRanges
  | .subtypesOf bound => .subtypesOf (f bound)
  | .refinementsOf bound => .refinementsOf (f bound)
  | .sameCarrierAs bound => .sameCarrierAs (f bound)
  | .everyType => .everyType
  | .union a b => .union (a.mapTypes f) (b.mapTypes f)
  | .intersection a b => .intersection (a.mapTypes f) (b.mapTypes f)

theorem TypeKind.mapTypes_compose (kind : TypeKind α) (f : α → β) (g : β → γ) :
    (kind.mapTypes f).mapTypes g = kind.mapTypes (g ∘ f) := by
  induction kind <;> simp [mapTypes, List.map_map, *]

inductive Admits : TypeKind → Ty → Prop where
  | everyType {d} : Admits .everyType d
  | uintRanges {n} : Admits .uintRanges (.uintRange n)
  | subtypesOf {k d} : Subtyping d k → Admits (.subtypesOf k) d
  | refinementsOf {k d} : RefinementMember k d → Admits (.refinementsOf k) d
  | sameCarrierAs {k d} : comparisonCarrier d = comparisonCarrier k → Admits (.sameCarrierAs k) d
  | candidates {ds d} : d ∈ ds → Admits (.candidates ds) d
  | unionLeft {a b d} : Admits a d → Admits (.union a b) d
  | unionRight {a b d} : Admits b d → Admits (.union a b) d
  | intersection {a b d} : Admits a d → Admits b d → Admits (.intersection a b) d

def ContainedIn (a b : TypeKind) : Prop :=
  ∀ d, Admits a d → Admits b d

theorem Admits.mono {a b : TypeKind} {d : Ty} (h : ContainedIn a b) (ha : Admits a d) :
    Admits b d :=
  h d ha

theorem ContainedIn.refl (a : TypeKind) : ContainedIn a a :=
  fun _ h => h

theorem ContainedIn.trans {a b c : TypeKind} (hab : ContainedIn a b) (hbc : ContainedIn b c) :
    ContainedIn a c :=
  fun d h => hbc d (hab d h)

theorem ContainedIn.candidates {ds : List Ty} {k : TypeKind}
    (h : ∀ d ∈ ds, Admits k d) : ContainedIn (.candidates ds) k := by
  intro _ hd
  cases hd with
  | candidates hm => exact h _ hm

def admitsCheck : TypeKind → Ty → Bool
  | .everyType, _ => true
  | .uintRanges, .uintRange _ => true
  | .uintRanges, _ => false
  | .subtypesOf k, d => subtypeCheck d k
  | .refinementsOf k, d => refinementMemberCheck k d
  | .sameCarrierAs k, d => comparisonCarrier d == comparisonCarrier k
  | .candidates ds, d => ds.any (Ty.beq d ·)
  | .union a b, d => admitsCheck a d || admitsCheck b d
  | .intersection a b, d => admitsCheck a d && admitsCheck b d

/-- **The check decides membership**: it accepts exactly the members, so a rejection never
refuses a member and an acceptance never admits a non-member. -/
theorem admitsCheck_iff_admits :
    (K : TypeKind) → (d : Ty) → (admitsCheck K d = true ↔ Admits K d)
  | .everyType, _ => by simp [admitsCheck, Admits.everyType]
  | .uintRanges, .uintRange _ => by simp [admitsCheck, Admits.uintRanges]
  | .uintRanges, .base _ | .uintRanges, .dataSource _ | .uintRanges, .txn
  | .uintRanges, .fn .. | .uintRanges, .tuple _ | .uintRanges, .openTuple _
  | .uintRanges, .record _
  | .uintRanges, .variant _ | .uintRanges, .refined .. => by
      simp only [admitsCheck, Bool.false_eq_true, false_iff]
      intro ha; cases ha
  | .subtypesOf k, d => by
      rw [admitsCheck, subtypeCheck_iff_subtyping]
      exact ⟨Admits.subtypesOf, fun ha => by cases ha; assumption⟩
  | .refinementsOf k, d => by
      rw [admitsCheck, refinementMemberCheck_iff]
      exact ⟨Admits.refinementsOf, fun h => by cases h; assumption⟩
  | .sameCarrierAs k, d => by
      change (Ty.beq (comparisonCarrier d) (comparisonCarrier k)) = true ↔ _
      rw [Ty.beq_iff]
      exact ⟨Admits.sameCarrierAs, fun h => by cases h; assumption⟩
  | .union a b, d => by
      simp only [admitsCheck, Bool.or_eq_true, admitsCheck_iff_admits a d,
        admitsCheck_iff_admits b d]
      exact ⟨fun h => h.elim Admits.unionLeft Admits.unionRight,
        fun h => by cases h with
                    | unionLeft h => exact Or.inl h
                    | unionRight h => exact Or.inr h⟩
  | .intersection a b, d => by
      simp only [admitsCheck, Bool.and_eq_true, admitsCheck_iff_admits a d,
        admitsCheck_iff_admits b d]
      exact ⟨fun h => Admits.intersection h.1 h.2, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩
  | .candidates ds, d => by
      simp only [admitsCheck, List.any_eq_true]
      constructor
      · rintro ⟨e, hmem, hbeq⟩
        rw [(Ty.beq_iff d e).mp hbeq]
        exact .candidates hmem
      · intro ha
        cases ha with
        | candidates hmem => exact ⟨d, hmem, (Ty.beq_iff d d).mpr rfl⟩

/-- A list covering every member of a finite classifier. -/
def TypeKind.finiteCover : TypeKind → Option (List Ty)
  | .candidates ds => some ds
  | .union a b =>
      match a.finiteCover, b.finiteCover with
      | some xs, some ys => some (xs ++ ys)
      | _, _ => none
  | .intersection a b => a.finiteCover.orElse (fun _ => b.finiteCover)
  | _ => none

theorem TypeKind.finiteCover_complete {k : TypeKind} {d : Ty}
    (member : Admits k d) {cover : List Ty} (covered : k.finiteCover = some cover) :
    d ∈ cover := by
  induction member generalizing cover with
  | candidates hm =>
      cases covered
      exact hm
  | @unionLeft a b d _ ih =>
      cases ha : a.finiteCover <;> cases hb : b.finiteCover <;>
        simp [TypeKind.finiteCover, ha, hb] at covered
      subst cover
      exact List.mem_append_left _ (ih ha)
  | @unionRight a b d _ ih =>
      cases ha : a.finiteCover <;> cases hb : b.finiteCover <;>
        simp [TypeKind.finiteCover, ha, hb] at covered
      subst cover
      exact List.mem_append_right _ (ih hb)
  | @intersection a b d _ _ left right =>
      cases ha : a.finiteCover with
      | none =>
          exact right (by simpa [TypeKind.finiteCover, ha] using covered)
      | some ds =>
          have eq : ds = cover := by simpa [TypeKind.finiteCover, ha] using covered
          subst cover
          exact left ha
  | _ => simp [TypeKind.finiteCover] at covered

theorem TypeKind.finite_members {k : TypeKind} {cover : List Ty}
    (covered : k.finiteCover = some cover) (d : Ty) :
    d ∈ cover.filter (admitsCheck k) ↔ Admits k d := by
  rw [List.mem_filter, admitsCheck_iff_admits]
  exact ⟨And.right, fun member => ⟨finiteCover_complete member covered, member⟩⟩

theorem bounded_ranges (m n : Nat) :
    Admits (.intersection .uintRanges (.refinementsOf (.uintRange n))) (.uintRange m)
    ↔ m ≤ n := by
  constructor
  · intro h
    cases h with
    | intersection _ hr =>
      cases hr with
      | refinementsOf hr =>
        have hc := (subtypeCheck_iff_subtyping _ _).mpr hr.1
        simpa [subtypeCheck] using hc
  · intro h
    exact .intersection .uintRanges (.refinementsOf ⟨.uintRange h, by simp [comparisonCarrier]⟩)

#guard subtypeCheck (.record [("x", .base .int), ("y", .base .int)]) (.record [("x", .base .int)])
#guard !refinementMemberCheck (.record [("x", .base .int)])
    (.record [("x", .base .int), ("y", .base .int)])
#guard refinementMemberCheck (.base .uint) (.uintRange 3)
#guard !(refinementMemberCheck (.base .int) (.uintRange 3))

end CclFormal
