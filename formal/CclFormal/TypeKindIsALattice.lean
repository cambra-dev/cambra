import CclFormal.TypeKind

/-!
# Bounds in the kind order

Union is the least common superkind. Intersection is the greatest common subkind.
-/

namespace CclFormal

theorem TypeKind.union_is_least_upper_bound (a b : TypeKind) :
    ContainedIn a (.union a b) ∧ ContainedIn b (.union a b) ∧
    ∀ c, ContainedIn a c → ContainedIn b c → ContainedIn (.union a b) c := by
  refine ⟨fun _ h => .unionLeft h, fun _ h => .unionRight h, ?_⟩
  intro _ ha hb d h
  cases h with
  | unionLeft h => exact ha d h
  | unionRight h => exact hb d h

theorem TypeKind.intersection_is_greatest_lower_bound (a b : TypeKind) :
    ContainedIn (.intersection a b) a ∧ ContainedIn (.intersection a b) b ∧
    ∀ c, ContainedIn c a → ContainedIn c b → ContainedIn c (.intersection a b) := by
  refine ⟨?_, ?_, fun _ ha hb d h => .intersection (ha d h) (hb d h)⟩
  · intro _ h
    cases h with | intersection ha _ => exact ha
  · intro _ h
    cases h with | intersection _ hb => exact hb

end CclFormal
