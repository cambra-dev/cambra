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

private def comparisonTagLE : FieldKey → FieldKey → Bool
  | .idx a, .idx b => decide (a ≤ b)
  | .idx _, .name _ => true
  | .name _, .idx _ => false
  | .name a, .name b => decide (a ≤ b)

mutual
  def comparisonType : Ty → Ty
    | .refined t _ => comparisonType t
    | .uintRange _ => .base .int
    | .tuple ts => .tuple (comparisonTypes ts)
    | .openTuple ts => .openTuple (comparisonTypes ts)
    | .record fs => .record ((comparisonTypeFields fs).mergeSort fun a b => decide (a.1 ≤ b.1))
    | .variant ts => .variant ((comparisonTypeTags ts).mergeSort fun a b => comparisonTagLE a.1 b.1)
    | .fn _ kind d c => .fn none kind (comparisonType d) (comparisonType c)
    | t => t
  termination_by t => sizeOf t
  decreasing_by all_goals (simp_wf <;> omega)

  def comparisonTypes : List Ty → List Ty
    | [] => []
    | t :: ts => comparisonType t :: comparisonTypes ts
  termination_by ts => sizeOf ts
  decreasing_by all_goals (simp_wf <;> omega)

  def comparisonTypeFields : List (String × Ty) → List (String × Ty)
    | [] => []
    | (name, t) :: ts => (name, comparisonType t) :: comparisonTypeFields ts
  termination_by ts => sizeOf ts
  decreasing_by all_goals (simp_wf <;> omega)

  def comparisonTypeTags : List (FieldKey × Ty) → List (FieldKey × Ty)
    | [] => []
    | (tag, t) :: ts => (tag, comparisonType t) :: comparisonTypeTags ts
  termination_by ts => sizeOf ts
  decreasing_by all_goals (simp_wf <;> omega)
end

/-! ## Lossless edges

An edge forgets part of a value when two values distinct below it are equal above it. Two rules
forget: the record rule where the lower record has a field the upper one lacks, and the open-tuple
rules where the lower tuple has a position the upper one does not list. `forgetsNothing` refuses
exactly those steps, pairing the two sides as `Subtyping` does, so a lossless edge is a subtyping
edge it accepts (`src/ccl/design/type-inference.md`, "Lossless edges"). -/

/-- Whether a type has parts an edge pairs: every type but a scalar, a data source and `txn`. -/
def Ty.isStructured : Ty → Bool
  | .fn .. | .tuple _ | .openTuple _ | .record _ | .variant _ => true
  | _ => false

mutual

/-- Whether no step pairing `lower` with `upper` forgets part of a value. Two heads no rule pairs
answer `false`, and two scalars `true`: whether they are related is `Subtyping`'s to say. -/
def forgetsNothing (lower upper : Ty) : Bool :=
  match lower, upper with
  | .refined lower _, upper => forgetsNothing lower upper
  | lower, .refined upper _ => forgetsNothing lower upper
  | .fn _ _ d0 c0, .fn _ _ d1 c1 => forgetsNothing d1 d0 && forgetsNothing c0 c1
  | .tuple a, .tuple b => a.length == b.length && forgetsNothingAt a b
  | .tuple a, .openTuple b => decide (a.length ≤ b.length) && forgetsNothingAt a b
  | .openTuple a, .openTuple b => decide (a.length ≤ b.length) && forgetsNothingAt a b
  | .record a, .record b => forgetsNoField a b
  | .variant a, .variant b => forgetsNoTag a b
  | lower, upper => !lower.isStructured && !upper.isStructured
termination_by sizeOf lower + sizeOf upper
decreasing_by all_goals (simp_wf; omega)

/-- The positions both tuples list, position by position. -/
def forgetsNothingAt (a b : List Ty) : Bool :=
  match a, b with
  | t0 :: a', t1 :: b' => forgetsNothing t0 t1 && forgetsNothingAt a' b'
  | _, _ => true
termination_by sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

/-- Every field of the lower record is a field of the upper one, looked up find-first, and its
edge forgets nothing. -/
def forgetsNoField (a b : List (String × Ty)) : Bool :=
  match a with
  | [] => true
  | (n, t0) :: rest =>
      (match _h : lookupBy b n with
        | some t1 => forgetsNothing t0 t1
        | none => false) &&
      forgetsNoField rest b
termination_by sizeOf a + sizeOf b
decreasing_by
  all_goals simp_wf
  · have := lookupBy_sizeOf _h
    omega
  · omega

/-- Every arm of the lower variant is an arm of the upper one, looked up find-first, and its edge
forgets nothing. -/
def forgetsNoTag (a b : List (FieldKey × Ty)) : Bool :=
  match a with
  | [] => true
  | (k, t0) :: rest =>
      (match _h : lookupBy b k with
        | some t1 => forgetsNothing t0 t1
        | none => false) &&
      forgetsNoTag rest b
termination_by sizeOf a + sizeOf b
decreasing_by
  all_goals simp_wf
  · have := lookupBy_sizeOf _h
    omega
  · omega

end

theorem forgetsNothing_refined_left (lower upper : Ty) (ps : List Predicate) :
    forgetsNothing (.refined lower ps) upper = forgetsNothing lower upper := by
  rw [forgetsNothing]

theorem forgetsNothing_refined_right : (lower upper : Ty) → (ps : List Predicate) →
    forgetsNothing lower (.refined upper ps) = forgetsNothing lower upper
  | .refined lower qs, upper, ps => by
      rw [forgetsNothing_refined_left, forgetsNothing_refined_right lower upper ps,
        forgetsNothing_refined_left]
  | .base _, _, _ | .uintRange _, _, _ | .dataSource _, _, _ | .txn, _, _ | .fn .., _, _
  | .tuple _, _, _ | .openTuple _, _, _ | .record _, _, _ | .variant _, _, _ => by
      rw [forgetsNothing]
      intro _ _ h
      cases h
termination_by lower _ _ => sizeOf lower

theorem forgetsNoField_iff (a b : List (String × Ty)) :
    forgetsNoField a b = true ↔
      ∀ p ∈ a, ∃ t, lookupBy b p.1 = some t ∧ forgetsNothing p.2 t = true := by
  induction a with
  | nil => simp [forgetsNoField]
  | cons first rest ih =>
      obtain ⟨n, t0⟩ := first
      rw [forgetsNoField, Bool.and_eq_true, ih]
      cases h : lookupBy b n <;> simp [h]

theorem forgetsNoTag_iff (a b : List (FieldKey × Ty)) :
    forgetsNoTag a b = true ↔
      ∀ p ∈ a, ∃ t, lookupBy b p.1 = some t ∧ forgetsNothing p.2 t = true := by
  induction a with
  | nil => simp [forgetsNoTag]
  | cons first rest ih =>
      obtain ⟨k, t0⟩ := first
      rw [forgetsNoTag, Bool.and_eq_true, ih]
      cases h : lookupBy b k <;> simp [h]

theorem forgetsNothingAt_iff : (a b : List Ty) →
    forgetsNothingAt a b = true ↔
      ∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 → forgetsNothing t0 t1 = true
  | [], _ => by simp [forgetsNothingAt]
  | _ :: _, [] => by simp [forgetsNothingAt]
  | t0 :: a, t1 :: b => by
      rw [forgetsNothingAt, Bool.and_eq_true, forgetsNothingAt_iff a b]
      constructor
      · rintro ⟨head, tail⟩ i u0 u1 h0 h1
        cases i with
        | zero =>
            simp at h0 h1
            subst h0 h1
            exact head
        | succ i => exact tail i u0 u1 (by simpa using h0) (by simpa using h1)
      · intro h
        exact ⟨h 0 t0 t1 rfl rfl, fun i u0 u1 h0 h1 => h (i + 1) u0 u1 h0 h1⟩

/-- A well-formed type's edge to itself forgets nothing. -/
theorem forgetsNothing_refl : (t : Ty) → t.WellFormed → forgetsNothing t t = true
  | .base _, _ | .uintRange _, _ | .dataSource _, _ | .txn, _ => by
      simp [forgetsNothing, Ty.isStructured]
  | .fn _ _ d c, hwf => by
      have hd := forgetsNothing_refl d hwf.fn_domain
      have hc := forgetsNothing_refl c hwf.fn_codomain
      simp [forgetsNothing, hd, hc]
  | .tuple ts, hwf => by
      rw [forgetsNothing]
      simp only [beq_self_eq_true, Bool.true_and]
      refine (forgetsNothingAt_iff ts ts).mpr fun i t0 t1 h0 h1 => ?_
      rw [h0] at h1
      cases h1
      have hm : t0 ∈ ts := List.mem_of_getElem? h0
      have hsz : sizeOf t0 < sizeOf ts := List.sizeOf_lt_of_mem hm
      exact forgetsNothing_refl t0 (hwf.tuple_mem hm)
  | .openTuple ts, hwf => by
      rw [forgetsNothing]
      simp only [Nat.le_refl, decide_true, Bool.true_and]
      refine (forgetsNothingAt_iff ts ts).mpr fun i t0 t1 h0 h1 => ?_
      rw [h0] at h1
      cases h1
      have hm : t0 ∈ ts := List.mem_of_getElem? h0
      have hsz : sizeOf t0 < sizeOf ts := List.sizeOf_lt_of_mem hm
      exact forgetsNothing_refl t0 (hwf.openTuple_mem hm)
  | .record fs, hwf => by
      cases hwf with
      | record hnd hf =>
        rw [forgetsNothing, forgetsNoField_iff]
        intro p hm
        have hsz : sizeOf p < sizeOf fs := List.sizeOf_lt_of_mem hm
        exact ⟨p.2, lookupBy_of_mem_nodup hnd hm, forgetsNothing_refl p.2 (hf p hm)⟩
  | .variant tags, hwf => by
      cases hwf with
      | variant hnd ht =>
        rw [forgetsNothing, forgetsNoTag_iff]
        intro p hm
        have hsz : sizeOf p < sizeOf tags := List.sizeOf_lt_of_mem hm
        exact ⟨p.2, lookupBy_of_mem_nodup hnd hm, forgetsNothing_refl p.2 (ht p hm)⟩
  | .refined b ps, hwf => by
      cases hwf with
      | refined _ _ hb =>
        rw [forgetsNothing_refined_left, forgetsNothing_refined_right]
        exact forgetsNothing_refl b hb
termination_by t _ => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try simp
  all_goals first
    | omega
    | (obtain ⟨n, t⟩ := p; simp at hsz ⊢; omega)
    | (simp at hsz; omega)

/-- Peeling either side leaves the verdict unchanged. -/
theorem forgetsNothing_peel_left : (a b : Ty) →
    forgetsNothing a b = forgetsNothing a.peel.1 b
  | .refined a ps, b => by
      rw [forgetsNothing_refined_left, forgetsNothing_peel_left a b]
      simp [Ty.peel]
  | .base _, _ | .uintRange _, _ | .dataSource _, _ | .txn, _ | .fn .., _
  | .tuple _, _ | .openTuple _, _ | .record _, _ | .variant _, _ => by simp [Ty.peel]
termination_by a _ => sizeOf a

theorem forgetsNothing_peel_right : (a b : Ty) →
    forgetsNothing a b = forgetsNothing a b.peel.1
  | a, .refined b ps => by
      rw [forgetsNothing_refined_right, forgetsNothing_peel_right a b]
      simp [Ty.peel]
  | _, .base _ | _, .uintRange _ | _, .dataSource _ | _, .txn | _, .fn ..
  | _, .tuple _ | _, .openTuple _ | _, .record _ | _, .variant _ => by simp [Ty.peel]
termination_by _ b => sizeOf b

/-- Peeling either side leaves the verdict unchanged. -/
theorem forgetsNothing_peel (a b : Ty) :
    forgetsNothing a b = forgetsNothing a.peel.1 b.peel.1 := by
  rw [forgetsNothing_peel_left, forgetsNothing_peel_right]

private theorem forgetsNothing_scalar_left {a b : Ty} (ha : a.isRefined = false)
    (rb : b.isRefined = false) (hb : b.isStructured = false) (h : forgetsNothing a b = true) :
    a.isStructured = false := by
  cases a <;> cases b <;> simp_all [forgetsNothing, Ty.isStructured, Ty.isRefined]

private theorem forgetsNothing_scalar_right {a b : Ty} (ra : a.isRefined = false)
    (hb : b.isRefined = false) (ha : a.isStructured = false) (h : forgetsNothing a b = true) :
    b.isStructured = false := by
  cases a <;> cases b <;> simp_all [forgetsNothing, Ty.isStructured, Ty.isRefined]

private theorem forgetsNothing_scalars {a b : Ty} (ha : a.isRefined = false)
    (hb : b.isRefined = false) (sa : a.isStructured = false) (sb : b.isStructured = false) :
    forgetsNothing a b = true := by
  cases a <;> cases b <;> simp_all [forgetsNothing, Ty.isStructured, Ty.isRefined]

private theorem forgetsNothing_fn_left {a : Ty} {n k d c} (ha : a.isRefined = false)
    (h : forgetsNothing a (.fn n k d c) = true) : ∃ n' k' d' c', a = .fn n' k' d' c' := by
  cases a <;> simp_all [forgetsNothing, Ty.isStructured, Ty.isRefined]

private theorem forgetsNothing_fn_right {b : Ty} {n k d c} (hb : b.isRefined = false)
    (h : forgetsNothing (.fn n k d c) b = true) : ∃ n' k' d' c', b = .fn n' k' d' c' := by
  cases b <;> simp_all [forgetsNothing, Ty.isStructured, Ty.isRefined]

private theorem forgetsNothing_record_left {a : Ty} {fs} (ha : a.isRefined = false)
    (h : forgetsNothing a (.record fs) = true) : ∃ fs', a = .record fs' := by
  cases a <;> simp_all [forgetsNothing, Ty.isStructured, Ty.isRefined]

/-- An edge from a record forgets nothing only to a record. -/
theorem forgetsNothing_record_right {b : Ty} {fs} (hb : b.isRefined = false)
    (h : forgetsNothing (.record fs) b = true) : ∃ fs', b = .record fs' := by
  cases b <;> simp_all [forgetsNothing, Ty.isStructured, Ty.isRefined]

private theorem forgetsNothing_variant_left {a : Ty} {ts} (ha : a.isRefined = false)
    (h : forgetsNothing a (.variant ts) = true) : ∃ ts', a = .variant ts' := by
  cases a <;> simp_all [forgetsNothing, Ty.isStructured, Ty.isRefined]

private theorem forgetsNothing_variant_right {b : Ty} {ts} (hb : b.isRefined = false)
    (h : forgetsNothing (.variant ts) b = true) : ∃ ts', b = .variant ts' := by
  cases b <;> simp_all [forgetsNothing, Ty.isStructured, Ty.isRefined]

private theorem forgetsNothing_tuple_left {a : Ty} {ts} (ha : a.isRefined = false)
    (h : forgetsNothing a (.tuple ts) = true) : ∃ ts', a = .tuple ts' := by
  cases a <;> simp_all [forgetsNothing, Ty.isStructured, Ty.isRefined]

private theorem forgetsNothing_tuple_right {b : Ty} {ts} (hb : b.isRefined = false)
    (h : forgetsNothing (.tuple ts) b = true) :
    (∃ ts', b = .tuple ts') ∨ ∃ ts', b = .openTuple ts' := by
  cases b <;> simp_all [forgetsNothing, Ty.isStructured, Ty.isRefined]

private theorem forgetsNothing_openTuple_left {a : Ty} {ts} (ha : a.isRefined = false)
    (h : forgetsNothing a (.openTuple ts) = true) :
    (∃ ts', a = .tuple ts') ∨ ∃ ts', a = .openTuple ts' := by
  cases a <;> simp_all [forgetsNothing, Ty.isStructured, Ty.isRefined]

private theorem forgetsNothing_openTuple_right {b : Ty} {ts} (hb : b.isRefined = false)
    (h : forgetsNothing (.openTuple ts) b = true) : ∃ ts', b = .openTuple ts' := by
  cases b <;> simp_all [forgetsNothing, Ty.isStructured, Ty.isRefined]

/-- Positions compose where the first list is no longer than the second. -/
private theorem forgetsNothingAt_trans : {as bs cs : List Ty} → as.length ≤ bs.length →
    (∀ x ∈ as, ∀ y ∈ bs, ∀ z ∈ cs,
      forgetsNothing x y = true → forgetsNothing y z = true → forgetsNothing x z = true) →
    forgetsNothingAt as bs = true → forgetsNothingAt bs cs = true → forgetsNothingAt as cs = true
  | [], _, _, _, _, _, _ => by simp [forgetsNothingAt]
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, _, _ => by simp [forgetsNothingAt]
  | x :: as, y :: bs, z :: cs, hlen, step, hab, hbc => by
      simp only [forgetsNothingAt, Bool.and_eq_true] at hab hbc ⊢
      refine ⟨step x (by simp) y (by simp) z (by simp) hab.1 hbc.1, ?_⟩
      exact forgetsNothingAt_trans (by simpa using hlen)
        (fun x hx y hy z hz => step x (by simp [hx]) y (by simp [hy]) z (by simp [hz]))
        hab.2 hbc.2

private theorem forgetsNoField_trans {as bs cs : List (String × Ty)}
    (step : ∀ x ∈ as, ∀ y ty, lookupBy bs x.1 = some y → lookupBy cs x.1 = some ty →
      forgetsNothing x.2 y = true → forgetsNothing y ty = true → forgetsNothing x.2 ty = true)
    (hab : forgetsNoField as bs = true) (hbc : forgetsNoField bs cs = true) :
    forgetsNoField as cs = true := by
  rw [forgetsNoField_iff] at hab hbc ⊢
  intro p hp
  obtain ⟨tb, hb, fab⟩ := hab p hp
  obtain ⟨tc, hc, fbc⟩ := hbc (p.1, tb) (lookupBy_mem hb)
  exact ⟨tc, hc, step p hp tb tc hb hc fab fbc⟩

private theorem forgetsNoTag_trans {as bs cs : List (FieldKey × Ty)}
    (step : ∀ x ∈ as, ∀ y ty, lookupBy bs x.1 = some y → lookupBy cs x.1 = some ty →
      forgetsNothing x.2 y = true → forgetsNothing y ty = true → forgetsNothing x.2 ty = true)
    (hab : forgetsNoTag as bs = true) (hbc : forgetsNoTag bs cs = true) :
    forgetsNoTag as cs = true := by
  rw [forgetsNoTag_iff] at hab hbc ⊢
  intro p hp
  obtain ⟨tb, hb, fab⟩ := hab p hp
  obtain ⟨tc, hc, fbc⟩ := hbc (p.1, tb) (lookupBy_mem hb)
  exact ⟨tc, hc, step p hp tb tc hb hc fab fbc⟩

private def ForgetsNothingTransIH (n : Nat) : Prop :=
  ∀ (a b c : Ty), sizeOf a + sizeOf b + sizeOf c ≤ n →
    forgetsNothing a b = true → forgetsNothing b c = true → forgetsNothing a c = true

private theorem forgetsNothing_trans_aux : (n : Nat) → ForgetsNothingTransIH n
  | 0 => fun a _ _ hsize => absurd hsize (by have := one_le_sizeOf a; omega)
  | n + 1 => fun a b c hsize hab hbc => by
      have IH := forgetsNothing_trans_aux n
      rw [forgetsNothing_peel] at hab hbc ⊢
      have sa := Ty.peel_fst_sizeOf_le a
      have sb := Ty.peel_fst_sizeOf_le b
      have sc := Ty.peel_fst_sizeOf_le c
      have ra := Ty.peel_fst_not_refined a
      have rb := Ty.peel_fst_not_refined b
      have rc := Ty.peel_fst_not_refined c
      generalize a.peel.1 = a' at hab ra sa ⊢
      generalize b.peel.1 = b' at hab hbc rb sb
      generalize c.peel.1 = c' at hbc rc sc ⊢
      have hsize' : sizeOf a' + sizeOf b' + sizeOf c' ≤ n + 1 := by omega
      clear hsize sa sb sc
      cases b' with
      | refined => simp [Ty.isRefined] at rb
      | base _ | uintRange _ | dataSource _ | txn =>
          exact forgetsNothing_scalars ra rc
            (forgetsNothing_scalar_left ra rfl rfl hab)
            (forgetsNothing_scalar_right rfl rc rfl hbc)
      | fn nb kb db cb =>
          obtain ⟨na, ka, da, ca, rfl⟩ := forgetsNothing_fn_left ra hab
          obtain ⟨nc, kc, dc, cc, rfl⟩ := forgetsNothing_fn_right rc hbc
          simp only [forgetsNothing, Bool.and_eq_true] at hab hbc ⊢
          simp at hsize'
          exact ⟨IH dc db da (by omega) hbc.1 hab.1, IH ca cb cc (by omega) hab.2 hbc.2⟩
      | record fb =>
          obtain ⟨fa, rfl⟩ := forgetsNothing_record_left ra hab
          obtain ⟨fc, rfl⟩ := forgetsNothing_record_right rc hbc
          rw [forgetsNothing] at hab hbc ⊢
          refine forgetsNoField_trans (fun x hx y ty hy hty fxy fyz => ?_) hab hbc
          have := List.sizeOf_lt_of_mem hx
          have := lookupBy_sizeOf hy
          have := lookupBy_sizeOf hty
          obtain ⟨_, x⟩ := x
          simp at hsize' this ⊢
          exact IH x y ty (by simp at *; omega) fxy fyz
      | variant tb =>
          obtain ⟨ta, rfl⟩ := forgetsNothing_variant_left ra hab
          obtain ⟨tc, rfl⟩ := forgetsNothing_variant_right rc hbc
          rw [forgetsNothing] at hab hbc ⊢
          refine forgetsNoTag_trans (fun x hx y ty hy hty fxy fyz => ?_) hab hbc
          have := List.sizeOf_lt_of_mem hx
          have := lookupBy_sizeOf hy
          have := lookupBy_sizeOf hty
          obtain ⟨_, x⟩ := x
          simp at hsize' this ⊢
          exact IH x y ty (by simp at *; omega) fxy fyz
      | tuple tb =>
          obtain ⟨ta, rfl⟩ := forgetsNothing_tuple_left ra hab
          have step : ∀ (tc : List Ty), sizeOf ta + sizeOf tb + sizeOf tc ≤ n →
              ∀ x ∈ ta, ∀ y ∈ tb, ∀ z ∈ tc, forgetsNothing x y = true →
                forgetsNothing y z = true → forgetsNothing x z = true :=
            fun tc hs x hx y hy z hz => by
              have := List.sizeOf_lt_of_mem hx
              have := List.sizeOf_lt_of_mem hy
              have := List.sizeOf_lt_of_mem hz
              exact IH x y z (by omega)
          rcases forgetsNothing_tuple_right rc hbc with ⟨tc, rfl⟩ | ⟨tc, rfl⟩ <;>
            simp only [forgetsNothing, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              at hab hbc ⊢ <;>
            simp at hsize'
          · exact ⟨hab.1.trans hbc.1, forgetsNothingAt_trans (by omega) (step tc (by omega))
              hab.2 hbc.2⟩
          · exact ⟨by omega, forgetsNothingAt_trans (by omega) (step tc (by omega))
              hab.2 hbc.2⟩
      | openTuple tb =>
          obtain ⟨tc, rfl⟩ := forgetsNothing_openTuple_right rc hbc
          have step : ∀ (ta : List Ty), sizeOf ta + sizeOf tb + sizeOf tc ≤ n →
              ∀ x ∈ ta, ∀ y ∈ tb, ∀ z ∈ tc, forgetsNothing x y = true →
                forgetsNothing y z = true → forgetsNothing x z = true :=
            fun ta hs x hx y hy z hz => by
              have := List.sizeOf_lt_of_mem hx
              have := List.sizeOf_lt_of_mem hy
              have := List.sizeOf_lt_of_mem hz
              exact IH x y z (by omega)
          rcases forgetsNothing_openTuple_left ra hab with ⟨ta, rfl⟩ | ⟨ta, rfl⟩ <;>
            simp only [forgetsNothing, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢ <;>
            simp at hsize'
          · exact ⟨by omega, forgetsNothingAt_trans (by omega) (step ta (by omega))
              hab.2 hbc.2⟩
          · exact ⟨by omega, forgetsNothingAt_trans (by omega) (step ta (by omega))
              hab.2 hbc.2⟩

/-- Lossless edges compose: each step of the composite pairs a step of each edge. -/
theorem forgetsNothing_trans {a b c : Ty}
    (hab : forgetsNothing a b = true) (hbc : forgetsNothing b c = true) :
    forgetsNothing a c = true :=
  forgetsNothing_trans_aux _ a b c (Nat.le_refl _) hab hbc

/-- An edge is lossless when it is a subtyping edge that forgets nothing. -/
def LosslessSubtyping (lower upper : Ty) : Prop :=
  Subtyping lower upper ∧ forgetsNothing lower upper = true

/-- Whether an edge between resolved types is lossless. -/
def losslessCheck (lower upper : Ty) : Bool :=
  subtypeCheck lower upper && forgetsNothing lower upper

theorem losslessCheck_iff (lower upper : Ty) :
    losslessCheck lower upper = true ↔ LosslessSubtyping lower upper := by
  simp only [losslessCheck, Bool.and_eq_true, LosslessSubtyping, subtypeCheck_iff_subtyping]

theorem LosslessSubtyping.refl {t : Ty} (ht : t.WellFormed) : LosslessSubtyping t t :=
  ⟨Subtyping.refl t ht, forgetsNothing_refl t ht⟩

theorem LosslessSubtyping.trans {a b c : Ty}
    (ha : a.WellFormed) (hb : b.WellFormed) (hc : c.WellFormed)
    (hab : LosslessSubtyping a b) (hbc : LosslessSubtyping b c) : LosslessSubtyping a c :=
  ⟨subtyping_trans ha hb hc hab.1 hbc.1, forgetsNothing_trans hab.2 hbc.2⟩

/-- Containment of two `LosslessSubtypesOf` kinds is the lossless edge of their bounds. -/
theorem losslessKind_containment {a b : Ty} (ha : a.WellFormed) (hb : b.WellFormed) :
    (∀ d, d.WellFormed → LosslessSubtyping d a → LosslessSubtyping d b) ↔
      LosslessSubtyping a b := by
  constructor
  · intro h
    exact h a ha (LosslessSubtyping.refl ha)
  · intro h d hd had
    exact LosslessSubtyping.trans hd ha hb had h

inductive TypeKind (payload : Type := Ty) where
  | candidates (ds : List payload)
  | uintRanges
  | subtypesOf (bound : payload)
  | losslessSubtypesOf (bound : payload)
  | losslessSupertypesOf (bound : payload)
  | everyType
  | union (a b : TypeKind payload)
  | intersection (a b : TypeKind payload)
deriving Repr, DecidableEq

def TypeKind.mapTypes (f : α → β) : TypeKind α → TypeKind β
  | .candidates ds => .candidates (ds.map f)
  | .uintRanges => .uintRanges
  | .subtypesOf bound => .subtypesOf (f bound)
  | .losslessSubtypesOf bound => .losslessSubtypesOf (f bound)
  | .losslessSupertypesOf bound => .losslessSupertypesOf (f bound)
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
  | losslessSubtypesOf {k d} : LosslessSubtyping d k → Admits (.losslessSubtypesOf k) d
  | losslessSupertypesOf {k d} : LosslessSubtyping k d → Admits (.losslessSupertypesOf k) d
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
  | .losslessSubtypesOf k, d => losslessCheck d k
  | .losslessSupertypesOf k, d => losslessCheck k d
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
  | .losslessSubtypesOf k, d => by
      rw [admitsCheck, losslessCheck_iff]
      exact ⟨Admits.losslessSubtypesOf, fun h => by cases h; assumption⟩
  | .losslessSupertypesOf k, d => by
      rw [admitsCheck, losslessCheck_iff]
      exact ⟨Admits.losslessSupertypesOf, fun h => by cases h; assumption⟩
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
    Admits (.intersection .uintRanges (.losslessSubtypesOf (.uintRange n))) (.uintRange m)
    ↔ m ≤ n := by
  constructor
  · intro h
    cases h with
    | intersection _ hr =>
      cases hr with
      | losslessSubtypesOf hr =>
        have hc := (subtypeCheck_iff_subtyping _ _).mpr hr.1
        simpa [subtypeCheck] using hc
  · intro h
    exact .intersection .uintRanges
      (.losslessSubtypesOf ⟨.uintRange h, by simp [forgetsNothing, Ty.isStructured]⟩)

/- Record width is a subtyping edge that forgets a field, so it is not lossless. -/
#guard subtypeCheck (.record [("x", .base .int), ("y", .base .int)]) (.record [("x", .base .int)])
#guard !losslessCheck (.record [("x", .base .int), ("y", .base .int)])
    (.record [("x", .base .int)])
/- So is a longer tuple below a shorter open one. -/
#guard subtypeCheck (.tuple [.base .int, .base .int]) (.openTuple [.base .int])
#guard !losslessCheck (.tuple [.base .int, .base .int]) (.openTuple [.base .int])
#guard losslessCheck (.tuple [.base .int]) (.openTuple [.base .int])
/- A variant with fewer arms, a dropped refinement and a range below `Int` keep values distinct. -/
#guard losslessCheck (.variant [(.name "red", .tuple [])])
    (.variant [(.name "red", .tuple []), (.name "green", .tuple [])])
#guard losslessCheck (.refined (.base .int) [.elem]) (.base .int)
#guard losslessCheck (.uintRange 3) (.base .int)
#guard !(losslessCheck (.uintRange 3) (.base .string))
/- A forgetting step inside an arm's payload forgets too. -/
#guard !losslessCheck (.variant [(.name "a", .record [("x", .base .int), ("y", .base .int)])])
    (.variant [(.name "a", .record [("x", .base .int)])])

end CclFormal
