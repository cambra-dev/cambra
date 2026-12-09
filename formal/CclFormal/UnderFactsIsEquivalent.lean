import CclFormal.Coalesce

/-!
# Reading a type under facts that hold keeps the type

`Ty.underFacts facts t` (`Coalesce.lean`) reads each refinement of `t` with every part that one of
`facts` entails taken as true. Where the facts hold, the reading changes no value: `t` and
`t.underFacts facts` are each a subtype of the other (`subtyping_underFacts`). The facts are
predicates about the binders around `t` and read no path of its value (`Predicate.readPaths`), so
they hold at every path of the value alike.

A negative compute-function slot reads its materialized codomain under its merged domain's binder
facts (`codomainUnder`). The bound proof (`MaterializedMergeIsABound.lean`) removes that reading
with this equivalence, in the context where the binder lies in the merged domain.
-/

namespace CclFormal

open CompactTy

/-! ## Predicates that read no path -/

theorem Predicate.asPath_atBinder : (q : Predicate) → q.atBinder.asPath = none
  | .elem => rfl
  | .proj a k => by simp [Predicate.atBinder, Predicate.asPath, Predicate.asPath_atBinder a]
  | .piBound _ | .unop _ _ | .binop _ _ _ | .app _ _ | .lam _ | .cast _ _ | .var _ | .litInt _
  | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

/-- A predicate read at a binder reads no path of the value: its element became the binder. -/
theorem Predicate.readPaths_atBinder : (q : Predicate) → q.atBinder.readPaths = []
  | .elem => rfl
  | .proj a k => by
      simp only [Predicate.atBinder, Predicate.readPaths, Predicate.asPath_atBinder a]
      exact Predicate.readPaths_atBinder a
  | .unop _ a => by
      simp only [Predicate.atBinder, Predicate.readPaths]
      exact Predicate.readPaths_atBinder a
  | .binop _ a b => by
      simp only [Predicate.atBinder, Predicate.readPaths, Predicate.readPaths_atBinder a,
        Predicate.readPaths_atBinder b, List.append_nil]
  | .app f a => by
      simp only [Predicate.atBinder, Predicate.readPaths, Predicate.readPaths_atBinder f,
        Predicate.readPaths_atBinder a, List.append_nil]
  | .lam b => by
      simp only [Predicate.atBinder, Predicate.readPaths]
      exact Predicate.readPaths_atBinder b
  | .cast v _ => by
      simp only [Predicate.atBinder, Predicate.readPaths]
      exact Predicate.readPaths_atBinder v
  | .piBound _ | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Predicate.asPath_weaken : (q : Predicate) → q.weaken.asPath = q.asPath
  | .elem => rfl
  | .proj a k => by simp [Predicate.weaken, Predicate.asPath, Predicate.asPath_weaken a]
  | .piBound _ | .unop _ _ | .binop _ _ _ | .app _ _ | .lam _ | .cast _ _ | .var _ | .litInt _
  | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Predicate.readPaths_weaken : (q : Predicate) → q.weaken.readPaths = q.readPaths
  | .elem => rfl
  | .proj a k => by
      simp only [Predicate.weaken, Predicate.readPaths, Predicate.asPath_weaken a,
        Predicate.readPaths_weaken a]
  | .unop _ a => by
      simp only [Predicate.weaken, Predicate.readPaths, Predicate.readPaths_weaken a]
  | .binop _ a b => by
      simp only [Predicate.weaken, Predicate.readPaths, Predicate.readPaths_weaken a,
        Predicate.readPaths_weaken b]
  | .app f a => by
      simp only [Predicate.weaken, Predicate.readPaths, Predicate.readPaths_weaken f,
        Predicate.readPaths_weaken a]
  | .lam b => by
      simp only [Predicate.weaken, Predicate.readPaths, Predicate.readPaths_weaken b]
  | .cast v _ => by
      simp only [Predicate.weaken, Predicate.readPaths, Predicate.readPaths_weaken v]
  | .piBound _ | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

/-- A predicate reading no path of the value reads the binder it moves under as `weaken` does. -/
theorem Predicate.atBinder_eq_weaken : (q : Predicate) → q.readPaths = [] → q.atBinder = q.weaken
  | .elem, h => by simp [Predicate.readPaths] at h
  | .proj a k, h => by
      cases ha : a.asPath with
      | some σ => simp [Predicate.readPaths, ha] at h
      | none =>
        simp only [Predicate.readPaths, ha] at h
        simp only [Predicate.atBinder, Predicate.weaken, Predicate.atBinder_eq_weaken a h]
  | .unop _ a, h => by
      simp only [Predicate.readPaths] at h
      simp only [Predicate.atBinder, Predicate.weaken, Predicate.atBinder_eq_weaken a h]
  | .binop _ a b, h => by
      simp only [Predicate.readPaths, List.append_eq_nil_iff] at h
      simp only [Predicate.atBinder, Predicate.weaken, Predicate.atBinder_eq_weaken a h.1,
        Predicate.atBinder_eq_weaken b h.2]
  | .app f a, h => by
      simp only [Predicate.readPaths, List.append_eq_nil_iff] at h
      simp only [Predicate.atBinder, Predicate.weaken, Predicate.atBinder_eq_weaken f h.1,
        Predicate.atBinder_eq_weaken a h.2]
  | .lam b, h => by
      simp only [Predicate.readPaths] at h
      simp only [Predicate.atBinder, Predicate.weaken, Predicate.atBinder_eq_weaken b h]
  | .cast v _, h => by
      simp only [Predicate.readPaths] at h
      simp only [Predicate.atBinder, Predicate.weaken, Predicate.atBinder_eq_weaken v h]
  | .piBound _, _ | .var _, _ | .litInt _, _ | .litBool _, _ | .litStr _, _ | .litUnit, _
  | .boundVar _, _ => rfl

/-- A predicate reading no path of the value is the same predicate read at any path. -/
theorem Predicate.lift_of_readPaths_nil (π : Path) :
    (q : Predicate) → q.readPaths = [] → q.lift π = q
  | .elem, h => by simp [Predicate.readPaths] at h
  | .proj a k, h => by
      cases ha : a.asPath with
      | some σ => simp [Predicate.readPaths, ha] at h
      | none =>
        simp only [Predicate.readPaths, ha] at h
        simp only [Predicate.lift, Predicate.lift_of_readPaths_nil π a h]
  | .unop _ a, h => by
      simp only [Predicate.readPaths] at h
      simp only [Predicate.lift, Predicate.lift_of_readPaths_nil π a h]
  | .binop _ a b, h => by
      simp only [Predicate.readPaths, List.append_eq_nil_iff] at h
      simp only [Predicate.lift, Predicate.lift_of_readPaths_nil π a h.1,
        Predicate.lift_of_readPaths_nil π b h.2]
  | .app f a, h => by
      simp only [Predicate.readPaths, List.append_eq_nil_iff] at h
      simp only [Predicate.lift, Predicate.lift_of_readPaths_nil π f h.1,
        Predicate.lift_of_readPaths_nil π a h.2]
  | .lam b, h => by
      simp only [Predicate.readPaths] at h
      simp only [Predicate.lift, Predicate.lift_of_readPaths_nil π b h]
  | .cast v _, h => by
      simp only [Predicate.readPaths] at h
      simp only [Predicate.lift, Predicate.lift_of_readPaths_nil π v h]
  | .piBound _, _ | .var _, _ | .litInt _, _ | .litBool _, _ | .litStr _, _ | .litUnit, _
  | .boundVar _, _ => rfl

/-! ## Weakening read through a relocation

`Predicate.weakenBy 𝑖` is the relocation reading binder `𝑗` at binder `𝑗 + 𝑖`
(`Predicate.weakenBy_eq_relocate`). A fact about the binders around a tuple, weakened by `𝑖` for
position `𝑖`, reads at the tuple's root as the fact itself (`Predicate.relocate_telescope_weakenBy`):
the telescope sends binder `𝑗 + 𝑖` of position `𝑖` to binder `𝑗` around the tuple. -/

theorem Predicate.relocateTarget_atLoc {ρ : Nat → Loc} {l : Loc} (hl : l.1 ≠ 0)
    (h : (l.relocate ρ).1 ≠ 0) : (Predicate.atLoc l).relocateTarget ρ = Predicate.atLoc (l.relocate ρ) := by
  obtain ⟨r, σ⟩ := l
  rcases r with _ | r
  · exact absurd rfl hl
  · simp only [Loc.relocate] at h
    simp [Predicate.atLoc, Predicate.relocateTarget_foldl, Predicate.root, Predicate.relocateTarget,
      Loc.relocate, List.foldl_append, h]

mutual

/-- A cast target relocated after a relocation reading every binder at a binder's location is
relocated once, through both, where the two together read every binder at a binder's location. -/
theorem Predicate.relocateTarget_relocate {ρ₁ ρ₂ : Nat → Loc} (h₁ : Loc.AtBinders ρ₁)
    (h : Loc.AtBinders fun j => (ρ₁ j).relocate ρ₂) :
    (q : Predicate) → (q.relocate ρ₁).relocateTarget ρ₂ = q.relocate fun j => (ρ₁ j).relocate ρ₂
  | .piBound j => by
      simp only [Predicate.relocate]
      exact Predicate.relocateTarget_atLoc (h₁ j) (h j)
  | .unop op a => by
      simp [Predicate.relocate, Predicate.relocateTarget, Predicate.relocateTarget_relocate h₁ h a]
  | .binop op a b => by
      simp [Predicate.relocate, Predicate.relocateTarget, Predicate.relocateTarget_relocate h₁ h a,
        Predicate.relocateTarget_relocate h₁ h b]
  | .proj a k => by
      simp [Predicate.relocate, Predicate.relocateTarget, Predicate.relocateTarget_relocate h₁ h a]
  | .app f a => by
      simp [Predicate.relocate, Predicate.relocateTarget, Predicate.relocateTarget_relocate h₁ h f,
        Predicate.relocateTarget_relocate h₁ h a]
  | .lam b => by
      simp [Predicate.relocate, Predicate.relocateTarget, Predicate.relocateTarget_relocate h₁ h b]
  | .cast v rs => by
      simp only [Predicate.relocate, Predicate.relocateTarget, Predicate.relocateTarget_relocate h₁ h v,
        Predicate.relocateTargetSeq_of_atBinders h₁, Predicate.relocateTargetSeq_of_atBinders h,
        Predicate.relocateTargetSeq_relocate h₁ h rs]
  | .elem | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Predicate.relocateTargetSeq_relocate {ρ₁ ρ₂ : Nat → Loc} (h₁ : Loc.AtBinders ρ₁)
    (h : Loc.AtBinders fun j => (ρ₁ j).relocate ρ₂) :
    (qs : List Predicate) → Predicate.relocateTargetSeq ρ₂ (qs.map (·.relocate ρ₁)) =
      qs.map (·.relocate fun j => (ρ₁ j).relocate ρ₂)
  | [] => rfl
  | q :: qs => by
      simp only [List.map_cons, Predicate.relocateTargetSeq, Predicate.relocateTarget_relocate h₁ h q,
        Predicate.relocateTargetSeq_relocate h₁ h qs]

end

/-- Relocating twice is relocating once, through the first relocation and then the second, where the
first and the two together read every binder at a binder's location; the second alone may read one
at the element's. -/
theorem Predicate.relocate_relocate' {ρ₁ ρ₂ : Nat → Loc} (h₁ : Loc.AtBinders ρ₁)
    (h : Loc.AtBinders fun j => (ρ₁ j).relocate ρ₂) :
    (q : Predicate) → (q.relocate ρ₁).relocate ρ₂ = q.relocate fun j => (ρ₁ j).relocate ρ₂
  | .piBound j => by simp only [Predicate.relocate, Predicate.relocate_atLoc]
  | .unop op a => by simp [Predicate.relocate, Predicate.relocate_relocate' h₁ h a]
  | .binop op a b => by
      simp [Predicate.relocate, Predicate.relocate_relocate' h₁ h a,
        Predicate.relocate_relocate' h₁ h b]
  | .proj a k => by simp [Predicate.relocate, Predicate.relocate_relocate' h₁ h a]
  | .app f a => by
      simp [Predicate.relocate, Predicate.relocate_relocate' h₁ h f,
        Predicate.relocate_relocate' h₁ h a]
  | .lam b => by simp [Predicate.relocate, Predicate.relocate_relocate' h₁ h b]
  | .cast v rs => by
      simp only [Predicate.relocate, Predicate.relocate_relocate' h₁ h v,
        Predicate.relocateTargetSeq_of_atBinders h₁, Predicate.relocateTargetSeq_of_atBinders h,
        Predicate.relocateTargetSeq_relocate h₁ h rs]
  | .elem | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Loc.atBinders_shift (i : Nat) : Loc.AtBinders fun j => (j + i + 1, []) :=
  fun _ => Nat.succ_ne_zero _

mutual

/-- Weakening is the relocation reading binder `𝑗` at binder `𝑗 + 1`. -/
theorem Predicate.weaken_eq_relocate :
    (q : Predicate) → q.weaken = q.relocate fun j => (j + 1 + 1, [])
  | .piBound j => by simp [Predicate.weaken, Predicate.relocate, Predicate.atLoc, Predicate.root]
  | .unop op a => by simp [Predicate.weaken, Predicate.relocate, Predicate.weaken_eq_relocate a]
  | .binop op a b => by
      simp [Predicate.weaken, Predicate.relocate, Predicate.weaken_eq_relocate a,
        Predicate.weaken_eq_relocate b]
  | .proj a k => by simp [Predicate.weaken, Predicate.relocate, Predicate.weaken_eq_relocate a]
  | .app f a => by
      simp [Predicate.weaken, Predicate.relocate, Predicate.weaken_eq_relocate f,
        Predicate.weaken_eq_relocate a]
  | .lam b => by simp [Predicate.weaken, Predicate.relocate, Predicate.weaken_eq_relocate b]
  | .cast v rs => by
      simp only [Predicate.weaken, Predicate.relocate, Predicate.weaken_eq_relocate v,
        Predicate.relocateTargetSeq_of_atBinders (Loc.atBinders_shift 1),
        Predicate.weakenSeq_eq_relocate rs]
  | .elem | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Predicate.weakenSeq_eq_relocate :
    (qs : List Predicate) → Predicate.weakenSeq qs = qs.map (·.relocate fun j => (j + 1 + 1, []))
  | [] => rfl
  | q :: qs => by
      simp only [Predicate.weakenSeq, List.map_cons, Predicate.weaken_eq_relocate q,
        Predicate.weakenSeq_eq_relocate qs]

end

/-- Weakening by `𝑖` is the relocation reading binder `𝑗` at binder `𝑗 + 𝑖`. -/
theorem Predicate.weakenBy_eq_relocate :
    (i : Nat) → (q : Predicate) → q.weakenBy i = q.relocate fun j => (j + i + 1, [])
  | 0, q => by
      have h : (fun j => ((j + 0 + 1 : Nat), ([] : Path))) = Loc.binders := by
        funext j
        simp [Loc.binders]
      rw [h, Predicate.relocate_binders]
      rfl
  | i + 1, q => by
      rw [Predicate.weakenBy, Predicate.weakenBy_eq_relocate i, Predicate.weaken_eq_relocate,
        Predicate.relocate_relocate (Loc.atBinders_shift 1) (Loc.atBinders_shift i)]
      congr 1
      funext j
      simp only [Loc.relocate, List.append_nil]
      congr 1
      omega

/-- A predicate read inside one more binder reads binder `𝑗` where `ρ` reads binder `𝑗 + 1`. -/
theorem Predicate.relocate_weaken {ρ : Nat → Loc} (h : Loc.AtBinders fun j => ρ (j + 1))
    (q : Predicate) : q.weaken.relocate ρ = q.relocate fun j => ρ (j + 1) := by
  rw [Predicate.weaken_eq_relocate, Predicate.relocate_relocate' (Loc.atBinders_shift 1)
    (fun j => by simpa [Loc.relocate] using h j)]
  congr 1
  funext j
  simp [Loc.relocate]

/-- **A predicate weakened for position `𝑖` of a tuple and read at the tuple's root is the
predicate**: position `𝑖`'s binder `𝑗 + 𝑖` is binder `𝑗` around the tuple. -/
theorem Predicate.relocate_telescope_weakenBy (π : Path) (i : Nat) (q : Predicate) :
    (q.weakenBy i).relocate (Loc.telescope π i) = q := by
  have hc : ∀ j, Loc.relocate (Loc.telescope π i) ((j + i + 1 : Nat), ([] : Path)) = Loc.binders j := by
    intro j
    have hj : ¬(j + i < i) := by omega
    simp [Loc.relocate, Loc.telescope, Loc.binders, hj]
  rw [Predicate.weakenBy_eq_relocate, Predicate.relocate_relocate' (Loc.atBinders_shift i)
    (fun j => by simp [hc j, Loc.binders])]
  calc q.relocate _ = q.relocate Loc.binders := congrArg (fun ρ => q.relocate ρ) (funext hc)
    _ = q := Predicate.relocate_binders q

theorem Predicate.weakenBy_succ' : (i : Nat) → (q : Predicate) →
    q.weakenBy (i + 1) = (q.weakenBy i).weaken
  | 0, _ => rfl
  | i + 1, q => by
      rw [Predicate.weakenBy, Predicate.weakenBy_succ' i q.weaken]
      rfl

theorem Predicate.map_weakenBy_zero (facts : List Predicate) :
    facts.map (Predicate.weakenBy 0) = facts := by
  have h : Predicate.weakenBy 0 = id := funext fun _ => rfl
  rw [h, List.map_id]

theorem Predicate.map_weakenBy_weaken (facts : List Predicate) (i : Nat) :
    (facts.map Predicate.weaken).map (Predicate.weakenBy i) = facts.map (Predicate.weakenBy (i + 1)) := by
  rw [List.map_map]
  rfl

theorem Predicate.map_weaken_weakenBy (facts : List Predicate) (i : Nat) :
    (facts.map (Predicate.weakenBy i)).map Predicate.weaken =
      facts.map (Predicate.weakenBy (i + 1)) := by
  rw [List.map_map]
  exact List.map_congr_left fun q _ => (Predicate.weakenBy_succ' i q).symm

theorem Predicate.readPaths_weakenBy : (i : Nat) → (q : Predicate) →
    (q.weakenBy i).readPaths = q.readPaths
  | 0, _ => rfl
  | i + 1, q => by rw [Predicate.weakenBy, Predicate.readPaths_weakenBy i, Predicate.readPaths_weaken]

/-! ## A predicate read under facts -/

/-- What `Predicate.underFacts` promises of `q` where the facts hold: a settled truth value is
`q`'s, and what remains holds exactly where `q` does. -/
def Settles (w : Predicate → Bool) (q : Predicate) : Bool ⊕ Predicate → Prop
  | .inl b => q.truth w = b
  | .inr q' => q'.truth w = q.truth w

/-- A discharged predicate holds wherever the facts do: `PropEntails` holds under every
assignment, the classical one included. -/
theorem Predicate.truth_of_discharges {w : Predicate → Bool} {facts : List Predicate}
    (hf : ∀ f ∈ facts, f.truth w = true) {q : Predicate} (h : discharges facts q = true) :
    q.truth w = true := by
  obtain ⟨f, hfm, he⟩ := List.any_eq_true.mp h
  have hfa : Predicate.allHold (Predicate.classical w) [f] = true := by
    simp [Predicate.allHold, Predicate.holds_classical, hf f hfm]
  have := propEntails_iff.mp he (Predicate.classical w) hfa
  simpa [Predicate.allHold, Predicate.holds_classical] using this

/-- **A predicate read under facts that hold holds as the predicate does.** -/
theorem Predicate.settles_underFacts {w : Predicate → Bool} {facts : List Predicate}
    (hf : ∀ f ∈ facts, f.truth w = true) : (q : Predicate) → Settles w q (q.underFacts facts)
  | .binop op a b => by
      have ha := Predicate.settles_underFacts hf a
      have hb := Predicate.settles_underFacts hf b
      unfold Predicate.underFacts
      by_cases hd : discharges facts (.binop op a b) = true
      · rw [if_pos hd]
        exact Predicate.truth_of_discharges hf hd
      · rw [if_neg hd]
        by_cases hand : op = "and"
        · rw [if_pos hand]
          have ht : (Predicate.binop op a b).truth w = (a.truth w && b.truth w) := by
            simp only [Predicate.truth, if_pos hand]
          generalize a.underFacts facts = ra at ha ⊢
          generalize b.underFacts facts = rb at hb ⊢
          rcases ra with b1 | a' <;> rcases rb with b2 | b' <;> (try cases b1) <;>
            (try cases b2) <;> simp_all [Settles, Predicate.truth]
        · rw [if_neg hand]
          by_cases hor : op = "or"
          · rw [if_pos hor]
            have ht : (Predicate.binop op a b).truth w = (a.truth w || b.truth w) := by
              simp only [Predicate.truth, if_neg hand, if_pos hor]
            generalize a.underFacts facts = ra at ha ⊢
            generalize b.underFacts facts = rb at hb ⊢
            rcases ra with b1 | a' <;> rcases rb with b2 | b' <;> (try cases b1) <;>
              (try cases b2) <;> simp_all [Settles, Predicate.truth]
          · rw [if_neg hor]
            rfl
  | .unop op a => by
      have ha := Predicate.settles_underFacts hf a
      unfold Predicate.underFacts
      by_cases hd : discharges facts (.unop op a) = true
      · rw [if_pos hd]
        exact Predicate.truth_of_discharges hf hd
      · rw [if_neg hd]
        by_cases hnot : op = "not"
        · rw [if_pos hnot]
          have ht : (Predicate.unop op a).truth w = !(a.truth w) := by
            simp only [Predicate.truth, if_pos hnot]
          generalize a.underFacts facts = ra at ha ⊢
          rcases ra with b1 | a' <;> simp_all [Settles, Predicate.truth]
        · rw [if_neg hnot]
          rfl
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .proj _ _
  | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => by
      unfold Predicate.underFacts
      split
      · next h => exact Predicate.truth_of_discharges hf h
      · rfl

/-- A list of refinements read under facts that hold, with every refinement settled true dropped,
holds exactly where the list does. -/
theorem all_settled {w : Predicate → Bool} {facts : List Predicate}
    (hf : ∀ f ∈ facts, f.truth w = true) :
    (es : List (Predicate × (Bool ⊕ Predicate))) → (∀ e ∈ es, e.2 = e.1.underFacts facts) →
    (es.filterMap settled).all (·.truth w) = es.all (·.1.truth w)
  | [], _ => rfl
  | (p, r) :: es, h => by
      have hp : r = p.underFacts facts := h (p, r) List.mem_cons_self
      have ih := all_settled hf es fun e he => h e (List.mem_cons_of_mem _ he)
      have hs := Predicate.settles_underFacts hf p
      rw [← hp] at hs
      rcases r with (_ | _) | q
      · have hc : ((p, Sum.inl false) :: es).filterMap settled = p :: es.filterMap settled := rfl
        rw [hc, List.all_cons, List.all_cons, ih]
      · have hc : ((p, Sum.inl true) :: es).filterMap settled = es.filterMap settled := rfl
        simp only [Settles] at hs
        rw [hc, List.all_cons, ih]
        simp only [hs, Bool.true_and]
      · have hc : ((p, Sum.inr q) :: es).filterMap settled = q :: es.filterMap settled := rfl
        simp only [Settles] at hs
        rw [hc, List.all_cons, List.all_cons, ih, hs]

/-! ## Where the facts hold

`FactsHold T Δ facts` says the facts hold wherever the binders' values are in `Δ`, their binder
references read where `Δ` holds them, as a type's refinements are read in `Δ` (`Ty.refinementsIn`).
A fact reading no path of the value reads the same at every path of it
(`Predicate.lift_of_readPaths_nil`). Under one more function binder or root it reads as
`Predicate.weaken` makes it, and a root takes no binder reference, so the facts read there
unweakened (`FactsHold.root`). An alias holds a path of the root, so at a tuple's position `𝑖` the
facts read weakened by `𝑖` (`FactsHold.positionContext`). -/

variable {T : Theory}

/-- Every fact holds wherever the binders' values are in `Δ`, read where `Δ` holds them. -/
def FactsHold (T : Theory) (Δ : List Binder) (facts : List Predicate) : Prop :=
  ∀ p, T.inBinders p Δ → Predicate.allHold (T.atom p) (facts.map (·.relocate (ctxLoc Δ))) = true

/-- A fact reading no path of the value, read where `Δ` holds it and then at the first binder, is
the fact read one binder further out. -/
theorem Predicate.atBinder_relocate_of_readPaths {Δ : List Binder} {f : Predicate}
    (hr : f.readPaths = []) :
    (f.relocate (ctxLoc Δ)).atBinder = f.weaken.relocate (Loc.cons (ctxLoc Δ)) := by
  rw [← Predicate.atBinder_relocate (ctxLoc_atBinders Δ), Predicate.atBinder_eq_weaken f hr]

theorem FactsHold.of_binder {Δ Δ' : List Binder} {facts facts' : List Predicate}
    (hmap : facts'.map (·.relocate (ctxLoc Δ')) = (facts.map (·.relocate (ctxLoc Δ))).map
      Predicate.atBinder)
    (hΔ : ∀ p, T.inBinders p Δ' → T.inBinders (T.binder p) Δ) (hf : FactsHold T Δ facts) :
    FactsHold T Δ' facts' := by
  intro p hp
  rw [hmap, Predicate.allHold_atBinder]
  have hb : (fun a => T.atom p a.atBinder) = T.atom (T.binder p) :=
    funext fun a => (T.atom_binder p a).symm
  rw [hb]
  exact hf (T.binder p) (hΔ p hp)

/-- Facts about the binders around a function type hold of its codomain's binders, one further
out. -/
theorem FactsHold.dom {Δ : List Binder} {facts : List Predicate}
    (hr : ∀ f ∈ facts, f.readPaths = []) (hf : FactsHold T Δ facts) (d : Ty) :
    FactsHold T (.dom d :: Δ) (facts.map Predicate.weaken) := by
  refine FactsHold.of_binder ?_ (fun _ hp => hp.2) hf
  rw [ctxLoc_dom, List.map_map, List.map_map]
  exact List.map_congr_left fun f hfm => (Predicate.atBinder_relocate_of_readPaths (hr f hfm)).symm

/-- Facts about the binders around a product hold of its parts' context with the product's lhs as
root: no binder reference reads the root. -/
theorem FactsHold.root {Δ : List Binder} {facts : List Predicate}
    (hr : ∀ f ∈ facts, f.readPaths = []) (hf : FactsHold T Δ facts) (x : Ty) :
    FactsHold T (.root x :: Δ) facts := by
  refine FactsHold.of_binder ?_ (fun _ hp => hp.2) hf
  rw [List.map_map]
  refine List.map_congr_left fun f hfm => ?_
  simp only [Function.comp]
  rw [Predicate.atBinder_relocate_of_readPaths (hr f hfm),
    Predicate.relocate_weaken (fun j => by simp [Loc.cons, Loc.outer])]
  rfl

/-- Facts about the binders around an alias, read one binder further out, hold where the alias is
the nearest binder. -/
theorem FactsHold.alias {Δ : List Binder} {facts : List Predicate} (hf : FactsHold T Δ facts)
    (σ : Path) : FactsHold T (.alias σ :: Δ) (facts.map Predicate.weaken) := by
  intro p hp
  have hmap : (facts.map Predicate.weaken).map (·.relocate (ctxLoc (.alias σ :: Δ))) =
      facts.map (·.relocate (ctxLoc Δ)) := by
    rw [List.map_map]
    exact List.map_congr_left fun f _ => Predicate.relocate_weaken (ctxLoc_atBinders Δ) f
  rw [hmap]
  exact hf p hp

theorem FactsHold.positionAliases {Δ : List Binder} {facts : List Predicate}
    (hf : FactsHold T Δ facts) (σ : Path) :
    (i : Nat) → FactsHold T (positionAliases σ i ++ Δ) (facts.map (Predicate.weakenBy i))
  | 0 => by
      rw [Predicate.map_weakenBy_zero]
      exact hf
  | i + 1 => by
      have h := (FactsHold.positionAliases hf σ i).alias (σ ++ [.idx i])
      rw [Predicate.map_weaken_weakenBy] at h
      exact h

theorem FactsHold.partsContext {Δ : List Binder} {facts : List Predicate}
    (hr : ∀ f ∈ facts, f.readPaths = []) (hf : FactsHold T Δ facts) (x : Ty) :
    (m : Option Path) → FactsHold T (partsContext Δ x m) facts
  | none => hf.root hr x
  | some _ => hf

/-- Facts about the binders around a tuple, weakened by `𝑖`, hold of position `𝑖`'s context. -/
theorem FactsHold.positionContext {Δ : List Binder} {facts : List Predicate}
    (hr : ∀ f ∈ facts, f.readPaths = []) (hf : FactsHold T Δ facts) (x : Ty) (m : Option Path)
    (i : Nat) : FactsHold T (positionContext Δ x m i) (facts.map (Predicate.weakenBy i)) :=
  (hf.partsContext hr x m).positionAliases _ i

theorem readPaths_map_weaken {facts : List Predicate} (hr : ∀ f ∈ facts, f.readPaths = []) :
    ∀ f ∈ facts.map Predicate.weaken, f.readPaths = [] := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  rw [Predicate.readPaths_weaken]
  exact hr g hg

theorem readPaths_map_weakenBy {facts : List Predicate} (hr : ∀ f ∈ facts, f.readPaths = [])
    (i : Nat) : ∀ f ∈ facts.map (Predicate.weakenBy i), f.readPaths = [] := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  rw [Predicate.readPaths_weakenBy]
  exact hr g hg

/-- The facts hold at the point `p` and read no path of the value. -/
structure FactsAt (T : Theory) (p : T.Point) (facts : List Predicate) : Prop where
  hold : Predicate.allHold (T.atom p) facts = true
  noPaths : ∀ f ∈ facts, f.readPaths = []

/-- A point's atoms read at `π` read `not` classically. -/
theorem Theory.atom_lift_not (T : Theory) (p : T.Point) (π : Path) (x : Predicate) :
    T.atom p ((Predicate.unop "not" x).lift π) = !(x.holds fun a => T.atom p (a.lift π)) := by
  simp only [Predicate.lift, T.atom_not, Predicate.holds_lift]

theorem Theory.holds_lift_eq_truth (T : Theory) (p : T.Point) (π : Path) (q : Predicate) :
    q.holds (fun a => T.atom p (a.lift π)) = q.truth (fun a => T.atom p (a.lift π)) :=
  Predicate.holds_eq_truth (fun x => T.atom_lift_not p π x) q

theorem FactsAt.truth_lift {p : T.Point} {facts : List Predicate} (h : FactsAt T p facts)
    (π : Path) : ∀ f ∈ facts, f.truth (fun a => T.atom p (a.lift π)) = true := by
  intro f hf
  rw [← T.holds_lift_eq_truth p π f]
  have hl := Predicate.holds_lift (T.atom p) π f
  rw [Predicate.lift_of_readPaths_nil π f (h.noPaths f hf)] at hl
  rw [← hl]
  exact (Predicate.allHold_iff _ _).mp h.hold f hf

/-- Facts holding at a point, weakened for position `𝑖` of a tuple at `π`, hold at the point
reading that position's binders at the tuple's root. -/
theorem FactsAt.telescope {p : T.Point} {facts : List Predicate} (h : FactsAt T p facts)
    (π : Path) (i : Nat) :
    FactsAt T (T.reread p (Loc.telescope π i)) (facts.map (Predicate.weakenBy i)) where
  hold := by
    rw [Theory.allHold_reread]
    simpa [List.map_map, Function.comp_def, Predicate.relocate_telescope_weakenBy] using h.hold
  noPaths := readPaths_map_weakenBy h.noPaths i

/-! ## The value at a path -/

namespace CompactTy

theorem leaves_attachRefinements (π : Path) (t : Ty) :
    (c : Option (List Predicate)) → (attachRefinements t c).leaves π = t.leaves π
  | none => rfl
  | some [] => rfl
  | some (_ :: _) => by cases t <;> simp [attachRefinements, Ty.leaves]

theorem liftedRefinements_attachRefinements (π : Path) {t : Ty} (ht : t.isRefined = false) :
    (c : Option (List Predicate)) →
      (attachRefinements t c).liftedRefinements π =
        (c.getD []).map (·.lift π) ++ t.liftedRefinements π
  | none => by simp [attachRefinements]
  | some [] => by simp [attachRefinements]
  | some (q :: qs) => by
    cases t <;> simp_all [attachRefinements, Ty.liftedRefinements, Ty.isRefined]

theorem peel_attachRefinements {t : Ty} (ht : t.isRefined = false) :
    (c : Option (List Predicate)) → (attachRefinements t c).peel.1 = t
  | none => by simp [attachRefinements, Ty.peel_of_not_refined ht]
  | some [] => by simp [attachRefinements, Ty.peel_of_not_refined ht]
  | some (q :: qs) => by
    cases t <;> simp_all [attachRefinements, Ty.peel, Ty.isRefined]

end CompactTy

/-- The point's value at `π` is in `t`'s leaves there and satisfies `t`'s refinements read there. -/
def HoldsAt (T : Theory) (p : T.Point) (π : Path) (t : Ty) : Prop :=
  (∀ e ∈ t.leaves π, T.inLeaf p e.1 e.2) ∧
    Predicate.allHold (T.atom p) (t.liftedRefinements π) = true

/-- `HoldsAt` for the positions `ts`, the first at position `i`. -/
def HoldsAtSeq (T : Theory) (p : T.Point) (π : Path) (i : Nat) (ts : List Ty) : Prop :=
  (∀ e ∈ Ty.leavesSeq π i ts, T.inLeaf p e.1 e.2) ∧
    Predicate.allHold (T.atom p) (Ty.liftedRefinementsSeq π i ts) = true

/-- `HoldsAt` for the fields `fs`. -/
def HoldsAtFields (T : Theory) (p : T.Point) (π : Path) (fs : List (String × Ty)) : Prop :=
  (∀ e ∈ Ty.leavesFields π fs, T.inLeaf p e.1 e.2) ∧
    Predicate.allHold (T.atom p) (Ty.liftedRefinementsFields π fs) = true

theorem holdsAt_refined {p : T.Point} {π : Path} {b : Ty} {ps : List Predicate} :
    HoldsAt T p π (.refined b ps) ↔
      HoldsAt T p π b ∧ Predicate.allHold (T.atom p) (ps.map (·.lift π)) = true := by
  simp only [HoldsAt, Ty.leaves, Ty.liftedRefinements, Predicate.allHold_append, Bool.and_eq_true]
  constructor
  · rintro ⟨hl, h1, h2⟩
    exact ⟨⟨hl, h2⟩, h1⟩
  · rintro ⟨⟨hl, h2⟩, h1⟩
    exact ⟨hl, h1, h2⟩

/-- Position `𝑖`'s refinements read at the tuple's root are the position's own, read at the point
reading the position's binders at the root. -/
theorem holdsAtSeq_cons {p : T.Point} {π : Path} {i : Nat} {t : Ty} {ts : List Ty} :
    HoldsAtSeq T p π i (t :: ts) ↔
      HoldsAt T (T.reread p (Loc.telescope π i)) (π ++ [.idx i]) t ∧
        HoldsAtSeq T p π (i + 1) ts := by
  simp only [HoldsAtSeq, HoldsAt, Ty.leavesSeq, Ty.liftedRefinementsSeq, List.mem_append,
    Predicate.allHold_append, Bool.and_eq_true, Theory.inLeaf_reread, Theory.allHold_reread,
    Predicate.telescopeAt]
  constructor
  · rintro ⟨hl, h1, h2⟩
    exact ⟨⟨fun e he => hl e (.inl he), h1⟩, fun e he => hl e (.inr he), h2⟩
  · rintro ⟨⟨hl1, h1⟩, hl2, h2⟩
    exact ⟨fun e he => he.elim (hl1 e) (hl2 e), h1, h2⟩

theorem holdsAtFields_cons {p : T.Point} {π : Path} {n : String} {t : Ty}
    {fs : List (String × Ty)} :
    HoldsAtFields T p π ((n, t) :: fs) ↔ HoldsAt T p (π ++ [.name n]) t ∧ HoldsAtFields T p π fs := by
  simp only [HoldsAtFields, HoldsAt, Ty.leavesFields, Ty.liftedRefinementsFields, List.mem_append,
    Predicate.allHold_append, Bool.and_eq_true]
  constructor
  · rintro ⟨hl, h1, h2⟩
    exact ⟨⟨fun e he => hl e (.inl he), h1⟩, fun e he => hl e (.inr he), h2⟩
  · rintro ⟨⟨hl1, h1⟩, hl2, h2⟩
    exact ⟨fun e he => he.elim (hl1 e) (hl2 e), h1, h2⟩

/-! ## A type read under facts -/

theorem Ty.length_underFactsSeq : (facts : List Predicate) → (ts : List Ty) →
    (Ty.underFactsSeq facts ts).length = ts.length
  | _, [] => rfl
  | facts, _ :: ts => by
      simp [Ty.underFactsSeq, Ty.length_underFactsSeq (facts.map Predicate.weaken) ts]

/-- Position `𝑖` of a tuple read under facts is read under the facts weakened by `𝑖`. -/
theorem Ty.getElem?_underFactsSeq : (facts : List Predicate) → (ts : List Ty) → (i : Nat) →
    (Ty.underFactsSeq facts ts)[i]? = ts[i]?.map (Ty.underFacts (facts.map (Predicate.weakenBy i)))
  | _, [], _ => rfl
  | facts, t :: ts, 0 => by simp [Ty.underFactsSeq, Predicate.map_weakenBy_zero]
  | facts, t :: ts, i + 1 => by
      simp only [Ty.underFactsSeq, List.getElem?_cons_succ,
        Ty.getElem?_underFactsSeq (facts.map Predicate.weaken) ts i,
        Predicate.map_weakenBy_weaken]

theorem Ty.underFactsFields_eq (facts : List Predicate) :
    (fs : List (String × Ty)) →
      Ty.underFactsFields facts fs = fs.map fun f => (f.1, f.2.underFacts facts)
  | [] => rfl
  | (n, t) :: fs => by simp [Ty.underFactsFields, Ty.underFactsFields_eq facts fs]

theorem Ty.underFactsTags_eq (facts : List Predicate) :
    (kvs : List (FieldKey × Ty)) →
      Ty.underFactsTags facts kvs = kvs.map fun f => (f.1, f.2.underFacts facts)
  | [] => rfl
  | (k, t) :: kvs => by simp [Ty.underFactsTags, Ty.underFactsTags_eq facts kvs]

/-- An unrefined type read under facts keeps its head. -/
theorem Ty.isRefined_underFacts {facts : List Predicate} :
    (t : Ty) → t.isRefined = false → (t.underFacts facts).isRefined = false
  | .refined _ _, h => by simp [Ty.isRefined] at h
  | .base _, _ | .uintRange _, _ | .dataSource _, _ | .txn, _ | .fn .., _ | .tuple _, _
  | .openTuple _, _ | .record _, _ | .variant _, _ => by simp [Ty.underFacts, Ty.isRefined]

theorem chainLimit_underFacts {facts : List Predicate} :
    (t : Ty) → t.isRefined = false → chainLimit (t.underFacts facts) = chainLimit t
  | .refined _ _, h => by simp [Ty.isRefined] at h
  | .base _, _ | .uintRange _, _ | .dataSource _, _ | .txn, _ | .fn .., _ | .tuple _, _
  | .openTuple _, _ | .record _, _ | .variant _, _ => by simp [Ty.underFacts, chainLimit]

theorem inIntChain_of_chainLimit : {t : Ty} → (chainLimit t).isSome = true → inIntChain t = true
  | .base .int, _ | .uintRange _, _ => rfl
  | .base .bool, h | .base .string, h | .base .unit, h | .dataSource _, h | .txn, h | .fn .., h
  | .tuple _, h | .openTuple _, h | .record _, h | .variant _, h | .refined _ _, h => by
      simp [chainLimit] at h

theorem chainLimit_cases {t : Ty} {leaf : Option Nat} (h : chainLimit t = some leaf) :
    (t = .base .int ∧ leaf = none) ∨ ∃ m, t = .uintRange m ∧ leaf = some m := by
  match t, h with
  | .base .int, h => exact .inl ⟨rfl, by simp [chainLimit] at h; exact h.symm⟩
  | .uintRange m, h => exact .inr ⟨m, rfl, by simp [chainLimit] at h; exact h.symm⟩

theorem Predicate.eq_ltBound_of_rangeLimit {q : Predicate} {n : Nat}
    (h : q.rangeLimit? = some n) : q = ltBound n := by
  unfold Predicate.rangeLimit? at h
  split at h
  · injection h with h
    subst h
    rfl
  · cases h

/-- Where the value at `π` is an `Int`, `__elem >= 0` holds there exactly where the value is not
negative. -/
theorem truth_geZero {p : T.Point} {π : Path} (hint : T.prim p π .int) :
    geZero.truth (fun a => T.atom p (a.lift π)) = decide (0 ≤ T.num p π) := by
  have h := T.atom_boundAt p π geZero _ hint (Predicate.boundAt_geZero _)
  simpa [Predicate.truth, geZero] using h

/-- Where the value at `π` is an `Int`, `__elem < 𝑛` holds there exactly where the value is below
`𝑛`. -/
theorem truth_ltBound {p : T.Point} {π : Path} (hint : T.prim p π .int) (n : Int) :
    (ltBound n).truth (fun a => T.atom p (a.lift π)) = decide (T.num p π < n) := by
  have h := T.atom_boundAt p π (ltBound n) _ hint (Predicate.boundAt_ltBound _ _)
  simpa [Predicate.truth, ltBound] using h

/-- A list's `all` is its two parts' under a filter. -/
theorem all_filter_split {α : Type} (P f : α → Bool) :
    (l : List α) → l.all f = ((l.filter P).all f && (l.filter fun x => !P x).all f)
  | [] => rfl
  | x :: l => by
      have ih := all_filter_split P f l
      cases hP : P x <;> cases hf : f x <;>
        simp [hP, hf, ih, Bool.and_comm]

/-- **A refinement layer read under facts that hold has the layer's values.** Over an unrefined
base, `refinedUnder` keeps each refinement's truth, and where it re-tightens a leaf of the `Int`
chain to a range, the freed bounds and the leaf hold together exactly where the range does. -/
theorem holdsAt_refinedUnder {p : T.Point} {facts : List Predicate} (hfa : FactsAt T p facts)
    (π : Path) {b : Ty} (hb : b.isRefined = false) (ps : List Predicate) :
    HoldsAt T p π (refinedUnder facts b ps) ↔
      HoldsAt T p π b ∧ Predicate.allHold (T.atom p) (ps.map (·.lift π)) = true := by
  have hfw := hfa.truth_lift π
  have hcl := T.holds_lift_eq_truth p π
  have hlifted : ∀ qs : List Predicate, Predicate.allHold (T.atom p) (qs.map (·.lift π)) =
      qs.all (·.truth fun a => T.atom p (a.lift π)) := by
    intro qs
    rw [Predicate.allHold_lift]
    simp only [Predicate.allHold]
    congr 1
    funext q
    exact hcl q
  have hread : ∀ es : List (Predicate × (Bool ⊕ Predicate)),
      (∀ e ∈ es, e ∈ ps.map fun q => (q, q.underFacts facts)) →
      ∀ e ∈ es, e.2 = e.1.underFacts facts := by
    intro es hes e he
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp (hes e he)
    rfl
  have hps : ps.all (·.truth fun a => T.atom p (a.lift π)) =
      (ps.map fun q => (q, q.underFacts facts)).all (·.1.truth fun a => T.atom p (a.lift π)) := by
    simp [List.all_map, Function.comp_def]
  unfold refinedUnder
  dsimp only
  split
  · rename_i leaf n hleaf hmin hfloor
    -- The freed entries: each one's remainder is `__elem >= 0` or a range's upper bound.
    have hfreed : ∀ e ∈ (ps.map fun q => (q, q.underFacts facts)).filter
        (fun e => freedBound e.1 e.2), ∃ q, e.2 = .inr q ∧
          q.truth (fun a => T.atom p (a.lift π)) = e.1.truth (fun a => T.atom p (a.lift π)) ∧
          (q = geZero ∨ ∃ n', q.rangeLimit? = some n') := by
      intro e he
      have hfb := (List.mem_filter.mp he).2
      have he2 := hread _ (fun e he => (List.mem_filter.mp he).1) e he
      have hs := Predicate.settles_underFacts hfw e.1
      rw [← he2] at hs
      obtain ⟨q1, r⟩ := e
      rcases r with b1 | q
      · simp [freedBound] at hfb
      · refine ⟨q, rfl, hs, ?_⟩
        simp only [freedBound, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hfb
        rcases hfb.2 with h | h
        · exact .inl h
        · obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp h
          exact .inr ⟨n', hn'⟩
    obtain ⟨hnmem, hnmin⟩ := List.min?_eq_some_iff.mp hmin
    obtain ⟨ef, hef, hefq⟩ := List.mem_filterMap.mp hnmem
    obtain ⟨eg, heg, hegq⟩ := List.any_eq_true.mp hfloor
    -- Where the value is an `Int`, the freed entries hold exactly where it is in `0..𝑛`.
    have hF : ∀ (hint : T.prim p π .int),
        (((ps.map fun q => (q, q.underFacts facts)).filter fun e => freedBound e.1 e.2).all
          (·.1.truth fun a => T.atom p (a.lift π)) = true ↔
          0 ≤ T.num p π ∧ T.num p π < n) := by
      intro hint
      rw [List.all_eq_true]
      constructor
      · intro hf
        refine ⟨?_, ?_⟩
        · obtain ⟨q, he2, hqt, -⟩ := hfreed eg heg
          rw [he2] at hegq
          simp only [beq_iff_eq] at hegq
          subst hegq
          have := hf eg heg
          rw [← hqt, truth_geZero hint] at this
          exact of_decide_eq_true this
        · obtain ⟨q, he2, hqt, -⟩ := hfreed ef hef
          rw [he2] at hefq
          have := hf ef hef
          rw [← hqt, Predicate.eq_ltBound_of_rangeLimit hefq, truth_ltBound hint] at this
          exact of_decide_eq_true this
      · rintro ⟨hge, hlt⟩ e he
        obtain ⟨q, he2, hqt, hq⟩ := hfreed e he
        rw [← hqt]
        rcases hq with rfl | ⟨n', hn'⟩
        · rw [truth_geZero hint]
          exact decide_eq_true hge
        · rw [Predicate.eq_ltBound_of_rangeLimit hn', truth_ltBound hint]
          have hle := hnmin n' (List.mem_filterMap.mpr ⟨e, he, by rw [he2]; exact hn'⟩)
          exact decide_eq_true (by omega)
    rw [HoldsAt, leaves_attachRefinements, liftedRefinements_attachRefinements π rfl, Option.getD_some,
      Predicate.allHold_append, hlifted, HoldsAt, hlifted, hps,
      all_filter_split (fun e => freedBound e.1 e.2) _ (ps.map fun q => (q, q.underFacts facts))]
    rw [all_settled hfw _ (hread _ fun e he => (List.mem_filter.mp he).1)]
    rcases chainLimit_cases hleaf with ⟨rfl, rfl⟩ | ⟨m, rfl, rfl⟩
    · -- `Int`, re-tightened to `0..𝑛`.
      simp only [Ty.leaves, Ty.liftedRefinements, Predicate.allHold_nil, Bool.and_true,
        List.mem_singleton, forall_eq, Bool.and_eq_true, Theory.inLeaf, and_true]
      constructor
      · rintro ⟨hbelow, hnf⟩
        exact ⟨hbelow.1, (hF hbelow.1).mpr ⟨hbelow.2.1, hbelow.2.2⟩, hnf⟩
      · rintro ⟨hint, hf, hnf⟩
        exact ⟨⟨hint, (hF hint).mp hf⟩, hnf⟩
    · -- `0..𝑚`, re-tightened to `0..min 𝑚 𝑛`.
      simp only [Ty.leaves, Ty.liftedRefinements, Predicate.allHold_nil, Bool.and_true,
        List.mem_singleton, forall_eq, Bool.and_eq_true, Theory.inLeaf, and_true]
      constructor
      · rintro ⟨hbelow, hnf⟩
        have h1 := Nat.min_le_left m n
        have h2 := Nat.min_le_right m n
        have := hbelow.2.2
        exact ⟨T.below_mono hbelow (Nat.min_le_left _ _),
          (hF hbelow.1).mpr ⟨hbelow.2.1, by omega⟩, hnf⟩
      · rintro ⟨hbm, hf, hnf⟩
        obtain ⟨hge, hlt⟩ := (hF hbm.1).mp hf
        refine ⟨⟨hbm.1, hge, ?_⟩, hnf⟩
        have := hbm.2.2
        omega
  · rw [HoldsAt, leaves_attachRefinements, liftedRefinements_attachRefinements π hb, Option.getD_some,
      Predicate.allHold_append, hlifted, all_settled hfw _ (hread _ fun _ h => h), HoldsAt, hlifted,
      hps]
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨hl, h1, h2⟩
      exact ⟨⟨hl, h2⟩, h1⟩
    · rintro ⟨⟨hl, h2⟩, h1⟩
      exact ⟨hl, h1, h2⟩

mutual

/-- **A type read under facts that hold has the type's values**, path by path. -/
theorem holdsAt_underFacts {p : T.Point} {facts : List Predicate} (hfa : FactsAt T p facts) :
    (t : Ty) → t.WellFormed → (π : Path) →
      (HoldsAt T p π (t.underFacts facts) ↔ HoldsAt T p π t)
  | .refined b ps, hw, π => by
      cases hw with
      | refined _ hb hwb =>
        simp only [Ty.underFacts]
        rw [holdsAt_refinedUnder hfa π (Ty.isRefined_underFacts b hb) ps,
          holdsAt_underFacts hfa b hwb π, holdsAt_refined]
  | .tuple ts, hw, π => by
      cases hw with
      | tuple hts =>
        simp only [Ty.underFacts]
        have h := holdsAtSeq_underFacts hfa ts hts π 0
        rw [Predicate.map_weakenBy_zero] at h
        exact h
  | .openTuple ts, hw, π => by
      cases hw with
      | openTuple hts =>
        simp only [Ty.underFacts]
        have h := holdsAtSeq_underFacts hfa ts hts π 0
        rw [Predicate.map_weakenBy_zero] at h
        exact h
  | .record fs, hw, π => by
      cases hw with
      | record _ hfs =>
        simp only [Ty.underFacts]
        exact holdsAtFields_underFacts hfa fs hfs π
  | .base _, _, _ | .uintRange _, _, _ | .dataSource _, _, _ | .txn, _, _ => by
      simp only [Ty.underFacts]
  | .fn .., _, π | .variant _, _, π => by
      simp [HoldsAt, Ty.underFacts, Ty.leaves, Ty.liftedRefinements, Theory.inLeaf]

/-- Position `𝑖` reads the facts weakened by `𝑖`, at the point reading its binders at the root. -/
theorem holdsAtSeq_underFacts {p : T.Point} {facts : List Predicate} (hfa : FactsAt T p facts) :
    (ts : List Ty) → (∀ t ∈ ts, t.WellFormed) → (π : Path) → (i : Nat) →
      (HoldsAtSeq T p π i (Ty.underFactsSeq (facts.map (Predicate.weakenBy i)) ts) ↔
        HoldsAtSeq T p π i ts)
  | [], _, _, _ => Iff.rfl
  | t :: ts, hw, π, i => by
      simp only [Ty.underFactsSeq]
      rw [Predicate.map_weaken_weakenBy, holdsAtSeq_cons, holdsAtSeq_cons,
        holdsAt_underFacts (hfa.telescope π i) t (hw t List.mem_cons_self) (π ++ [FieldKey.idx i]),
        holdsAtSeq_underFacts hfa ts (fun u hu => hw u (List.mem_cons_of_mem _ hu)) π (i + 1)]

theorem holdsAtFields_underFacts {p : T.Point} {facts : List Predicate} (hfa : FactsAt T p facts) :
    (fs : List (String × Ty)) → (∀ f ∈ fs, f.2.WellFormed) → (π : Path) →
      (HoldsAtFields T p π (Ty.underFactsFields facts fs) ↔ HoldsAtFields T p π fs)
  | [], _, _ => Iff.rfl
  | (n, t) :: fs, hw, π => by
      simp only [Ty.underFactsFields]
      rw [holdsAtFields_cons, holdsAtFields_cons,
        holdsAt_underFacts hfa t (hw (n, t) List.mem_cons_self) (π ++ [FieldKey.name n]),
        holdsAtFields_underFacts hfa fs (fun u hu => hw u (List.mem_cons_of_mem _ hu)) π]

end

/-- The semantic half: where the facts hold, a type and its reading under them have the same
values. -/
theorem within_underFacts {Δ : List Binder} {facts : List Predicate}
    (hr : ∀ f ∈ facts, f.readPaths = []) (hf : FactsHold T Δ facts) {t : Ty}
    (hwt : t.WellFormed) :
    T.Within Δ t (t.underFacts facts) ∧ T.Within Δ (t.underFacts facts) t := by
  have key : ∀ p, T.inBinders p Δ →
      (T.inBase p (t.underFacts facts) ∧
          Predicate.allHold (T.atom p) ((t.underFacts facts).refinementsIn Δ) = true ↔
        T.inBase p t ∧ Predicate.allHold (T.atom p) (t.refinementsIn Δ) = true) := by
    intro p hp
    have hfa : FactsAt T (T.reread p (ctxLoc Δ)) facts :=
      ⟨by rw [Theory.allHold_reread]; exact hf p hp, hr⟩
    have h := holdsAt_underFacts hfa t hwt []
    simpa only [HoldsAt, Theory.inBase, Theory.inLeaf_reread, Theory.allHold_reread,
      Ty.refinementsIn] using h
  refine ⟨fun p hp hb hx => ?_, fun p hp hb hx => ?_⟩
  · exact (key p hp).mpr ⟨hb, hx⟩
  · exact (key p hp).mp ⟨hb, hx⟩

/-! ## The structural half -/

theorem lookupBy_map_snd {α : Type} [BEq α] (g : Ty → Ty) :
    (l : List (α × Ty)) → (k : α) →
      lookupBy (l.map fun e => (e.1, g e.2)) k = (lookupBy l k).map g
  | [], _ => rfl
  | (a, t) :: l, k => by
      have ih := lookupBy_map_snd g l k
      unfold lookupBy at ih ⊢
      by_cases h : (a == k) = true
      · simp [h]
      · simp only [Bool.not_eq_true] at h
        simp only [List.map_cons, List.find?_cons, h]
        exact ih

/-- A refinement layer read under facts peels to its base, or to a range where it re-tightened a
leaf of the `Int` chain. -/
theorem peel_refinedUnder (facts : List Predicate) {b : Ty} (hb : b.isRefined = false)
    (ps : List Predicate) :
    (refinedUnder facts b ps).peel.1 = b ∨
      ∃ k, (refinedUnder facts b ps).peel.1 = .uintRange k ∧ (chainLimit b).isSome = true := by
  unfold refinedUnder
  dsimp only
  split
  · rename_i leaf _ hleaf _ _
    exact .inr ⟨_, peel_attachRefinements rfl _, by rw [hleaf]; rfl⟩
  · exact .inl (peel_attachRefinements hb _)

theorem Ty.isProduct_underFacts {facts : List Predicate} :
    (t : Ty) → t.isRefined = false → (t.underFacts facts).isProduct = t.isProduct
  | .refined _ _, h => by simp [Ty.isRefined] at h
  | .base _, _ | .uintRange _, _ | .dataSource _, _ | .txn, _ | .fn .., _ | .tuple _, _
  | .openTuple _, _ | .record _, _ | .variant _, _ => by simp [Ty.underFacts, Ty.isProduct]

theorem chainLimit_of_isProduct : {t : Ty} → t.isProduct = true → chainLimit t = none
  | .tuple _, _ | .openTuple _, _ | .record _, _ => rfl
  | .base _, h | .uintRange _, h | .dataSource _, h | .txn, h | .fn .., h | .variant _, h
  | .refined _ _, h => by simp [Ty.isProduct] at h

/-- A product and its reading under facts that hold are structurally below each other, each with any
refinement layers, where each part of the product and its reading are, in every context and mode.
A tuple's position `𝑖` reads the facts weakened by `𝑖` (`FactsHold.positionContext`). -/
theorem structurallyBelow_underFacts_product {b : Ty} (hprod : b.isProduct = true)
    (hwb : b.WellFormed)
    (ih : ∀ t, sizeOf t < sizeOf b → t.WellFormed → ∀ {Δ : List Binder} {m : Option Path}
      {facts : List Predicate}, (∀ f ∈ facts, f.readPaths = []) → FactsHold T Δ facts →
      StructurallyBelow T Δ m t (t.underFacts facts) ∧ StructurallyBelow T Δ m (t.underFacts facts) t)
    {Δ : List Binder} {m : Option Path} {facts : List Predicate}
    (hr : ∀ f ∈ facts, f.readPaths = []) (hf : FactsHold T Δ facts) {x y : Ty}
    (hx : x.peel.1 = b) (hy : y.peel.1 = b.underFacts facts) :
    StructurallyBelow T Δ m x y ∧ StructurallyBelow T Δ m y x := by
  have seq : ∀ ts : List Ty, sizeOf ts < sizeOf b → (∀ t ∈ ts, t.WellFormed) → ∀ (z : Ty),
      (∀ (i : Nat) t0 t1, ts[i]? = some t0 → (Ty.underFactsSeq facts ts)[i]? = some t1 →
        StructurallyBelow T (positionContext Δ z m i) (partMode m (.idx i)) t0 t1) ∧
      (∀ (i : Nat) t0 t1, (Ty.underFactsSeq facts ts)[i]? = some t0 → ts[i]? = some t1 →
        StructurallyBelow T (positionContext Δ z m i) (partMode m (.idx i)) t0 t1) := by
    intro ts hsz hts z
    have pos : ∀ (i : Nat) t0, ts[i]? = some t0 →
        StructurallyBelow T (positionContext Δ z m i) (partMode m (.idx i)) t0
          (t0.underFacts (facts.map (Predicate.weakenBy i))) ∧
        StructurallyBelow T (positionContext Δ z m i) (partMode m (.idx i))
          (t0.underFacts (facts.map (Predicate.weakenBy i))) t0 := fun i t0 h0 =>
      have hm := List.mem_of_getElem? h0
      ih t0 (by have := List.sizeOf_lt_of_mem hm; omega) (hts t0 hm)
        (readPaths_map_weakenBy hr i) (hf.positionContext hr z m i)
    refine ⟨fun i t0 t1 h0 h1 => ?_, fun i t0 t1 h0 h1 => ?_⟩
    · rw [Ty.getElem?_underFactsSeq, h0] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      subst h1
      exact (pos i t0 h0).1
    · rw [Ty.getElem?_underFactsSeq, h1] at h0
      simp only [Option.map_some, Option.some.injEq] at h0
      subst h0
      exact (pos i t1 h1).2
  match b, hprod, hwb with
  | .tuple ts, _, .tuple hts =>
      have hlen := Ty.length_underFactsSeq facts ts
      have h := seq ts (by simp) hts
      simp only [Ty.underFacts] at hy
      exact ⟨.tuple hx hy hlen.symm (h x).1, .tuple hy hx hlen (h y).2⟩
  | .openTuple ts, _, .openTuple hts =>
      have hlen := Ty.length_underFactsSeq facts ts
      have h := seq ts (by simp) hts
      simp only [Ty.underFacts] at hy
      exact ⟨.openTuple hx hy (Nat.le_of_eq hlen) (h x).1, .openTuple hy hx (Nat.le_of_eq hlen.symm) (h y).2⟩
  | .record fs, _, .record hnd hfs =>
      have hmem : ∀ n t, (n, t) ∈ fs → sizeOf t < sizeOf (Ty.record fs) := by
        intro n t htm
        have := List.sizeOf_lt_of_mem htm
        simp at this ⊢
        omega
      have part : ∀ (z : Ty) n t, (n, t) ∈ fs →
          StructurallyBelow T (partsContext Δ z m) (partMode m (.name n)) t (t.underFacts facts) ∧
          StructurallyBelow T (partsContext Δ z m) (partMode m (.name n)) (t.underFacts facts) t :=
        fun z n t htm => ih t (hmem n t htm) (hfs (n, t) htm) hr (hf.partsContext hr z m)
      simp only [Ty.underFacts, Ty.underFactsFields_eq] at hy
      refine ⟨.record hx hy (fun n t1 hm => ?_) (fun n t0 t1 hm hlk => ?_),
        .record hy hx (fun n t1 hm => ?_) (fun n t0 t1 hm hlk => ?_)⟩
      · obtain ⟨⟨n', t⟩, htm, heq⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        rw [lookupBy_of_mem_nodup hnd htm]
        rfl
      · obtain ⟨⟨n', t⟩, htm, heq⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        rw [lookupBy_of_mem_nodup hnd htm] at hlk
        rw [← Option.some.inj hlk]
        exact (part x n' t htm).1
      · rw [lookupBy_map_snd (fun t => t.underFacts facts), lookupBy_of_mem_nodup hnd hm]
        rfl
      · rw [lookupBy_map_snd (fun t => t.underFacts facts), lookupBy_of_mem_nodup hnd hm] at hlk
        simp only [Option.map_some, Option.some.injEq] at hlk
        subst hlk
        exact (part y n t1 hm).2

/-- The structural half: a type and its reading under facts that hold are structurally below each
other, in every context and mode. A function's domain is read under the same facts, and its
codomain under them one binder further out, in a context where the binder lies in either domain. -/
theorem structurallyBelow_underFacts : (t : Ty) → t.WellFormed → ∀ {Δ : List Binder}
    {m : Option Path} {facts : List Predicate}, (∀ f ∈ facts, f.readPaths = []) →
    FactsHold T Δ facts →
    StructurallyBelow T Δ m t (t.underFacts facts) ∧ StructurallyBelow T Δ m (t.underFacts facts) t
  | .base b, _, _, _, _, _, _ => ⟨.base b, .base b⟩
  | .uintRange _, _, _, _, _, _, _ => ⟨.chain rfl rfl, .chain rfl rfl⟩
  | .dataSource s, _, _, _, _, _, _ => ⟨.dataSource s, .dataSource s⟩
  | .txn, _, _, _, _, _, _ => ⟨.txn, .txn⟩
  | .fn n k d c, hw, Δ, m, facts, hr, hf => by
      cases hw with
      | fn hd hc =>
        have hr' := readPaths_map_weaken hr
        have sd := structurallyBelow_underFacts d hd (m := none) hr hf
        have wd := within_underFacts hr hf hd
        have sc₁ := structurallyBelow_underFacts c hc (m := none) hr'
          (hf.dom hr (d.underFacts facts))
        have wc₁ := within_underFacts hr' (hf.dom hr (d.underFacts facts)) hc
        have sc₂ := structurallyBelow_underFacts c hc (m := none) hr' (hf.dom hr d)
        have wc₂ := within_underFacts hr' (hf.dom hr d) hc
        simp only [Ty.underFacts]
        cases k with
        | compute =>
          exact ⟨.fnCompute trivial (fun h => nomatch h.1) sd.2 wd.2 sc₁.1 wc₁.1,
            .fnCompute trivial (fun h => nomatch h.1) sd.1 wd.1 sc₂.2 wc₂.2⟩
        | data =>
          exact ⟨.fnData sd.2 wd.2 sd.1 wd.1 sc₁.1 wc₁.1, .fnData sd.1 wd.1 sd.2 wd.2 sc₂.2 wc₂.2⟩
  | .tuple ts, hw, Δ, m, facts, hr, hf =>
      structurallyBelow_underFacts_product rfl hw
        (fun t _ hwt => structurallyBelow_underFacts t hwt) hr hf rfl
        (by rw [Ty.peel_of_not_refined (Ty.isRefined_underFacts _ rfl)])
  | .openTuple ts, hw, Δ, m, facts, hr, hf =>
      structurallyBelow_underFacts_product rfl hw
        (fun t _ hwt => structurallyBelow_underFacts t hwt) hr hf rfl
        (by rw [Ty.peel_of_not_refined (Ty.isRefined_underFacts _ rfl)])
  | .record fs, hw, Δ, m, facts, hr, hf =>
      structurallyBelow_underFacts_product rfl hw
        (fun t _ hwt => structurallyBelow_underFacts t hwt) hr hf rfl
        (by rw [Ty.peel_of_not_refined (Ty.isRefined_underFacts _ rfl)])
  | .variant tags, hw, Δ, m, facts, hr, hf => by
      cases hw with
      | variant hnd hts =>
        simp only [Ty.underFacts, Ty.underFactsTags_eq]
        refine ⟨.variant (fun k t0 hm => ?_) (fun k t0 t1 hm hlk => ?_)
            (fun k t0 t1 hm hlk => ?_),
          .variant (fun k t0 hm => ?_) (fun k t0 t1 hm hlk => ?_) (fun k t0 t1 hm hlk => ?_)⟩
        · rw [lookupBy_map_snd (fun t => t.underFacts facts), lookupBy_of_mem_nodup hnd hm]
          rfl
        · rw [lookupBy_map_snd (fun t => t.underFacts facts), lookupBy_of_mem_nodup hnd hm] at hlk
          simp only [Option.map_some, Option.some.injEq] at hlk
          subst hlk
          have hsz : sizeOf t0 < sizeOf tags := by
            have := List.sizeOf_lt_of_mem hm
            simp at this
            omega
          exact (structurallyBelow_underFacts t0 (hts (k, t0) hm) hr hf).1
        · rw [lookupBy_map_snd (fun t => t.underFacts facts), lookupBy_of_mem_nodup hnd hm] at hlk
          simp only [Option.map_some, Option.some.injEq] at hlk
          subst hlk
          exact (within_underFacts hr hf (hts (k, t0) hm)).1
        · obtain ⟨⟨k', t⟩, htm, heq⟩ := List.mem_map.mp hm
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          rw [lookupBy_of_mem_nodup hnd htm]
          rfl
        · obtain ⟨⟨k', t⟩, htm, heq⟩ := List.mem_map.mp hm
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          rw [lookupBy_of_mem_nodup hnd htm] at hlk
          rw [← Option.some.inj hlk]
          have hsz : sizeOf t < sizeOf tags := by
            have := List.sizeOf_lt_of_mem htm
            simp at this
            omega
          exact (structurallyBelow_underFacts t (hts (k', t) htm) hr hf).2
        · obtain ⟨⟨k', t⟩, htm, heq⟩ := List.mem_map.mp hm
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          rw [lookupBy_of_mem_nodup hnd htm] at hlk
          rw [← Option.some.inj hlk]
          exact (within_underFacts hr hf (hts (k', t) htm)).2
  | .refined b ps, hw, Δ, m, facts, hr, hf => by
      cases hw with
      | refined _ hb hwb =>
        have hpb : (Ty.refined b ps).peel.1 = b := by simp [Ty.peel, Ty.peel_of_not_refined hb]
        simp only [Ty.underFacts]
        by_cases hp : b.isProduct = true
        · have hy : (refinedUnder facts (b.underFacts facts) ps).peel.1 = b.underFacts facts := by
            rcases peel_refinedUnder facts (Ty.isRefined_underFacts (facts := facts) b hb) ps with
              h | ⟨k, _, hc⟩
            · exact h
            · rw [chainLimit_underFacts b hb, chainLimit_of_isProduct hp] at hc
              simp at hc
          exact structurallyBelow_underFacts_product hp hwb
            (fun t _ hwt => structurallyBelow_underFacts t hwt) hr hf hpb hy
        · have hp' : b.isProduct = false := by simpa using hp
          have ih := structurallyBelow_underFacts b hwb (Δ := Δ) (m := m) hr hf
          have hxp : (Ty.refined b ps).peel.1.isProduct = false := by rw [hpb]; exact hp'
          rcases peel_refinedUnder facts (Ty.isRefined_underFacts (facts := facts) b hb) ps with
            h | ⟨k, h, hc⟩
          · have hyp : (refinedUnder facts (b.underFacts facts) ps).peel.1.isProduct = false := by
              rw [h, Ty.isProduct_underFacts b hb]
              exact hp'
            refine ⟨(StructurallyBelow.peel_iff hxp hyp).mpr ?_,
              (StructurallyBelow.peel_iff hyp hxp).mpr ?_⟩ <;> rw [hpb, h]
            · exact ih.1
            · exact ih.2
          · have hyp : (refinedUnder facts (b.underFacts facts) ps).peel.1.isProduct = false := by
              rw [h]
              rfl
            rw [chainLimit_underFacts b hb] at hc
            refine ⟨(StructurallyBelow.peel_iff hxp hyp).mpr ?_,
              (StructurallyBelow.peel_iff hyp hxp).mpr ?_⟩ <;> rw [hpb, h]
            · exact .chain (inIntChain_of_chainLimit hc) rfl
            · exact .chain rfl (inIntChain_of_chainLimit hc)
termination_by t _ => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | assumption
    | (simp only [Ty.tuple.sizeOf_spec, Ty.openTuple.sizeOf_spec, Ty.record.sizeOf_spec,
          Ty.refined.sizeOf_spec, Ty.fn.sizeOf_spec, Ty.variant.sizeOf_spec] at *; omega)

/-- **A type read under facts that hold is equivalent to the type.** -/
theorem subtyping_underFacts (T : Theory) (t : Ty) {Δ : List Binder} {facts : List Predicate}
    (hwt : t.WellFormed) (hr : ∀ f ∈ facts, f.readPaths = []) (hf : FactsHold T Δ facts) :
    Subtyping T Δ t (t.underFacts facts) ∧ Subtyping T Δ (t.underFacts facts) t :=
  have s := structurallyBelow_underFacts t hwt (m := none) hr hf
  have w := within_underFacts hr hf hwt
  ⟨⟨s.1, w.1⟩, ⟨s.2, w.2⟩⟩

/-! ## Reading under facts keeps a type well-formed -/

namespace CompactTy

theorem attachRefinements_wellFormed {base : Ty} (hnr : base.isRefined = false)
    (hw : base.WellFormed) (c : Option (List Predicate)) : (attachRefinements base c).WellFormed := by
  rcases c with _ | ps
  · exact hw
  rcases ps with _ | ⟨p, ps⟩
  · exact hw
  · rw [show attachRefinements base (some (p :: ps)) = .refined base (p :: ps) from by
      cases base <;> simp_all [attachRefinements, Ty.isRefined]]
    exact .refined (by simp) hnr hw

end CompactTy

theorem refinedUnder_wellFormed (facts : List Predicate) {b : Ty} (hb : b.isRefined = false)
    (hw : b.WellFormed) (ps : List Predicate) : (refinedUnder facts b ps).WellFormed := by
  unfold refinedUnder
  dsimp only
  split
  · exact attachRefinements_wellFormed rfl (.uintRange _) _
  · exact attachRefinements_wellFormed hb hw _

theorem Ty.wellFormed_underFacts : (t : Ty) → t.WellFormed → (facts : List Predicate) →
    (t.underFacts facts).WellFormed
  | .base b, _, _ => .base b
  | .uintRange n, _, _ => .uintRange n
  | .dataSource s, _, _ => .dataSource s
  | .txn, _, _ => .txn
  | .fn n k d c, hw, facts => by
      cases hw with
      | fn hd hc =>
        exact .fn (Ty.wellFormed_underFacts d hd facts) (Ty.wellFormed_underFacts c hc _)
  | .tuple ts, hw, facts => by
      cases hw with
      | tuple hts =>
        simp only [Ty.underFacts]
        refine .tuple fun t ht => ?_
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
        rw [Ty.getElem?_underFactsSeq] at hi
        obtain ⟨t0, h0, rfl⟩ := Option.map_eq_some_iff.mp hi
        have hm := List.mem_of_getElem? h0
        have hsz : sizeOf t0 < sizeOf ts := List.sizeOf_lt_of_mem hm
        exact Ty.wellFormed_underFacts t0 (hts t0 hm) _
  | .openTuple ts, hw, facts => by
      cases hw with
      | openTuple hts =>
        simp only [Ty.underFacts]
        refine .openTuple fun t ht => ?_
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
        rw [Ty.getElem?_underFactsSeq] at hi
        obtain ⟨t0, h0, rfl⟩ := Option.map_eq_some_iff.mp hi
        have hm := List.mem_of_getElem? h0
        have hsz : sizeOf t0 < sizeOf ts := List.sizeOf_lt_of_mem hm
        exact Ty.wellFormed_underFacts t0 (hts t0 hm) _
  | .record fs, hw, facts => by
      cases hw with
      | record hnd hfs =>
        simp only [Ty.underFacts, Ty.underFactsFields_eq]
        refine .record (by simpa [List.map_map, Function.comp_def] using hnd) fun f hf => ?_
        obtain ⟨⟨n, t⟩, htm, rfl⟩ := List.mem_map.mp hf
        have hsz : sizeOf t < sizeOf fs := by
          have := List.sizeOf_lt_of_mem htm
          simp at this
          omega
        exact Ty.wellFormed_underFacts t (hfs (n, t) htm) facts
  | .variant tags, hw, facts => by
      cases hw with
      | variant hnd hts =>
        simp only [Ty.underFacts, Ty.underFactsTags_eq]
        refine .variant (by simpa [List.map_map, Function.comp_def] using hnd) fun f hf => ?_
        obtain ⟨⟨k, t⟩, htm, rfl⟩ := List.mem_map.mp hf
        have hsz : sizeOf t < sizeOf tags := by
          have := List.sizeOf_lt_of_mem htm
          simp at this
          omega
        exact Ty.wellFormed_underFacts t (hts (k, t) htm) facts
  | .refined b ps, hw, facts => by
      cases hw with
      | refined _ hb hwb =>
        simp only [Ty.underFacts]
        exact refinedUnder_wellFormed facts (Ty.isRefined_underFacts b hb)
          (Ty.wellFormed_underFacts b hwb facts) ps
termination_by t _ => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try simp
  all_goals first
    | omega
    | (simp at hsz; omega)

end CclFormal
