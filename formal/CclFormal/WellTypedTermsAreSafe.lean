import CclFormal.Term
import CclFormal.SubtypingIsTransitive

/-!
# Well-typed terms are safe: progress, preservation, and refinement soundness

The proof battery over `Term.lean`'s judgment: weakening and the substitution lemma over de Bruijn
indices, `Subtyping` inversion and canonical forms modulo refinement peeling, progress (a well-typed
closed term is a value, steps, or is filter-blocked at a cast), preservation, and two corollaries,
refinement soundness and case-binder soundness. Progress and case-binder soundness hold in every
theory `Th` the judgment is read in. Preservation and refinement soundness hold in every theory with
a reading of the values (`Theory.ValueReading`).

Two structural choices keep the proofs out of transitivity's territory:

- **`Subtyping` inversions are case analyses, not inductions.** `Subtyping` is a structural
  part and a semantic part (`Theory.Within`). Every `StructurallyBelow` constructor pins both
  sides' head constructors, except a refinement layer on either side and `chain`, which relates
  two leaves of the `Int` chain outright. So peeling both sides (`StructurallyBelow.peel_to`)
  plus one non-recursive `cases` per head is all the inversion there is.
- **Typing inversions absorb subsumption chains with typing transport, not
  `Subtyping` composition.** Inverting a derivation that ends in `sub` would otherwise lean on
  transitivity of `Subtyping`. Instead `HasTy.lam_inv` returns implications of the form "whatever is
  typed at `X` is typed at `Y`" — reflexive without `Subtyping.refl`'s `WellFormed` side condition,
  and composable across a chain link-by-link, each link re-entering the typing via `HasTy.sub`
  directly. The relation carries no environments, so the transport needs no rename-invariance lemma.
-/

namespace CclFormal

variable {Th : Theory}

/-! ## Peeling -/

theorem Ty.TermFragment.peel_fst : {t : Ty} → t.TermFragment → t.peel.1.TermFragment
  | .refined _ _, .refined _ _ _ hb => by simpa [Ty.peel] using hb.peel_fst
  | .base _, h | .uintRange _, h | .dataSource _, h | .txn, h
  | .fn .., h | .tuple _, h | .openTuple _, h | .record _, h | .variant _, h => by
      simpa [Ty.peel] using h

theorem Ty.TermFragment.peel_refinements : {t : Ty} → t.TermFragment →
    ∀ p ∈ t.peel.2, p.elemOnly = true
  | .refined _ _, .refined hps _ _ hb => by
      intro p hp
      simp [Ty.peel] at hp
      rcases hp with hp | hp
      · exact hps p hp
      · exact hb.peel_refinements p hp
  | .base _, h | .uintRange _, h | .dataSource _, h | .txn, h
  | .fn .., h | .tuple _, h | .openTuple _, h | .record _, h | .variant _, h => by
      simp [Ty.peel]

/-! ## Structural inversion: peel, then one `cases` per head -/

/-- An unrefined type structurally below a function type is a function type. -/
theorem StructurallyBelow.fn_src {S : Ty} {n k d c}
    (h : StructurallyBelow Th S (.fn n k d c)) (hS : S.isRefined = false) :
    ∃ n' k' d' c', S = .fn n' k' d' c' := by
  cases h with
  | fnCompute => exact ⟨_, _, _, _, rfl⟩
  | fnData => exact ⟨_, _, _, _, rfl⟩
  | chain _ hb => simp [inIntChain] at hb
  | refinedL _ => simp [Ty.isRefined] at hS

/-- Function edge inversion: exactly the contravariant domain and the codomain edge, each a frame
of its own. -/
theorem StructurallyBelow.fn_inv {n0 n1 : Option String} {k0 k1 : FunKind} {d0 d1 c0 c1 : Ty}
    (h : StructurallyBelow Th (.fn n0 k0 d0 c0) (.fn n1 k1 d1 c1)) :
    Subtyping Th d1 d0 ∧ Subtyping Th c0 c1 := by
  cases h with
  | fnCompute _ _ hd hwd hc hwc => exact ⟨⟨hd, hwd⟩, ⟨hc, hwc⟩⟩
  | fnData hd hwd _ _ hc hwc => exact ⟨⟨hd, hwd⟩, ⟨hc, hwc⟩⟩
  | chain ha _ => simp [inIntChain] at ha

/-- An unrefined type structurally below a tuple type is a tuple type of the same width,
structurally below it position by position. -/
theorem StructurallyBelow.tuple_inv {S : Ty} {Ts : List Ty}
    (h : StructurallyBelow Th S (.tuple Ts)) (hS : S.isRefined = false) :
    ∃ Ss, S = .tuple Ss ∧ Ss.length = Ts.length ∧
      ∀ (i : Nat) t0 t1, Ss[i]? = some t0 → Ts[i]? = some t1 →
        StructurallyBelow Th t0 t1 := by
  cases h with
  | tuple hlen helem => exact ⟨_, rfl, hlen, helem⟩
  | chain _ hb => simp [inIntChain] at hb
  | refinedL _ => simp [Ty.isRefined] at hS

/-- An unrefined type structurally below a variant type is a variant type, every tag it may
produce accepted (find-first) with its payload below the acceptor's, each a frame of its own. -/
theorem StructurallyBelow.variant_inv {S : Ty} {tagsW : List (FieldKey × Ty)}
    (h : StructurallyBelow Th S (.variant tagsW)) (hS : S.isRefined = false) :
    ∃ tagsS, S = .variant tagsS ∧
      ∀ tg t0, (tg, t0) ∈ tagsS →
        ∃ t1, lookupBy tagsW tg = some t1 ∧ Subtyping Th t0 t1 := by
  cases h with
  | variant hcov hpay hw =>
      refine ⟨_, rfl, fun tg t0 hmem => ?_⟩
      obtain ⟨t1, ht1⟩ := Option.isSome_iff_exists.mp (hcov tg t0 hmem)
      exact ⟨t1, ht1, hpay tg t0 t1 hmem ht1, hw tg t0 t1 hmem ht1⟩
  | chain _ hb => simp [inIntChain] at hb
  | refinedL _ => simp [Ty.isRefined] at hS

/-- An unrefined type structurally below a record type is a record type. -/
theorem StructurallyBelow.record_src {S : Ty} {fs : List (String × Ty)}
    (h : StructurallyBelow Th S (.record fs)) (hS : S.isRefined = false) :
    ∃ fs', S = .record fs' := by
  cases h with
  | record => exact ⟨_, rfl⟩
  | chain _ hb => simp [inIntChain] at hb
  | refinedL _ => simp [Ty.isRefined] at hS

/-- A structural edge into a type whose peel is `X` is one from the peeled source into `X`. -/
theorem StructurallyBelow.peel_to {S W X : Ty} (h : StructurallyBelow Th S W) (hW : W.peel.1 = X) :
    StructurallyBelow Th S.peel.1 X :=
  hW ▸ StructurallyBelow.peel_iff.mp h

/-- A type whose leaves the theory does not read and that carries no lifted refinement is above
every type: a function, a variant, a data source and `Txn` are. -/
theorem Theory.within_of_opaque {S W : Ty}
    (hp : ∀ p : Th.Point, ∀ e ∈ W.leaves [], Th.inLeaf p e.1 e.2)
    (hr : W.liftedRefinements [] = []) : Th.Within S W :=
  fun p _ _ => ⟨hp p, by rw [hr]; rfl⟩

/-- A one-leaf type the theory does not read: every point is in it. -/
theorem Theory.inLeaves_opaque {W : Ty} (hW : ∀ π, W.leaves π = [(π, W)])
    (hl : ∀ (p : Th.Point) π, Th.inLeaf p π W) (p : Th.Point) :
    ∀ e ∈ W.leaves [], Th.inLeaf p e.1 e.2 := by
  intro e he
  rw [hW, List.mem_singleton] at he
  subst he
  exact hl p []

/-! ## The fragment is a derivation invariant -/

/-- Under a fragment context, every derivable type is in the fragment: the
free-choice premises on `lam`/`variant`/`caseE`/`sub` are exactly what
closes the loop. -/
theorem hasTy_fragment {Γ : List Ty} {e : Term} {T : Ty} (h : HasTy Th Γ e T) :
    (∀ X ∈ Γ, X.TermFragment) → T.TermFragment := by
  induction h with
  | lit l => exact fun _ => by cases l <;> exact .base _
  | var hn => exact fun hΓ => hΓ _ (List.mem_of_getElem? hn)
  | lam hfrag _ ih =>
      intro hΓ
      refine .fn hfrag (ih fun X hX => ?_)
      rcases List.mem_cons.mp hX with rfl | hX
      · exact hfrag
      · exact hΓ _ hX
  | app _ _ ihf _ =>
      intro hΓ
      cases ihf hΓ with | fn _ hc => exact hc
  | letE _ _ ihb ihbody =>
      intro hΓ
      refine ihbody fun X hX => ?_
      rcases List.mem_cons.mp hX with rfl | hX
      · exact ihb hΓ
      · exact hΓ _ hX
  | @tuple Γ es Ts hlen _ ih =>
      intro hΓ
      refine .tuple fun t ht => ?_
      obtain ⟨i, hi⟩ := List.getElem?_of_mem ht
      have hilt : i < Ts.length := (List.getElem?_eq_some_iff.mp hi).1
      have hes : es[i]? = some es[i] :=
        List.getElem?_eq_getElem (by omega)
      exact ih i es[i] t hes hi hΓ
  | proj _ hi ih =>
      intro hΓ
      cases ih hΓ with | tuple ha => exact ha _ (List.mem_of_getElem? hi)
  | variant hfrag _ _ _ => exact fun _ => hfrag
  | caseE hU _ _ _ _ _ => exact fun _ => hU
  | cast _ hne hrefinements hb ih => exact fun hΓ => .refined hrefinements hne hb (ih hΓ)
  | refineV _ _ _ hne hrefinements hb ih =>
      exact fun hΓ => .refined hrefinements hne hb (ih hΓ)
  | sub _ _ hfrag _ => exact fun _ => hfrag

/-! ## Shift and substitution, constructor-wise

`shift`/`subst` recurse through lists via `attach` (their termination device); these unfoldings
restate them as plain `map`s so the typing
proofs never see a subtype. -/

namespace Term

@[simp] theorem shift_lit {c : Nat} {l : Lit} :
    (Term.lit l).shift c = .lit l := by simp [Term.shift]

@[simp] theorem shift_var {c n : Nat} :
    (Term.var n).shift c = if n < c then .var n else .var (n + 1) := by
  simp [Term.shift]

@[simp] theorem shift_lam {c : Nat} {dom : Ty} {body : Term} :
    (Term.lam dom body).shift c = .lam dom (body.shift (c + 1)) := by
  simp [Term.shift]

@[simp] theorem shift_app {c : Nat} {f a : Term} :
    (Term.app f a).shift c = .app (f.shift c) (a.shift c) := by
  simp [Term.shift]

@[simp] theorem shift_letE {c : Nat} {bound body : Term} :
    (Term.letE bound body).shift c = .letE (bound.shift c) (body.shift (c + 1)) := by
  simp [Term.shift]

@[simp] theorem shift_tuple {c : Nat} {es : List Term} :
    (Term.tuple es).shift c = .tuple (es.map (Term.shift c)) := by
  rw [Term.shift]
  congr 1
  exact List.attach_map_val

@[simp] theorem shift_proj {c : Nat} {e : Term} {i : Nat} :
    (Term.proj e i).shift c = .proj (e.shift c) i := by
  simp [Term.shift]

@[simp] theorem shift_variant {c : Nat} {tag : FieldKey} {e : Term} :
    (Term.variant tag e).shift c = .variant tag (e.shift c) := by
  simp [Term.shift]

@[simp] theorem shift_caseE {c : Nat} {scrut : Term} {arms : List (FieldKey × Term)} :
    (Term.caseE scrut arms).shift c =
      .caseE (scrut.shift c) (arms.map fun a => (a.1, a.2.shift (c + 1))) := by
  rw [Term.shift]
  congr 1
  show arms.attach.map (fun x => (x.1.1, Term.shift (c + 1) x.1.2)) = _
  rw [List.map_attach_eq_pmap]
  show arms.pmap (fun a _ => (a.1, Term.shift (c + 1) a.2)) _ = _
  exact List.pmap_eq_map _

@[simp] theorem shift_cast {c : Nat} {refinements : List Predicate} {e : Term} :
    (Term.cast refinements e).shift c = .cast refinements (e.shift c) := by
  simp [Term.shift]

@[simp] theorem subst_lit {k : Nat} {v : Term} {l : Lit} :
    Term.subst k v (.lit l) = .lit l := by rw [Term.subst.eq_def]

@[simp] theorem subst_var {k : Nat} {v : Term} {n : Nat} :
    Term.subst k v (.var n) =
      if n = k then v else if n < k then .var n else .var (n - 1) := by
  rw [Term.subst.eq_def]

@[simp] theorem subst_lam {k : Nat} {v : Term} {dom : Ty} {body : Term} :
    Term.subst k v (.lam dom body) =
      .lam dom (Term.subst (k + 1) (v.shift 0) body) := by
  rw [Term.subst.eq_def]

@[simp] theorem subst_app {k : Nat} {v f a : Term} :
    Term.subst k v (.app f a) = .app (Term.subst k v f) (Term.subst k v a) := by
  rw [Term.subst.eq_def]

@[simp] theorem subst_letE {k : Nat} {v bound body : Term} :
    Term.subst k v (.letE bound body) =
      .letE (Term.subst k v bound) (Term.subst (k + 1) (v.shift 0) body) := by
  rw [Term.subst.eq_def]

@[simp] theorem subst_tuple {k : Nat} {v : Term} {es : List Term} :
    Term.subst k v (.tuple es) = .tuple (es.map (Term.subst k v)) := by
  rw [Term.subst.eq_def]
  show Term.tuple (es.attach.map fun x => Term.subst k v x.1) = _
  congr 1
  exact List.attach_map_val

@[simp] theorem subst_proj {k : Nat} {v e : Term} {i : Nat} :
    Term.subst k v (.proj e i) = .proj (Term.subst k v e) i := by
  rw [Term.subst.eq_def]

@[simp] theorem subst_variant {k : Nat} {v : Term} {tag : FieldKey} {e : Term} :
    Term.subst k v (.variant tag e) = .variant tag (Term.subst k v e) := by
  rw [Term.subst.eq_def]

@[simp] theorem subst_caseE {k : Nat} {v scrut : Term}
    {arms : List (FieldKey × Term)} :
    Term.subst k v (.caseE scrut arms) =
      .caseE (Term.subst k v scrut)
        (arms.map fun a => (a.1, Term.subst (k + 1) (v.shift 0) a.2)) := by
  rw [Term.subst.eq_def]
  show Term.caseE (Term.subst k v scrut)
      (arms.attach.map fun x => (x.1.1, Term.subst (k + 1) (Term.shift 0 v) x.1.2)) = _
  congr 1
  rw [List.map_attach_eq_pmap]
  show arms.pmap (fun a _ => (a.1, Term.subst (k + 1) (Term.shift 0 v) a.2)) _ = _
  exact List.pmap_eq_map _

@[simp] theorem subst_cast {k : Nat} {v : Term} {refinements : List Predicate} {e : Term} :
    Term.subst k v (.cast refinements e) = .cast refinements (Term.subst k v e) := by
  rw [Term.subst.eq_def]

/-! ## Values, refinements, and the two term transports -/

theorem IsVal.shift {v : Term} (hv : v.IsVal) (c : Nat) : (v.shift c).IsVal := by
  induction hv generalizing c with
  | lit l => simpa using .lit l
  | lam dom body => simpa using .lam dom (body.shift (c + 1))
  | tuple _ ih =>
      rw [shift_tuple]
      refine .tuple fun e he => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact ih x hx c
  | variant tag hv ih =>
      rw [shift_variant]
      exact .variant tag (ih c)

theorem IsVal.subst {v : Term} (hv : v.IsVal) (k : Nat) (u : Term) :
    (Term.subst k u v).IsVal := by
  induction hv generalizing k u with
  | lit l => simpa using .lit l
  | lam dom body => simpa using .lam dom (Term.subst (k + 1) (u.shift 0) body)
  | tuple _ ih =>
      rw [subst_tuple]
      refine .tuple fun e he => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact ih x hx k u
  | variant tag hv ih =>
      rw [subst_variant]
      exact .variant tag (ih k u)

theorem valueAt_shift (c : Nat) : (π : Path) → (v : Term) →
    (v.shift c).valueAt π = (v.valueAt π).map (·.shift c)
  | [], _ => rfl
  | k :: π, v => by
      have hchild : (v.shift c).child k = (v.child k).map (·.shift c) := by
        cases v
        case var n => by_cases h : n < c <;> cases k <;> simp [h, Term.child]
        all_goals cases k <;> simp [Term.child]
      simp only [Term.valueAt, hchild]
      cases v.child k with
      | none => rfl
      | some w => exact valueAt_shift c π w

theorem litAt_shift (c : Nat) (π : Path) (v : Term) : (v.shift c).litAt π = v.litAt π := by
  unfold Term.litAt
  rw [valueAt_shift]
  cases v.valueAt π with
  | none => rfl
  | some w =>
      cases w
      case var n => by_cases h : n < c <;> simp [h]
      all_goals simp

theorem valueAt_subst (k : Nat) (u : Term) : (π : Path) → {v : Term} → v.IsVal →
    (Term.subst k u v).valueAt π = (v.valueAt π).map (Term.subst k u)
  | [], _, _ => rfl
  | j :: π, v, hv => by
      cases hv with
      | lit l => simp [Term.valueAt, Term.child]
      | lam dom body => simp [Term.valueAt, Term.child]
      | variant tag he => simp [Term.valueAt, Term.child]
      | @tuple es hall =>
          cases j with
          | name s => simp [Term.valueAt, Term.child]
          | idx i =>
              simp only [subst_tuple, Term.valueAt, Term.child, List.getElem?_map]
              cases hi : es[i]? with
              | none => rfl
              | some e => exact valueAt_subst k u π (hall e (List.mem_of_getElem? hi))

theorem litAt_subst {v : Term} (hv : v.IsVal) (k : Nat) (u : Term) (π : Path) :
    (Term.subst k u v).litAt π = v.litAt π := by
  unfold Term.litAt
  rw [valueAt_subst k u π hv]
  cases hw : v.valueAt π with
  | none => rfl
  | some w =>
      have hwv := Term.isVal_valueAt π hv hw
      cases hwv <;> simp

/-- Predicate evaluation reads a value only through its literal shape, and
shifting never changes that shape. -/
theorem eval_shift {v : Term} (c : Nat) : (p : Predicate) →
    Predicate.eval (v.shift c) p = Predicate.eval v p
  | .elem => by simp [Predicate.eval, litAt_shift]
  | .proj a k => by
      simp only [Predicate.eval]
      generalize (Predicate.proj a k).asPath = o
      cases o <;> simp [litAt_shift]
  | .unop _ a => by simp [Predicate.eval, eval_shift c a]
  | .binop _ a b => by simp [Predicate.eval, eval_shift c a, eval_shift c b]
  | .app _ _ | .var _ | .piBound _ | .litInt _ | .litBool _
  | .litStr _ | .litUnit | .lam _ | .boundVar _ | .cast _ _ => by simp [Predicate.eval]
termination_by p => sizeOf p
decreasing_by all_goals (simp_wf; omega)

/-- Same for substitution into a *value*: values have no free variables at
their literal-observable surface. -/
theorem eval_subst {v : Term} (hv : v.IsVal) (k : Nat) (u : Term) : (p : Predicate) →
    Predicate.eval (Term.subst k u v) p = Predicate.eval v p
  | .elem => by simp [Predicate.eval, litAt_subst hv]
  | .proj a k' => by
      simp only [Predicate.eval]
      generalize (Predicate.proj a k').asPath = o
      cases o <;> simp [litAt_subst hv]
  | .unop _ a => by simp [Predicate.eval, eval_subst hv k u a]
  | .binop _ a b => by simp [Predicate.eval, eval_subst hv k u a, eval_subst hv k u b]
  | .app _ _ | .var _ | .piBound _ | .litInt _ | .litBool _
  | .litStr _ | .litUnit | .lam _ | .boundVar _ | .cast _ _ => by simp [Predicate.eval]
termination_by p => sizeOf p
decreasing_by all_goals (simp_wf; omega)

theorem refinementsHold_shift {v : Term} {refinements : List Predicate} (c : Nat) :
    Term.refinementsHold refinements (v.shift c) = Term.refinementsHold refinements v := by
  unfold Term.refinementsHold
  congr 1
  funext p
  rw [eval_shift]

theorem refinementsHold_subst {v : Term} (hv : v.IsVal) {refinements : List Predicate}
    (k : Nat) (u : Term) :
    Term.refinementsHold refinements (Term.subst k u v) = Term.refinementsHold refinements v := by
  unfold Term.refinementsHold
  congr 1
  funext p
  rw [eval_subst hv]

end Term

/-- `List.lookup` through a second-component map. -/
theorem lookup_map_snd {α β γ : Type} [BEq α] {l : List (α × β)} {f : β → γ}
    {k : α} :
    (l.map fun a => (a.1, f a.2)).lookup k = (l.lookup k).map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      obtain ⟨x, y⟩ := a
      simp only [List.map_cons, List.lookup]
      split <;> simp [ih]

/-! ## Weakening -/

/-- Inserting `U` at cut `Γ₁.length` retypes the shifted term. -/
theorem HasTy.weaken {Γ : List Ty} {e : Term} {W : Ty} (h : HasTy Th Γ e W) :
    ∀ (Γ₁ Γ₂ : List Ty) (U : Ty), Γ = Γ₁ ++ Γ₂ →
      HasTy Th (Γ₁ ++ U :: Γ₂) (e.shift Γ₁.length) W := by
  induction h with
  | lit l =>
      intro Γ₁ Γ₂ U hΓ
      rw [Term.shift_lit]; exact .lit l
  | @var Γ n T hn =>
      intro Γ₁ Γ₂ U hΓ
      subst hΓ
      rw [Term.shift_var]
      by_cases hc : n < Γ₁.length
      · rw [if_pos hc]
        refine .var ?_
        rw [List.getElem?_append_left hc] at hn ⊢
        exact hn
      · rw [if_neg hc]
        replace hc := Nat.le_of_not_lt hc
        refine .var ?_
        rw [List.getElem?_append_right hc] at hn
        rw [List.getElem?_append_right (by omega : Γ₁.length ≤ n + 1)]
        have hidx : n + 1 - Γ₁.length = (n - Γ₁.length) + 1 := by omega
        rw [hidx, List.getElem?_cons_succ]
        exact hn
  | @lam Γ dom body cod hfrag _ ih =>
      intro Γ₁ Γ₂ U hΓ
      subst hΓ
      rw [Term.shift_lam]
      exact .lam hfrag (by simpa using ih (dom :: Γ₁) Γ₂ U rfl)
  | app _ _ ihf iha =>
      intro Γ₁ Γ₂ U hΓ
      rw [Term.shift_app]
      exact .app (ihf Γ₁ Γ₂ U hΓ) (iha Γ₁ Γ₂ U hΓ)
  | @letE Γ bound body T' U' _ _ ihb ihbody =>
      intro Γ₁ Γ₂ U hΓ
      subst hΓ
      rw [Term.shift_letE]
      exact .letE (ihb Γ₁ Γ₂ U rfl) (by simpa using ihbody (T' :: Γ₁) Γ₂ U rfl)
  | @tuple Γ es Ts hlen _ ih =>
      intro Γ₁ Γ₂ U hΓ
      rw [Term.shift_tuple]
      refine .tuple (by simpa using hlen) ?_
      intro i e T h1 h2
      rw [List.getElem?_map] at h1
      cases hes : es[i]? with
      | none => rw [hes] at h1; simp at h1
      | some e0 =>
          rw [hes] at h1
          simp at h1
          subst h1
          exact ih i e0 T hes h2 Γ₁ Γ₂ U hΓ
  | proj _ hi ih =>
      intro Γ₁ Γ₂ U hΓ
      rw [Term.shift_proj]
      exact .proj (ih Γ₁ Γ₂ U hΓ) hi
  | variant hfrag _ hlk ih =>
      intro Γ₁ Γ₂ U hΓ
      rw [Term.shift_variant]
      exact .variant hfrag (ih Γ₁ Γ₂ U hΓ) hlk
  | @caseE Γ scrut arms U' tags hU _ hcov _ ihscrut iharms =>
      intro Γ₁ Γ₂ U hΓ
      subst hΓ
      rw [Term.shift_caseE]
      refine .caseE hU (ihscrut Γ₁ Γ₂ U rfl) ?_ ?_
      · intro tag T hlk
        rw [lookup_map_snd]
        simpa using hcov tag T hlk
      · intro tag T body' hlk harm
        rw [lookup_map_snd] at harm
        cases harms0 : arms.lookup tag with
        | none => rw [harms0] at harm; simp at harm
        | some body0 =>
            rw [harms0] at harm
            simp at harm
            subst harm
            exact (by simpa using iharms tag T body0 hlk harms0 (T :: Γ₁) Γ₂ U rfl)
  | cast _ hne hcl hbase ih =>
      intro Γ₁ Γ₂ U hΓ
      rw [Term.shift_cast]
      exact .cast (ih Γ₁ Γ₂ U hΓ) hne hcl hbase
  | refineV _ hval hch hne hcl hbase ih =>
      intro Γ₁ Γ₂ U hΓ
      exact .refineV (ih Γ₁ Γ₂ U hΓ) (hval.shift _)
        (by rw [Term.refinementsHold_shift]; exact hch) hne hcl hbase
  | sub _ hsub hfrag ih =>
      intro Γ₁ Γ₂ U hΓ
      exact .sub (ih Γ₁ Γ₂ U hΓ) hsub hfrag

/-! ## The substitution lemma

No value restriction and no fragment hypothesis: the fragment premises ride the rules untouched
(types contain no terms in this fragment), and the
substituend only needs the type the cut assumed. -/

theorem HasTy.subst_preserves {Γ : List Ty} {e : Term} {W : Ty}
    (h : HasTy Th Γ e W) :
    ∀ (Γ₁ Γ₂ : List Ty) (T : Ty) (v : Term), Γ = Γ₁ ++ T :: Γ₂ →
      HasTy Th (Γ₁ ++ Γ₂) v T →
      HasTy Th (Γ₁ ++ Γ₂) (Term.subst Γ₁.length v e) W := by
  induction h with
  | lit l =>
      intro Γ₁ Γ₂ T v hΓ hv
      rw [Term.subst_lit]; exact .lit l
  | @var Γ n T' hn =>
      intro Γ₁ Γ₂ T v hΓ hv
      subst hΓ
      rw [Term.subst_var]
      by_cases he : n = Γ₁.length
      · subst he
        rw [if_pos rfl]
        rw [List.getElem?_append_right (Nat.le_refl _)] at hn
        simp at hn
        subst hn
        exact hv
      · rw [if_neg he]
        by_cases hlt : n < Γ₁.length
        · rw [if_pos hlt]
          refine .var ?_
          rw [List.getElem?_append_left hlt] at hn ⊢
          exact hn
        · rw [if_neg hlt]
          replace hlt := Nat.le_of_not_lt hlt
          refine .var ?_
          rw [List.getElem?_append_right hlt] at hn
          have h1 : n - Γ₁.length = (n - Γ₁.length - 1) + 1 := by omega
          rw [h1, List.getElem?_cons_succ] at hn
          rw [List.getElem?_append_right (by omega : Γ₁.length ≤ n - 1)]
          have h2 : n - 1 - Γ₁.length = n - Γ₁.length - 1 := by omega
          rw [h2]
          exact hn
  | @lam Γ dom body cod hfrag _ ih =>
      intro Γ₁ Γ₂ T v hΓ hv
      subst hΓ
      rw [Term.subst_lam]
      refine .lam hfrag ?_
      have hv' : HasTy Th (dom :: (Γ₁ ++ Γ₂)) (v.shift 0) T := by
        simpa using hv.weaken [] (Γ₁ ++ Γ₂) dom rfl
      exact (by simpa using ih (dom :: Γ₁) Γ₂ T (v.shift 0) rfl hv')
  | app _ _ ihf iha =>
      intro Γ₁ Γ₂ T v hΓ hv
      rw [Term.subst_app]
      exact .app (ihf Γ₁ Γ₂ T v hΓ hv) (iha Γ₁ Γ₂ T v hΓ hv)
  | @letE Γ bound body T' U' _ _ ihb ihbody =>
      intro Γ₁ Γ₂ T v hΓ hv
      subst hΓ
      rw [Term.subst_letE]
      refine .letE (ihb Γ₁ Γ₂ T v rfl hv) ?_
      have hv' : HasTy Th (T' :: (Γ₁ ++ Γ₂)) (v.shift 0) T := by
        simpa using hv.weaken [] (Γ₁ ++ Γ₂) T' rfl
      exact (by simpa using ihbody (T' :: Γ₁) Γ₂ T (v.shift 0) rfl hv')
  | @tuple Γ es Ts hlen _ ih =>
      intro Γ₁ Γ₂ T v hΓ hv
      rw [Term.subst_tuple]
      refine .tuple (by simpa using hlen) ?_
      intro i e T' h1 h2
      rw [List.getElem?_map] at h1
      cases hes : es[i]? with
      | none => rw [hes] at h1; simp at h1
      | some e0 =>
          rw [hes] at h1
          simp at h1
          subst h1
          exact ih i e0 T' hes h2 Γ₁ Γ₂ T v hΓ hv
  | proj _ hi ih =>
      intro Γ₁ Γ₂ T v hΓ hv
      rw [Term.subst_proj]
      exact .proj (ih Γ₁ Γ₂ T v hΓ hv) hi
  | variant hfrag _ hlk ih =>
      intro Γ₁ Γ₂ T v hΓ hv
      rw [Term.subst_variant]
      exact .variant hfrag (ih Γ₁ Γ₂ T v hΓ hv) hlk
  | @caseE Γ scrut arms U' tags hU _ hcov _ ihscrut iharms =>
      intro Γ₁ Γ₂ T v hΓ hv
      subst hΓ
      rw [Term.subst_caseE]
      refine .caseE hU (ihscrut Γ₁ Γ₂ T v rfl hv) ?_ ?_
      · intro tag T' hlk
        rw [lookup_map_snd]
        simpa using hcov tag T' hlk
      · intro tag T' body' hlk harm
        rw [lookup_map_snd] at harm
        cases harms0 : arms.lookup tag with
        | none => rw [harms0] at harm; simp at harm
        | some body0 =>
            rw [harms0] at harm
            simp at harm
            subst harm
            have hv' : HasTy Th (T' :: (Γ₁ ++ Γ₂)) (v.shift 0) T := by
              simpa using hv.weaken [] (Γ₁ ++ Γ₂) T' rfl
            have harm' := iharms tag T' body0 hlk harms0 (T' :: Γ₁) Γ₂ T
              (v.shift 0) rfl hv'
            simpa using harm'
  | cast _ hne hcl hbase ih =>
      intro Γ₁ Γ₂ T v hΓ hv
      rw [Term.subst_cast]
      exact .cast (ih Γ₁ Γ₂ T v hΓ hv) hne hcl hbase
  | refineV _ hval hch hne hcl hbase ih =>
      intro Γ₁ Γ₂ T v hΓ hv
      exact .refineV (ih Γ₁ Γ₂ T v hΓ hv) (hval.subst _ _)
        (by rw [Term.refinementsHold_subst hval]; exact hch) hne hcl hbase
  | sub _ hsub hfrag ih =>
      intro Γ₁ Γ₂ T v hΓ hv
      exact .sub (ih Γ₁ Γ₂ T v hΓ hv) hsub hfrag

/-- The working corollary: substituting a term of the binder's type under
one binder. -/
theorem HasTy.subst_one {Γ : List Ty} {body v : Term} {T U : Ty}
    (hbody : HasTy Th (T :: Γ) body U) (hv : HasTy Th Γ v T) :
    HasTy Th Γ (Term.subst 0 v body) U := by
  simpa using hbody.subst_preserves [] Γ T v rfl (by simpa using hv)

/-! ## Canonical forms (modulo refinement peeling)

Each is an induction over the typing derivation: the head rule supplies the shape, `refineV` peels a
layer, and `sub` crosses one relation link via `StructurallyBelow.peel_to` plus the head
inversion. `IsVal` dismisses every non-value rule. -/

theorem HasTy.canonical_fn {Γ : List Ty} {v : Term} {W : Ty}
    (h : HasTy Th Γ v W) :
    v.IsVal → ∀ n k d c, W.peel.1 = .fn n k d c →
      ∃ dom body, v = .lam dom body := by
  induction h with
  | lit l =>
      intro _ n k d c hW
      cases l <;> simp [Lit.ty, Ty.peel] at hW
  | lam _ _ _ => exact fun _ n k d c _ => ⟨_, _, rfl⟩
  | var _ => intro hv; cases hv
  | app _ _ _ _ => intro hv; cases hv
  | letE _ _ _ _ => intro hv; cases hv
  | tuple _ _ _ =>
      intro _ n k d c hW
      simp [Ty.peel] at hW
  | proj _ _ _ => intro hv; cases hv
  | variant _ _ _ _ =>
      intro _ n k d c hW
      simp [Ty.peel] at hW
  | caseE _ _ _ _ _ _ => intro hv; cases hv
  | cast _ _ _ _ _ => intro hv; cases hv
  | refineV _ _ _ _ _ _ ih =>
      intro hv n k d c hW
      simp only [Ty.peel] at hW
      exact ih hv n k d c hW
  | @sub Γ' e S W' _ hsub hfrag ih =>
      intro hv n k d c hW
      obtain ⟨n', k', d', c', hS⟩ :=
        (hsub.1.peel_to hW).fn_src (Ty.peel_fst_not_refined _)
      exact ih hv n' k' d' c' hS

theorem HasTy.canonical_tuple {Γ : List Ty} {v : Term} {W : Ty}
    (h : HasTy Th Γ v W) :
    v.IsVal → ∀ Ts, W.peel.1 = .tuple Ts →
      ∃ es, v = .tuple es ∧ es.length = Ts.length ∧
        (∀ (i : Nat) e T, es[i]? = some e → Ts[i]? = some T →
          ∃ U, HasTy Th Γ e U ∧ (U = T ∨ StructurallyBelow Th U T)) := by
  induction h with
  | lit l =>
      intro _ Ts hW
      cases l <;> simp [Lit.ty, Ty.peel] at hW
  | lam _ _ _ =>
      intro _ Ts hW
      simp [Ty.peel] at hW
  | var _ => intro hv; cases hv
  | app _ _ _ _ => intro hv; cases hv
  | letE _ _ _ _ => intro hv; cases hv
  | @tuple Γ' es Ts' hlen helem _ =>
      intro _ Ts hW
      rw [Ty.peel_of_not_refined (by simp [Ty.isRefined])] at hW
      injection hW with hTs
      subst hTs
      exact ⟨es, rfl, hlen, fun i e T h1 h2 => ⟨T, helem i e T h1 h2, .inl rfl⟩⟩
  | proj _ _ _ => intro hv; cases hv
  | variant _ _ _ _ =>
      intro _ Ts hW
      simp [Ty.peel] at hW
  | caseE _ _ _ _ _ _ => intro hv; cases hv
  | cast _ _ _ _ _ => intro hv; cases hv
  | refineV _ _ _ _ _ _ ih =>
      intro hv Ts hW
      simp only [Ty.peel] at hW
      exact ih hv Ts hW
  | @sub Γ' e S W' _ hsub _ ih =>
      intro hv Ts hW
      obtain ⟨Ss, hS, hwidth, hsubel⟩ :=
        (hsub.1.peel_to hW).tuple_inv (Ty.peel_fst_not_refined _)
      obtain ⟨es, hes, hlen', hty⟩ := ih hv Ss hS
      refine ⟨es, hes, hlen'.trans hwidth, ?_⟩
      intro i e T h1 h2
      have hiS : i < Ss.length := by
        have := (List.getElem?_eq_some_iff.mp h2).1
        omega
      have hSs : Ss[i]? = some Ss[i] := List.getElem?_eq_getElem hiS
      obtain ⟨U, hU, hUS⟩ := hty i e Ss[i] h1 hSs
      refine ⟨U, hU, .inr ?_⟩
      rcases hUS with rfl | hUS
      · exact hsubel i _ T hSs h2
      · exact hUS.trans (hsubel i Ss[i] T hSs h2)

/-- No value is typed at a record type: no rule types one, and a structural edge into a record
starts at a record. -/
theorem HasTy.not_record {Γ : List Ty} {v : Term} {W : Ty} (h : HasTy Th Γ v W) :
    v.IsVal → ∀ fs, W.peel.1 ≠ .record fs := by
  induction h with
  | lit l => intro _ fs hW; cases l <;> simp [Lit.ty, Ty.peel] at hW
  | lam _ _ _ => intro _ fs hW; simp [Ty.peel] at hW
  | var _ => intro hv; cases hv
  | app _ _ _ _ => intro hv; cases hv
  | letE _ _ _ _ => intro hv; cases hv
  | tuple _ _ _ => intro _ fs hW; simp [Ty.peel] at hW
  | proj _ _ _ => intro hv; cases hv
  | variant _ _ _ _ => intro _ fs hW; simp [Ty.peel] at hW
  | caseE _ _ _ _ _ _ => intro hv; cases hv
  | cast _ _ _ _ _ => intro hv; cases hv
  | refineV _ _ _ _ _ _ ih =>
      intro hv fs hW
      simp only [Ty.peel] at hW
      exact ih hv fs hW
  | sub _ hsub _ ih =>
      intro hv fs hW
      obtain ⟨fs', hS⟩ := (hsub.1.peel_to hW).record_src (Ty.peel_fst_not_refined _)
      exact ih hv fs' hS

theorem HasTy.canonical_variant {Γ : List Ty} {v : Term} {W : Ty}
    (h : HasTy Th Γ v W) :
    v.IsVal → ∀ tags, W.peel.1 = .variant tags →
      ∃ tag w T, v = .variant tag w ∧ lookupBy tags tag = some T ∧
        HasTy Th Γ w T := by
  induction h with
  | lit l =>
      intro _ tags hW
      cases l <;> simp [Lit.ty, Ty.peel] at hW
  | lam _ _ _ =>
      intro _ tags hW
      simp [Ty.peel] at hW
  | var _ => intro hv; cases hv
  | app _ _ _ _ => intro hv; cases hv
  | letE _ _ _ _ => intro hv; cases hv
  | tuple _ _ _ =>
      intro _ tags hW
      simp [Ty.peel] at hW
  | proj _ _ _ => intro hv; cases hv
  | @variant Γ' e tag T tags' hfrag hty hlk =>
      intro _ tags hW
      rw [Ty.peel_of_not_refined (by simp [Ty.isRefined])] at hW
      injection hW with htags
      subst htags
      exact ⟨tag, e, T, rfl, by rw [lookupBy_eq_lookup]; exact hlk, hty⟩
  | caseE _ _ _ _ _ _ => intro hv; cases hv
  | cast _ _ _ _ _ => intro hv; cases hv
  | refineV _ _ _ _ _ _ ih =>
      intro hv tags hW
      simp only [Ty.peel] at hW
      exact ih hv tags hW
  | @sub Γ' e S W' _ hsub hfrag ih =>
      intro hv tags hW
      obtain ⟨tagsS, hS, hpay⟩ :=
        (hsub.1.peel_to hW).variant_inv (Ty.peel_fst_not_refined _)
      obtain ⟨tag, w, T', hw, hlkS, hty⟩ := ih hv tagsS hS
      obtain ⟨T, hlkW, hsubT⟩ := hpay tag T' (lookupBy_mem hlkS)
      have hWp : (Ty.variant tags).TermFragment := hW ▸ hfrag.peel_fst
      have hTfrag : T.TermFragment := by
        cases hWp with | variant ha => exact ha _ (lookupBy_mem hlkW)
      exact ⟨tag, w, T, hw, hlkW, hty.sub hsubT hTfrag⟩

/-! ## Lambda inversion by typing transport -/

/-- Typing transport: whatever is typed at `X` (in any context) is typed at
`Y`. The inversion's slack — reflexive without `Subtyping.refl`'s `WellFormed` side condition, and
composable across a subsumption chain without transitivity
of `Subtyping`. -/
def TyImplication (Th : Theory) (X Y : Ty) : Prop := ∀ (Δ : List Ty) (a : Term), HasTy Th Δ a X → HasTy Th Δ a Y

theorem HasTy.lam_inv {Γ : List Ty} {L : Term} {W : Ty} (h : HasTy Th Γ L W) :
    ∀ {d body}, L = .lam d body → (∀ X ∈ Γ, X.TermFragment) →
      ∀ n k dom cod, W.peel.1 = .fn n k dom cod →
        ∃ c₀, HasTy Th (d :: Γ) body c₀ ∧ TyImplication Th dom d ∧ TyImplication Th c₀ cod := by
  induction h with
  | lit l => intro d body hL; simp at hL
  | var _ => intro d body hL; simp at hL
  | @lam Γ' dom' body' cod' hfrag hbody =>
      intro d body hL hΓ n k dom cod hW
      injection hL with h1 h2
      subst h1; subst h2
      rw [Ty.peel_of_not_refined (by simp [Ty.isRefined])] at hW
      injection hW with hn hk hdom hcod
      subst hdom; subst hcod
      exact ⟨_, hbody, fun Δ a ha => ha, fun Δ a ha => ha⟩
  | app _ _ _ _ => intro d body hL; simp at hL
  | letE _ _ _ _ => intro d body hL; simp at hL
  | tuple _ _ _ => intro d body hL; simp at hL
  | proj _ _ _ => intro d body hL; simp at hL
  | variant _ _ _ _ => intro d body hL; simp at hL
  | caseE _ _ _ _ _ _ => intro d body hL; simp at hL
  | cast _ _ _ _ _ => intro d body hL; simp at hL
  | refineV _ _ _ _ _ _ ih =>
      intro d body hL hΓ n k dom cod hW
      simp only [Ty.peel] at hW
      exact ih hL hΓ n k dom cod hW
  | @sub Γ' e S W' hty hsub hfrag ih =>
      intro d body hL hΓ n k dom cod hW
      subst hL
      have hpeel := hsub.1.peel_to hW
      obtain ⟨n', k', d', c', hS⟩ := hpeel.fn_src (Ty.peel_fst_not_refined _)
      rw [hS] at hpeel
      have hSfrag : S.TermFragment := hasTy_fragment hty hΓ
      have hSp : (Ty.fn n' k' d' c').TermFragment := hS ▸ hSfrag.peel_fst
      have hWp : (Ty.fn n k dom cod).TermFragment := hW ▸ hfrag.peel_fst
      cases hSp with | fn hd' hc' =>
      cases hWp with | fn hdW hcW =>
      obtain ⟨hdom_sub, hcod_sub⟩ := hpeel.fn_inv
      have hcod_id : Subtyping Th c' cod := hcod_sub
      obtain ⟨c₀, hbody, himp_dom, himp_cod⟩ := ih rfl hΓ n' k' d' c' hS
      refine ⟨c₀, hbody, ?_, ?_⟩
      · exact fun Δ a ha => himp_dom Δ a (ha.sub hdom_sub hd')
      · exact fun Δ a ha => (himp_cod Δ a ha).sub hcod_id hcW

/-! ## Progress -/

/-- Per-element progress split: a list of progressing terms is all values,
or has a first non-value element that steps or blocks. -/
theorem progress_split {es : List Term}
    (h : ∀ e ∈ es, e.IsVal ∨ (∃ e', Term.Step e e') ∨ Term.Blocked e) :
    (∀ e ∈ es, e.IsVal) ∨
      ∃ pre e post, es = pre ++ e :: post ∧ (∀ x ∈ pre, x.IsVal) ∧
        ((∃ e', Term.Step e e') ∨ Term.Blocked e) := by
  induction es with
  | nil => exact .inl (by simp)
  | cons a t ih =>
      rcases h a (by simp) with hva | hst
      · rcases ih (fun e he => h e (by simp [he])) with hall | hsplit
        · refine .inl fun e he => ?_
          rcases List.mem_cons.mp he with rfl | he
          · exact hva
          · exact hall e he
        · obtain ⟨pre, e0, post, heq, hpre, hact⟩ := hsplit
          refine .inr ⟨a :: pre, e0, post, by rw [heq]; rfl, ?_, hact⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hva
          · exact hpre x hx
      · exact .inr ⟨[], a, t, rfl, by simp, hst⟩

theorem progress_aux {Γ : List Ty} {e : Term} {T : Ty} (h : HasTy Th Γ e T) :
    Γ = [] → e.IsVal ∨ (∃ e', Term.Step e e') ∨ Term.Blocked e := by
  induction h with
  | lit l => exact fun _ => .inl (.lit l)
  | var hn => intro hΓ; subst hΓ; simp at hn
  | lam _ _ _ => exact fun _ => .inl (.lam _ _)
  | @app Γ' f a n k dom cod hf ha ihf iha =>
      intro hΓ; subst hΓ
      rcases ihf rfl with hvf | hstf
      · rcases iha rfl with hva | hsta
        · obtain ⟨domL, body, rfl⟩ :=
            hf.canonical_fn hvf n k dom cod (by simp [Ty.peel])
          exact .inr (.inl ⟨_, .beta hva⟩)
        · rcases hsta with ⟨a', hsa⟩ | hba
          · exact .inr (.inl ⟨_, .appR hvf hsa⟩)
          · exact .inr (.inr (.appR hvf hba))
      · rcases hstf with ⟨f', hsf⟩ | hbf
        · exact .inr (.inl ⟨_, .appL hsf⟩)
        · exact .inr (.inr (.appL hbf))
  | letE _ _ ihb _ =>
      intro hΓ; subst hΓ
      rcases ihb rfl with hvb | hstb
      · exact .inr (.inl ⟨_, .letV hvb⟩)
      · rcases hstb with ⟨b', hsb⟩ | hbb
        · exact .inr (.inl ⟨_, .letL hsb⟩)
        · exact .inr (.inr (.letL hbb))
  | @tuple Γ' es Ts hlen _ ih =>
      intro hΓ; subst hΓ
      have hprog : ∀ e ∈ es, e.IsVal ∨ (∃ e', Term.Step e e') ∨ Term.Blocked e := by
        intro e he
        obtain ⟨i, hi⟩ := List.getElem?_of_mem he
        have hilt : i < es.length := (List.getElem?_eq_some_iff.mp hi).1
        have hTs : Ts[i]? = some Ts[i] := List.getElem?_eq_getElem (by omega)
        exact ih i e Ts[i] hi hTs rfl
      rcases progress_split hprog with hall | hsplit
      · exact .inl (.tuple hall)
      · obtain ⟨pre, e0, post, rfl, hpre, hact⟩ := hsplit
        rcases hact with ⟨e', hs⟩ | hb
        · exact .inr (.inl ⟨_, .tupleAt hpre hs⟩)
        · exact .inr (.inr (.tupleAt hpre hb))
  | @proj Γ' e0 i Ts T he hi ih =>
      intro hΓ; subst hΓ
      rcases ih rfl with hve | hste
      · obtain ⟨es, rfl, hwidth, _⟩ :=
          he.canonical_tuple hve Ts (by simp [Ty.peel])
        have hilt : i < es.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1
          omega
        have hes : es[i]? = some es[i] := List.getElem?_eq_getElem hilt
        cases hve with
        | tuple hall => exact .inr (.inl ⟨_, .projV hall hes⟩)
      · rcases hste with ⟨e', hs⟩ | hb
        · exact .inr (.inl ⟨_, .projE hs⟩)
        · exact .inr (.inr (.projE hb))
  | variant _ _ _ ih =>
      intro hΓ; subst hΓ
      rcases ih rfl with hve | hste
      · exact .inl (.variant _ hve)
      · rcases hste with ⟨e', hs⟩ | hb
        · exact .inr (.inl ⟨_, .variantE hs⟩)
        · exact .inr (.inr (.variantE hb))
  | @caseE Γ' scrut arms U tags hU hscrut hcov _ ihscrut _ =>
      intro hΓ; subst hΓ
      rcases ihscrut rfl with hvs | hsts
      · obtain ⟨tag, w, T', rfl, hlk, _⟩ :=
          hscrut.canonical_variant hvs tags (by simp [Ty.peel])
        rw [lookupBy_eq_lookup] at hlk
        obtain ⟨body, hbody⟩ := Option.isSome_iff_exists.mp (hcov tag T' hlk)
        have hw : w.IsVal := by cases hvs with | variant _ hw => exact hw
        exact .inr (.inl ⟨_, .caseV hw hbody⟩)
      · rcases hsts with ⟨s', hs⟩ | hb
        · exact .inr (.inl ⟨_, .caseS hs⟩)
        · exact .inr (.inr (.caseS hb))
  | @cast Γ' e0 T0 refinements _ _ _ _ ih =>
      intro hΓ; subst hΓ
      rcases ih rfl with hve | hste
      · cases hch : Term.refinementsHold refinements e0 with
        | true => exact .inr (.inl ⟨_, .castV hve hch⟩)
        | false => exact .inr (.inr (.castV hve hch))
      · rcases hste with ⟨e', hs⟩ | hb
        · exact .inr (.inl ⟨_, .castE hs⟩)
        · exact .inr (.inr (.castE hb))
  | refineV _ hval _ _ _ _ _ => exact fun _ => .inl hval
  | sub _ _ _ ih => exact ih

/-- **Progress**, modulo filtering: a well-typed closed term is a value,
steps, or is filter-blocked at a cast (the scalar face of a `Restrict`
dropping the element). -/
theorem progress {e : Term} {T : Ty} (h : HasTy Th [] e T) :
    e.IsVal ∨ (∃ e', Term.Step e e') ∨ Term.Blocked e :=
  progress_aux h rfl

/-! ## Reading values at paths

A reading's point for a value reads each component at the component's path as the component's own
point reads it at its root. So a value satisfies its type's whole lifted description at its point
(`HasTy.value_refinements`), and a component of a value is typed at any type whose description its
point satisfies and whose shape is above the component's (`HasTy.of_reading`). -/

namespace Theory.ValueReading

variable (R : Th.ValueReading) {v w : Term} (hv : v.IsVal) {π : Path} (hw : v.valueAt π = some w)
include hv hw

theorem atom_lift (q : Predicate) : Th.atom (R.pt v) (q.lift π) = Th.atom (R.pt w) q := by
  rw [R.atom_eval v hv, R.atom_eval w (Term.isVal_valueAt π hv hw), Predicate.eval_lift hw]

theorem allHold_map_lift (qs : List Predicate) :
    Predicate.allHold (Th.atom (R.pt v)) (qs.map (·.lift π)) =
      Predicate.allHold (Th.atom (R.pt w)) qs := by
  rw [Predicate.allHold_lift]
  congr 1
  funext q
  exact R.atom_lift hv hw q

theorem prim_append (σ : Path) (b : BaseTy) :
    Th.prim (R.pt v) (π ++ σ) b ↔ Th.prim (R.pt w) σ b := by
  rw [R.prim_lit v hv, R.prim_lit w (Term.isVal_valueAt π hv hw), Term.litAt_append hw]

theorem inLeaf_append (σ : Path) (l : Ty) :
    Th.inLeaf (R.pt v) (π ++ σ) l ↔ Th.inLeaf (R.pt w) σ l := by
  cases l with
  | base b => exact R.prim_append hv hw σ b
  | uintRange n =>
      have hlift : ((rangeBound n).map (·.lift (π ++ σ))) =
          ((rangeBound n).map (·.lift σ)).map (·.lift π) := by
        rw [List.map_map]
        exact List.map_congr_left fun q _ => (Predicate.lift_lift π σ q).symm
      simp only [Theory.inLeaf]
      constructor
      · intro h
        have hp := Th.below_int h
        have hp' := (R.prim_append hv hw σ .int).mp hp
        refine (Th.allHold_rangeBound_iff _ hp' n).mp ?_
        have := (Th.allHold_rangeBound_iff _ hp n).mpr h
        rwa [hlift, R.allHold_map_lift hv hw] at this
      · intro h
        have hp' := Th.below_int h
        have hp := (R.prim_append hv hw σ .int).mpr hp'
        refine (Th.allHold_rangeBound_iff _ hp n).mp ?_
        rw [hlift, R.allHold_map_lift hv hw]
        exact (Th.allHold_rangeBound_iff _ hp' n).mpr h
  | refined _ _ | dataSource _ | txn | fn _ _ _ _ | tuple _ | openTuple _ | record _
  | variant _ => exact Iff.rfl

/-- A value's point is in a type's leaves at `π` exactly where its component's point is in the
type. -/
theorem inLeaves_iff (t : Ty) :
    (∀ e ∈ t.leaves π, Th.inLeaf (R.pt v) e.1 e.2) ↔ Th.inBase (R.pt w) t := by
  have h := Ty.leaves_append π [] t
  simp only [List.append_nil] at h
  rw [h]
  unfold Theory.inBase
  constructor
  · intro H e he
    exact (R.inLeaf_append hv hw e.1 e.2).mp (H (π ++ e.1, e.2) (List.mem_map.mpr ⟨e, he, rfl⟩))
  · intro H e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact (R.inLeaf_append hv hw e'.1 e'.2).mpr (H e' he')

/-- A value's point satisfies a type's lifted refinements at `π` exactly where its component's
point satisfies them at the root. -/
theorem allHold_lifted (t : Ty) :
    Predicate.allHold (Th.atom (R.pt v)) (t.liftedRefinements π) =
      Predicate.allHold (Th.atom (R.pt w)) (t.liftedRefinements []) := by
  have h := Ty.liftedRefinements_append π [] t
  simp only [List.append_nil] at h
  rw [h, R.allHold_map_lift hv hw]

end Theory.ValueReading

/-- A tuple value's component `j` sits at the path `[.idx j]`. -/
theorem Term.valueAt_tuple_idx {es : List Term} {j : Nat} {e : Term} (h : es[j]? = some e) :
    (Term.tuple es).valueAt [.idx j] = some e := by
  simp [Term.valueAt, Term.child, h]

/-- A tuple value's point satisfies the description of a tuple type exactly where each component's
point satisfies its position's. -/
theorem Theory.ValueReading.tuple_iff (R : Th.ValueReading) {es : List Term} {Ts : List Ty}
    (hv : (Term.tuple es).IsVal) (hlen : es.length = Ts.length) :
    (Th.inBase (R.pt (.tuple es)) (.tuple Ts) ∧
      Predicate.allHold (Th.atom (R.pt (.tuple es))) ((Ty.tuple Ts).liftedRefinements []) = true) ↔
    ∀ (j : Nat) e T, es[j]? = some e → Ts[j]? = some T →
      Th.inBase (R.pt e) T ∧
        Predicate.allHold (Th.atom (R.pt e)) (T.liftedRefinements []) = true := by
  have hat : ∀ j e, es[j]? = some e → (Term.tuple es).valueAt [.idx j] = some e :=
    fun _ _ h => Term.valueAt_tuple_idx h
  have hes : ∀ (j : Nat) (T : Ty), Ts[j]? = some T → ∃ e, es[j]? = some e := by
    intro j T hT
    have hj : j < Ts.length := (List.getElem?_eq_some_iff.mp hT).1
    exact ⟨es[j], List.getElem?_eq_getElem (by omega)⟩
  unfold Theory.inBase
  simp only [Ty.leaves, Ty.liftedRefinements, Predicate.allHold_iff]
  constructor
  · rintro ⟨hb, hr⟩ j e T h1 h2
    constructor
    · refine (R.inLeaves_iff hv (hat j e h1) T).mp fun x hx => hb x ?_
      exact Ty.mem_leavesSeq.mpr ⟨j, T, h2, by simpa using hx⟩
    · rw [← Predicate.allHold_iff, ← R.allHold_lifted hv (hat j e h1) T, Predicate.allHold_iff]
      intro q hq
      exact hr q (Ty.mem_liftedRefinementsSeq.mpr ⟨j, T, h2, by simpa using hq⟩)
  · intro H
    constructor
    · intro x hx
      obtain ⟨j, T, hT, hxT⟩ := Ty.mem_leavesSeq.mp hx
      obtain ⟨e, he⟩ := hes j T hT
      exact (R.inLeaves_iff hv (hat j e he) T).mpr (H j e T he hT).1 x (by simpa using hxT)
    · intro q hq
      obtain ⟨j, T, hT, hqT⟩ := Ty.mem_liftedRefinementsSeq.mp hq
      obtain ⟨e, he⟩ := hes j T hT
      have := (Predicate.allHold_iff _ _).mpr (H j e T he hT).2
      rw [← R.allHold_lifted hv (hat j e he) T, Predicate.allHold_iff] at this
      exact this q (by simpa using hqT)

/-- A value is in the type it is typed at, at its point in a reading, and satisfies the type's whole
lifted description there: `lit` and `refineV` by evaluation, `tuple` position by position, and `sub`
by the relation's semantic part. -/
theorem HasTy.value_refinements (R : Th.ValueReading) {Γ : List Ty} {v : Term} {W : Ty}
    (h : HasTy Th Γ v W) :
    v.IsVal → Th.inBase (R.pt v) W ∧
      Predicate.allHold (Th.atom (R.pt v)) (W.liftedRefinements []) = true := by
  induction h with
  | lit l =>
      intro hv
      rw [Lit.ty_eq]
      refine ⟨fun e he => ?_, rfl⟩
      simp only [Ty.leaves, List.mem_singleton] at he
      subst he
      exact (R.prim_lit _ hv [] l.base).mpr ⟨l, rfl, rfl⟩
  | lam _ _ _ =>
      intro _
      refine ⟨fun e he => ?_, rfl⟩
      simp only [Ty.leaves, List.mem_singleton] at he
      subst he
      trivial
  | var _ => intro hv; cases hv
  | app _ _ _ _ => intro hv; cases hv
  | letE _ _ _ _ => intro hv; cases hv
  | @tuple Γ' es Ts hlen helem ih =>
      intro hv
      have hall : ∀ e ∈ es, e.IsVal := by cases hv with | tuple h => exact h
      exact (R.tuple_iff hv hlen).mpr fun j e T h1 h2 =>
        ih j e T h1 h2 (hall e (List.mem_of_getElem? h1))
  | proj _ _ _ => intro hv; cases hv
  | variant _ _ _ _ =>
      intro _
      refine ⟨fun e he => ?_, rfl⟩
      simp only [Ty.leaves, List.mem_singleton] at he
      subst he
      trivial
  | caseE _ _ _ _ _ _ => intro hv; cases hv
  | cast _ _ _ _ _ => intro hv; cases hv
  | @refineV Γ' v' T ps _ _ hch _ _ _ ih =>
      intro hv
      obtain ⟨hbase, hrest⟩ := ih hv
      refine ⟨by simpa [Theory.inBase, Ty.leaves] using hbase, ?_⟩
      rw [Ty.liftedRefinements_refined_nil, Predicate.allHold_append, hrest, R.allHold_eq hv, hch]
      rfl
  | sub _ hsub _ ih =>
      intro hv
      obtain ⟨hbase, hrest⟩ := ih hv
      exact hsub.2 _ hbase hrest

/-- **A value is typed at every type its point satisfies**, given its shape: a value typed at `U`,
with `U` structurally below a fragment type `T` or equal to it, is typed at `T` wherever its point
is in `T` and satisfies `T`'s lifted refinements. A leaf is a literal of its base, a range a literal
whose range bound holds (`refineV`, then `sub`), a tuple each component at its position's type, a
refinement layer its base by `refineV`, and every other head is opaque to the theory, so `sub`
takes it. -/
theorem HasTy.of_reading (R : Th.ValueReading) {T : Ty} (hT : T.TermFragment) :
    ∀ {Γ : List Ty} {v : Term} {U : Ty}, HasTy Th Γ v U → v.IsVal →
      (U = T ∨ StructurallyBelow Th U T) →
      Th.inBase (R.pt v) T →
      Predicate.allHold (Th.atom (R.pt v)) (T.liftedRefinements []) = true →
      HasTy Th Γ v T := by
  induction hT with
  | base b =>
      intro Γ v U _ hv _ hb _
      have hp := hb ([], .base b) (by simp [Ty.leaves])
      obtain ⟨l, hl, hlb⟩ := (R.prim_lit v hv [] b).mp hp
      rw [Term.eq_lit_of_litAt_nil hl, ← hlb, ← Lit.ty_eq]
      exact .lit _
  | uintRange n =>
      intro Γ v U _ hv _ hb _
      have hbelow : Th.below (R.pt v) [] n := hb ([], .uintRange n) (by simp [Ty.leaves])
      obtain ⟨l, hl, hlb⟩ := (R.prim_lit v hv [] .int).mp (Th.below_int hbelow)
      have hvl := Term.eq_lit_of_litAt_nil hl
      subst hvl
      obtain ⟨k, rfl⟩ : ∃ k, l = .int k := by cases l <;> simp_all [Lit.base]
      have hrb := (Th.allHold_rangeBound_iff _ (Th.below_int hbelow) n).mpr hbelow
      simp only [Predicate.lift_nil, List.map_id'] at hrb
      have hch : Term.refinementsHold (rangeBound n) (.lit (.int k)) = true := by
        rw [← R.allHold_eq hv]
        simpa [List.map_id'', Predicate.lift_nil] using hrb
      have hty : HasTy Th Γ (.lit (.int k)) (.refined (.base .int) (rangeBound n)) :=
        .refineV (.lit (.int k)) hv hch (by simp [rangeBound]) (by
          intro p hp
          simp only [rangeBound, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> rfl) rfl
      refine hty.sub ⟨.refinedL (.chain rfl rfl), fun p hp hH => ⟨?_, rfl⟩⟩ (.uintRange n)
      intro e he
      simp only [Ty.leaves, List.mem_singleton] at he
      subst he
      have hpi : Th.prim p [] .int := hp ([], .base .int) (by simp [Ty.leaves])
      rw [Ty.liftedRefinements_refined_nil] at hH
      simp only [Ty.liftedRefinements, List.append_nil] at hH
      refine (Th.allHold_rangeBound_iff p hpi n).mp ?_
      simpa [Predicate.lift_nil] using hH
  | dataSource s =>
      intro Γ v U hty _ hUT _ _
      rcases hUT with rfl | hUT
      · exact hty
      · exact hty.sub ⟨hUT, Th.within_of_opaque (fun _ e he => by
          simp only [Ty.leaves, List.mem_singleton] at he; subst he; trivial) rfl⟩ (.dataSource s)
  | txn =>
      intro Γ v U hty _ hUT _ _
      rcases hUT with rfl | hUT
      · exact hty
      · exact hty.sub ⟨hUT, Th.within_of_opaque (fun _ e he => by
          simp only [Ty.leaves, List.mem_singleton] at he; subst he; trivial) rfl⟩ .txn
  | fn hd hc =>
      intro Γ v U hty _ hUT _ _
      rcases hUT with rfl | hUT
      · exact hty
      · exact hty.sub ⟨hUT, Th.within_of_opaque (fun _ e he => by
          simp only [Ty.leaves, List.mem_singleton] at he; subst he; trivial) rfl⟩ (.fn hd hc)
  | variant htags =>
      intro Γ v U hty _ hUT _ _
      rcases hUT with rfl | hUT
      · exact hty
      · exact hty.sub ⟨hUT, Th.within_of_opaque (fun _ e he => by
          simp only [Ty.leaves, List.mem_singleton] at he; subst he; trivial) rfl⟩ (.variant htags)
  | @record fs _ _ =>
      intro Γ v U hty hv hUT _ _
      exfalso
      rcases hUT with rfl | hUT
      · exact hty.not_record hv fs rfl
      · obtain ⟨fs', hS⟩ := (hUT.peel_to rfl).record_src (Ty.peel_fst_not_refined _)
        exact hty.not_record hv fs' hS
  | @tuple ts hts ih =>
      intro Γ v U hty hv hUT hb hr
      -- The components, each typed at a type its position's type is structurally above.
      obtain ⟨es, rfl, hlen, hcomp⟩ :
          ∃ es, v = .tuple es ∧ es.length = ts.length ∧
            ∀ (i : Nat) e T, es[i]? = some e → ts[i]? = some T →
              ∃ U', HasTy Th Γ e U' ∧ (U' = T ∨ StructurallyBelow Th U' T) := by
        rcases hUT with rfl | hUT
        · exact hty.canonical_tuple hv ts rfl
        · obtain ⟨Ss, hS, hwidth, hsubel⟩ :=
            (hUT.peel_to rfl).tuple_inv (Ty.peel_fst_not_refined _)
          obtain ⟨es, hes, hlen', hty'⟩ := hty.canonical_tuple hv Ss hS
          refine ⟨es, hes, hlen'.trans hwidth, fun i e T h1 h2 => ?_⟩
          have hiS : i < Ss.length := by
            have := (List.getElem?_eq_some_iff.mp h2).1
            omega
          have hSs : Ss[i]? = some Ss[i] := List.getElem?_eq_getElem hiS
          obtain ⟨U', hU', hUS⟩ := hty' i e Ss[i] h1 hSs
          refine ⟨U', hU', .inr ?_⟩
          rcases hUS with rfl | hUS
          · exact hsubel i _ T hSs h2
          · exact hUS.trans (hsubel i Ss[i] T hSs h2)
      have hall : ∀ e ∈ es, e.IsVal := by cases hv with | tuple h => exact h
      have hsat := (R.tuple_iff hv hlen).mp ⟨hb, hr⟩
      refine .tuple hlen fun i e T h1 h2 => ?_
      obtain ⟨U', hU', hUT'⟩ := hcomp i e T h1 h2
      obtain ⟨hbT, hrT⟩ := hsat i e T h1 h2
      exact ih T (List.mem_of_getElem? h2) hU' (hall e (List.mem_of_getElem? h1)) hUT' hbT hrT
  | @refined b ps hps hne hbr _ ih =>
      intro Γ v U hty hv hUT hb hr
      rcases hUT with rfl | hUT
      · exact hty
      · have hUb : StructurallyBelow Th U b := by
          have h1 := StructurallyBelow.peel_iff.mp hUT
          rw [show (Ty.refined b ps).peel.1 = b.peel.1 from rfl] at h1
          exact StructurallyBelow.peel_iff.mpr h1
        rw [Ty.liftedRefinements_refined_nil, Predicate.allHold_append, Bool.and_eq_true] at hr
        have hbb : Th.inBase (R.pt v) b := by simpa [Theory.inBase, Ty.leaves] using hb
        have hvb := ih hty hv (.inr hUb) hbb hr.2
        refine .refineV hvb hv ?_ hne hps hbr
        rw [← R.allHold_eq hv]
        exact hr.1

/-! ## Preservation -/

theorem preservation_aux (R : Th.ValueReading) {Γ : List Ty} {e : Term} {T : Ty}
    (h : HasTy Th Γ e T) :
    ∀ e', Term.Step e e' → (∀ X ∈ Γ, X.TermFragment) → HasTy Th Γ e' T := by
  induction h with
  | lit l => intro e' hs; cases hs
  | var _ => intro e' hs; cases hs
  | lam _ _ _ => intro e' hs; cases hs
  | @app Γ' f a n k dom cod hf ha ihf iha =>
      intro e' hs hΓ
      cases hs with
      | appL hsf => exact .app (ihf _ hsf hΓ) ha
      | appR hvf hsa => exact .app hf (iha _ hsa hΓ)
      | beta hva =>
          obtain ⟨c₀, hbody, himp_dom, himp_cod⟩ :=
            hf.lam_inv rfl hΓ n k dom cod (by simp [Ty.peel])
          exact himp_cod _ _ (hbody.subst_one (himp_dom _ _ ha))
  | @letE Γ' bound body T' U' hb hbody ihb _ =>
      intro e' hs hΓ
      cases hs with
      | letL hsb => exact .letE (ihb _ hsb hΓ) hbody
      | letV hvb => exact hbody.subst_one hb
  | @tuple Γ' es Ts hlen helem ih =>
      intro e' hs hΓ
      cases hs with
      | @tupleAt pre e0 e0' post hpre hstep =>
          refine .tuple (by simpa using hlen) ?_
          intro i e T h1 h2
          by_cases hip : i = pre.length
          · subst hip
            rw [List.getElem?_append_right (Nat.le_refl _)] at h1
            simp at h1
            subst h1
            have h0 : (pre ++ e0 :: post)[pre.length]? = some e0 := by
              rw [List.getElem?_append_right (Nat.le_refl _)]; simp
            exact ih _ e0 T h0 h2 _ hstep hΓ
          · have hsame : (pre ++ e0' :: post)[i]? = (pre ++ e0 :: post)[i]? := by
              by_cases hlt : i < pre.length
              · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
              · have hge : pre.length ≤ i := Nat.le_of_not_lt hlt
                rw [List.getElem?_append_right hge,
                  List.getElem?_append_right hge]
                have hi1 : i - pre.length = (i - pre.length - 1) + 1 := by omega
                rw [hi1, List.getElem?_cons_succ, List.getElem?_cons_succ]
            rw [hsame] at h1
            exact helem i e T h1 h2
  | @proj Γ' e0 i Ts T he hi ih =>
      intro e' hs hΓ
      cases hs with
      | projE hse => exact .proj (ih _ hse hΓ) hi
      | projV hall hes =>
          -- The component's point satisfies its position's description, which the tuple's point
          -- satisfies at the component's path, so the reading types it there.
          obtain ⟨es', heq, hlen, hty⟩ :=
            he.canonical_tuple (.tuple hall) Ts (by simp [Ty.peel])
          injection heq with heq
          subst heq
          obtain ⟨U, hU, hUT⟩ := hty i _ T hes hi
          have hsat := (R.tuple_iff (.tuple hall) hlen).mp (he.value_refinements R (.tuple hall))
          obtain ⟨hbT, hrT⟩ := hsat i _ T hes hi
          have hTfrag : T.TermFragment := by
            cases hasTy_fragment he hΓ with | tuple ha => exact ha T (List.mem_of_getElem? hi)
          exact HasTy.of_reading R hTfrag hU (hall _ (List.mem_of_getElem? hes)) hUT hbT hrT
  | variant hfrag _ hlk ih =>
      intro e' hs hΓ
      cases hs with
      | variantE hse => exact .variant hfrag (ih _ hse hΓ) hlk
  | @caseE Γ' scrut arms U tags hU hscrut hcov harms ihs _ =>
      intro e' hs hΓ
      cases hs with
      | caseS hss => exact .caseE hU (ihs _ hss hΓ) hcov harms
      | caseV hw hbody =>
          obtain ⟨tag', w', T', heq, hlk, hwty⟩ :=
            hscrut.canonical_variant (.variant _ hw) tags (by simp [Ty.peel])
          injection heq with heq1 heq2
          subst heq1
          subst heq2
          rw [lookupBy_eq_lookup] at hlk
          exact (harms _ T' _ hlk hbody).subst_one hwty
  | cast hty hne hcl hbase ih =>
      intro e' hs hΓ
      cases hs with
      | castE hse => exact .cast (ih _ hse hΓ) hne hcl hbase
      | castV hve hch => exact .refineV hty hve hch hne hcl hbase
  | refineV _ hval _ _ _ _ _ =>
      intro e' hs
      exact absurd hs hval.not_step
  | sub _ hsub hfrag ih =>
      intro e' hs hΓ
      exact .sub (ih _ hs hΓ) hsub hfrag

/-- **Preservation**: one step keeps the type, under a fragment context, in a theory that reads the
values. A projection needs the reading: the relation's semantic part relates two tuple types by
their whole lifted descriptions, so a component's type follows from what the tuple's point
satisfies, not from a per-position edge. -/
theorem preservation (R : Th.ValueReading) {Γ : List Ty} {e e' : Term} {T : Ty}
    (hΓ : ∀ X ∈ Γ, X.TermFragment) (h : HasTy Th Γ e T) (hs : Term.Step e e') :
    HasTy Th Γ e' T :=
  preservation_aux R h e' hs hΓ

/-! ## Multi-step evaluation and refinement soundness -/

/-- Reflexive-transitive closure of `Step`. -/
inductive Term.Steps : Term → Term → Prop
  | refl (e : Term) : Term.Steps e e
  | head {e e' e''} : Term.Step e e' → Term.Steps e' e'' → Term.Steps e e''

theorem preservation_star (R : Th.ValueReading) {Γ : List Ty} {e e' : Term}
    (hs : Term.Steps e e') (hΓ : ∀ X ∈ Γ, X.TermFragment) :
    ∀ {T : Ty}, HasTy Th Γ e T → HasTy Th Γ e' T := by
  induction hs with
  | refl _ => exact fun h => h
  | head hstep _ ih => exact fun h => ih (preservation R hΓ h hstep)

/-- **Refinement soundness**: in a theory that reads values, a closed term of refined type that
evaluates to a value satisfies every refinement. The relation adds a refinement only where the
theory entails it at the value's point, and the `castV` step checks the rest. -/
theorem refinement_soundness (R : Th.ValueReading) {e v : Term} {T : Ty}
    {refinements : List Predicate}
    (h : HasTy Th [] e (.refined T refinements)) (hs : Term.Steps e v)
    (hv : v.IsVal) : Term.refinementsHold refinements v = true := by
  have hty := preservation_star R hs (by simp) h
  have hcl := (hty.value_refinements R hv).2
  rw [Ty.liftedRefinements_refined_nil, Predicate.allHold_append, Bool.and_eq_true] at hcl
  rw [← R.allHold_eq hv]
  exact hcl.1

/-! ## Case-binder soundness -/

/-- The naive case-binder statement, for tag arms: the payload of a
well-typed variant value really has the type the scrutinee's tag table assigns — so `caseV`'s
substitution feeds each arm's binder a value of the bound it was typed under. The Rust's `case _:`
payload-binder defect lives in *wildcard* arms, which this model does not yet have; refuting the
naive statement there needs that extension (recorded in `Term.lean`'s module
docs as a later increment). -/
theorem case_binder_sound {Γ : List Ty} {v : Term} {tag : FieldKey}
    {tags : List (FieldKey × Ty)}
    (h : HasTy Th Γ (.variant tag v) (.variant tags))
    (hv : (Term.variant tag v).IsVal) :
    ∃ T, lookupBy tags tag = some T ∧ HasTy Th Γ v T := by
  obtain ⟨tag', w, T, heq, hlk, hty⟩ :=
    h.canonical_variant hv tags (by simp [Ty.peel])
  injection heq with h1 h2
  subst h1
  subst h2
  exact ⟨T, hlk, hty⟩

end CclFormal
