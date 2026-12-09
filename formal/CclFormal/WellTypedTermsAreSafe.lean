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
  two leaves of the `Int` chain outright. A product's rules take both sides with their refinement
  layers, so one `cases` inverts an edge into a product (`StructurallyBelow.tuple_src`). Into any
  other head, peeling both sides (`StructurallyBelow.peel_to`) plus one `cases` is the inversion.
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
theorem StructurallyBelow.fn_src {Δ : List Binder} {m : Option Path} {S : Ty} {n k d c}
    (h : StructurallyBelow Th Δ m S (.fn n k d c)) (hS : S.isRefined = false) :
    ∃ n' k' d' c', S = .fn n' k' d' c' := by
  cases h with
  | fnCompute => exact ⟨_, _, _, _, rfl⟩
  | fnData => exact ⟨_, _, _, _, rfl⟩
  | chain _ hb => simp [inIntChain] at hb
  | refinedL _ => simp [Ty.isRefined] at hS
  | tuple _ hy | tupleOpen _ hy | openTuple _ hy | record _ hy => simp [Ty.peel] at hy

/-- Function edge inversion: exactly the contravariant domain, and the codomain edge under the
binder at the rhs's domain. -/
theorem StructurallyBelow.fn_inv {Δ : List Binder} {m : Option Path} {n0 n1 : Option String}
    {k0 k1 : FunKind} {d0 d1 c0 c1 : Ty}
    (h : StructurallyBelow Th Δ m (.fn n0 k0 d0 c0) (.fn n1 k1 d1 c1)) :
    Subtyping Th Δ d1 d0 ∧ Subtyping Th (.dom d1 :: Δ) c0 c1 := by
  cases h with
  | fnCompute _ _ hd hwd hc hwc => exact ⟨⟨hd, hwd⟩, ⟨hc, hwc⟩⟩
  | fnData hd hwd _ _ hc hwc => exact ⟨⟨hd, hwd⟩, ⟨hc, hwc⟩⟩
  | chain ha _ => simp [inIntChain] at ha
  | tuple hx | tupleOpen hx | openTuple hx | record hx => simp [Ty.peel] at hx

/-- A type structurally below a tuple type peels to a tuple type of the same width, each position
structurally below the target's in the position's context. -/
theorem StructurallyBelow.tuple_src {Δ : List Binder} {m : Option Path} {S W : Ty} {Ts : List Ty}
    (h : StructurallyBelow Th Δ m S W) (hW : W.peel.1 = .tuple Ts) :
    ∃ Ss, S.peel.1 = .tuple Ss ∧ Ss.length = Ts.length ∧
      ∀ (i : Nat) t0 t1, Ss[i]? = some t0 → Ts[i]? = some t1 →
        StructurallyBelow Th (positionContext Δ S m i) (partMode m (.idx i)) t0 t1 := by
  have hp : W.peel.1.isProduct = true := by rw [hW]; rfl
  cases h with
  | tuple hx hy hlen hpt => rw [hW] at hy; cases hy; exact ⟨_, hx, hlen, hpt⟩
  | tupleOpen _ hy => rw [hW] at hy; cases hy
  | openTuple _ hy => rw [hW] at hy; cases hy
  | record _ hy => rw [hW] at hy; cases hy
  | chain _ hb => rw [Ty.isProduct_peel_of_inIntChain hb] at hp; cases hp
  | refinedL hpb hsub => have := hsub.isProduct_peel; rw [hpb, hp] at this; cases this
  | refinedR hpb => simp only [Ty.peel] at hp; rw [hpb] at hp; cases hp
  | _ => simp [Ty.peel, Ty.isProduct] at hp

/-- An unrefined type structurally below a variant type is a variant type, every tag it may
produce accepted (find-first) with its payload below the acceptor's, each a frame of its own. -/
theorem StructurallyBelow.variant_inv {Δ : List Binder} {m : Option Path} {S : Ty}
    {tagsW : List (FieldKey × Ty)}
    (h : StructurallyBelow Th Δ m S (.variant tagsW)) (hS : S.isRefined = false) :
    ∃ tagsS, S = .variant tagsS ∧
      ∀ tg t0, (tg, t0) ∈ tagsS →
        ∃ t1, lookupBy tagsW tg = some t1 ∧ Subtyping Th Δ t0 t1 := by
  cases h with
  | variant hcov hpay hw =>
      refine ⟨_, rfl, fun tg t0 hmem => ?_⟩
      obtain ⟨t1, ht1⟩ := Option.isSome_iff_exists.mp (hcov tg t0 hmem)
      exact ⟨t1, ht1, hpay tg t0 t1 hmem ht1, hw tg t0 t1 hmem ht1⟩
  | chain _ hb => simp [inIntChain] at hb
  | refinedL _ => simp [Ty.isRefined] at hS
  | tuple _ hy | tupleOpen _ hy | openTuple _ hy | record _ hy => simp [Ty.peel] at hy

/-- A type structurally below a record type peels to a record type. -/
theorem StructurallyBelow.record_src {Δ : List Binder} {m : Option Path} {S W : Ty}
    {fs : List (String × Ty)} (h : StructurallyBelow Th Δ m S W) (hW : W.peel.1 = .record fs) :
    ∃ fs', S.peel.1 = .record fs' := by
  have hp : W.peel.1.isProduct = true := by rw [hW]; rfl
  cases h with
  | record hx => exact ⟨_, hx⟩
  | tuple _ hy => rw [hW] at hy; cases hy
  | tupleOpen _ hy => rw [hW] at hy; cases hy
  | openTuple _ hy => rw [hW] at hy; cases hy
  | chain _ hb => rw [Ty.isProduct_peel_of_inIntChain hb] at hp; cases hp
  | refinedL hpb hsub => have := hsub.isProduct_peel; rw [hpb, hp] at this; cases this
  | refinedR hpb => simp only [Ty.peel] at hp; rw [hpb] at hp; cases hp
  | _ => simp [Ty.peel, Ty.isProduct] at hp

/-- A structural edge into a type whose peel is `X`, no product, is one from the peeled source into
`X`. -/
theorem StructurallyBelow.peel_to {Δ : List Binder} {m : Option Path} {S W X : Ty}
    (h : StructurallyBelow Th Δ m S W) (hW : W.peel.1 = X) (hX : X.isProduct = false) :
    StructurallyBelow Th Δ m S.peel.1 X := by
  have hWp : W.peel.1.isProduct = false := by rw [hW]; exact hX
  have hSp : S.peel.1.isProduct = false := h.isProduct_peel ▸ hWp
  exact hW ▸ h.peel hSp

/-- An edge into a type that is no product is one at any mode: only a product's rules read the
mode. -/
theorem StructurallyBelow.remode {Δ : List Binder} {m : Option Path} {S W : Ty}
    (h : StructurallyBelow Th Δ m S W) (hW : W.peel.1.isProduct = false) (m' : Option Path) :
    StructurallyBelow Th Δ m' S W := by
  induction h with
  | base b => exact .base b
  | chain ha hb => exact .chain ha hb
  | dataSource s => exact .dataSource s
  | txn => exact .txn
  | fnCompute h1 h2 h3 h4 h5 h6 => exact .fnCompute h1 h2 h3 h4 h5 h6
  | fnData h1 h2 h3 h4 h5 h6 => exact .fnData h1 h2 h3 h4 h5 h6
  | tuple _ hy => rw [hy] at hW; cases hW
  | tupleOpen _ hy => rw [hy] at hW; cases hW
  | openTuple _ hy => rw [hy] at hW; cases hW
  | record _ hy => rw [hy] at hW; cases hW
  | variant h1 h2 h3 => exact .variant h1 h2 h3
  | refinedL hp _ ih => exact .refinedL hp (ih hW)
  | refinedR hp _ ih => exact .refinedR hp (ih (by simpa [Ty.peel] using hW))

/-- A refinement layer on the rhs drops from a structural edge: the structural part reads no rhs
refinement. -/
theorem StructurallyBelow.of_refined_right {Δ : List Binder} {m : Option Path} {S b : Ty}
    {ps : List Predicate} (h : StructurallyBelow Th Δ m S (.refined b ps))
    (hb : b.isRefined = false) : StructurallyBelow Th Δ m S b := by
  have hpb : (Ty.refined b ps).peel.1 = b.peel.1 := rfl
  have hbb : b.peel.1 = b := by rw [Ty.peel_of_not_refined hb]
  by_cases hp : b.isProduct = true
  · cases h with
    | tuple hx hy hlen hpt => exact .tuple hx (hpb ▸ hy) hlen hpt
    | tupleOpen hx hy hlen hpt => exact .tupleOpen hx (hpb ▸ hy) hlen hpt
    | openTuple hx hy hlen hpt => exact .openTuple hx (hpb ▸ hy) hlen hpt
    | record hx hy hsome hsub => exact .record hx (hpb ▸ hy) hsome hsub
    | refinedL hpS hsub =>
        have := hsub.isProduct_peel
        rw [hpS, hpb, hbb, hp] at this
        cases this
    | refinedR hpr => rw [hbb, hp] at hpr; cases hpr
    | chain _ hc => simp [inIntChain] at hc
  · have hp' : b.peel.1.isProduct = false := by rw [hbb]; simpa using hp
    have hS : S.peel.1.isProduct = false := by
      have := h.isProduct_peel
      rw [hpb, hp'] at this
      exact this
    exact (StructurallyBelow.peel_iff hS hp').mpr (by
      have := (StructurallyBelow.peel_iff (y := .refined b ps) hS hp').mp h
      rwa [hpb] at this)

/-- A type whose leaves the theory does not read and that carries no lifted refinement is above
every type: a function, a variant, a data source and `Txn` are. -/
theorem Theory.within_of_opaque {S W : Ty}
    (hp : ∀ p : Th.Point, ∀ e ∈ W.leaves [], Th.inLeaf p e.1 e.2)
    (hr : W.liftedRefinements [] = []) {Δ : List Binder} : Th.Within Δ S W :=
  fun p _ _ _ => ⟨hp p, by rw [Ty.refinementsIn, hr]; rfl⟩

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
  | sub _ _ hfrag _ _ _ _ _ _ => exact fun _ => hfrag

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
theorem eval_shift {v : Term} (c : Nat) (p : Predicate) :
    Predicate.eval (v.shift c) p = Predicate.eval v p :=
  Predicate.evalIn_congr (fun l => by
    obtain ⟨r, π⟩ := l
    cases r <;> simp [Term.litIn, litAt_shift]) p

/-- Same for substitution into a *value*: values have no free variables at
their literal-observable surface. -/
theorem eval_subst {v : Term} (hv : v.IsVal) (k : Nat) (u : Term) (p : Predicate) :
    Predicate.eval (Term.subst k u v) p = Predicate.eval v p :=
  Predicate.evalIn_congr (fun l => by
    obtain ⟨r, π⟩ := l
    cases r <;> simp [Term.litIn, litAt_subst hv]) p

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
  | @sub Γ e S W' Δ ws _ hsub hfrag hΔ hlen hval _ ih ihw =>
      intro Γ₁ Γ₂ U hΓ
      refine .sub (ws := ws.map (·.shift Γ₁.length)) (ih Γ₁ Γ₂ U hΓ) hsub hfrag hΔ
        (by simpa using hlen) ?_ ?_
      · intro i w hw
        rw [List.getElem?_map] at hw
        cases hwi : ws[i]? with
        | none => rw [hwi] at hw; simp at hw
        | some w0 =>
            rw [hwi] at hw
            simp only [Option.map_some, Option.some.injEq] at hw
            subst hw
            exact (hval i w0 hwi).shift _
      · intro i w D hw hD
        rw [List.getElem?_map] at hw
        cases hwi : ws[i]? with
        | none => rw [hwi] at hw; simp at hw
        | some w0 =>
            rw [hwi] at hw
            simp only [Option.map_some, Option.some.injEq] at hw
            subst hw
            exact ihw i w0 D hwi hD Γ₁ Γ₂ U hΓ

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
  | @sub Γ e S W' Δ ws _ hsub hfrag hΔ hlen hval _ ih ihw =>
      intro Γ₁ Γ₂ T v hΓ hv
      refine .sub (ws := ws.map (Term.subst Γ₁.length v)) (ih Γ₁ Γ₂ T v hΓ hv) hsub hfrag hΔ
        (by simpa using hlen) ?_ ?_
      · intro i w hw
        rw [List.getElem?_map] at hw
        cases hwi : ws[i]? with
        | none => rw [hwi] at hw; simp at hw
        | some w0 =>
            rw [hwi] at hw
            simp only [Option.map_some, Option.some.injEq] at hw
            subst hw
            exact (hval i w0 hwi).subst _ _
      · intro i w D hw hD
        rw [List.getElem?_map] at hw
        cases hwi : ws[i]? with
        | none => rw [hwi] at hw; simp at hw
        | some w0 =>
            rw [hwi] at hw
            simp only [Option.map_some, Option.some.injEq] at hw
            subst hw
            exact ihw i w0 D hwi hD Γ₁ Γ₂ T v hΓ hv

/-- The working corollary: substituting a term of the binder's type under
one binder. -/
theorem HasTy.subst_one {Γ : List Ty} {body v : Term} {T U : Ty}
    (hbody : HasTy Th (T :: Γ) body U) (hv : HasTy Th Γ v T) :
    HasTy Th Γ (Term.subst 0 v body) U := by
  simpa using hbody.subst_preserves [] Γ T v rfl (by simpa using hv)

/-! ## Subsumption chains

Tuple subtyping relates the components structurally and the whole tuples semantically, so a
component of a value typed through a chain of subsumptions relates to its position's type only by
the chain's structural edges. Each edge is a part of an enclosing product's edge, judged in the
part's context: the context of the subsumption, the subsumption's lhs as root, and the earlier
positions as aliases of it. A `SubChain` records those edges with the values each context's binders
hold, the root holding the tuple value whose component the chain follows, and a component crosses
it edge by edge (`HasTy.of_reading`). -/

theorem Binder.boundTypes_positionAliases (σ : Path) (Δ : List Binder) :
    (i : Nat) → Binder.boundTypes (positionAliases σ i ++ Δ) = Binder.boundTypes Δ
  | 0 => rfl
  | i + 1 => Binder.boundTypes_positionAliases σ Δ i

/-- A chain of structural edges from `U` to `W`, each a part of an enclosing product's edge under a
binder context whose binders hold values typed in `Γ`, and each edge's upper type in the term
fragment. -/
inductive SubChain (Th : Theory) (Γ : List Ty) : Ty → Ty → Prop
  | refl (U : Ty) : SubChain Th Γ U U
  | step {U V W : Ty} {Δ : List Binder} {σ : Path} {ws : List Term} :
      SubChain Th Γ U V → StructurallyBelow Th Δ (some σ) V W → W.TermFragment →
      HasTy.Values Th Γ (Binder.boundTypes Δ) ws → SubChain Th Γ U W

theorem SubChain.trans {Γ : List Ty} {U V W : Ty} (h1 : SubChain Th Γ U V)
    (h2 : SubChain Th Γ V W) : SubChain Th Γ U W := by
  induction h2 with
  | refl => exact h1
  | step _ hVW hW hws ih => exact .step ih hVW hW hws

/-- A chain into a tuple type starts at a tuple type of the same width, each position chained to
the target's. -/
theorem SubChain.tuple_inv {Γ : List Ty} {U W : Ty} (h : SubChain Th Γ U W) :
    ∀ {ts : List Ty}, W.peel.1 = .tuple ts →
      ∃ Ss, U.peel.1 = .tuple Ss ∧ Ss.length = ts.length ∧
        ∀ (i : Nat) s t, Ss[i]? = some s → ts[i]? = some t → SubChain Th Γ s t := by
  induction h with
  | refl =>
      intro ts hW
      exact ⟨ts, hW, rfl, fun i s t h1 h2 => by rw [h1] at h2; cases h2; exact .refl _⟩
  | @step V W Δ σ ws _ hVW hWf hws ih =>
      intro ts hW
      obtain ⟨Ss', hV, hwidth', hel'⟩ := hVW.tuple_src hW
      obtain ⟨Ss, hU, hwidth, hel⟩ := ih hV
      have hWp : (Ty.tuple ts).TermFragment := hW ▸ hWf.peel_fst
      refine ⟨Ss, hU, hwidth.trans hwidth', fun i s t h1 h2 => ?_⟩
      have hiS : i < Ss'.length := by
        have := (List.getElem?_eq_some_iff.mp h2).1
        omega
      have hSs : Ss'[i]? = some Ss'[i] := List.getElem?_eq_getElem hiS
      have htf : t.TermFragment := by
        cases hWp with | tuple ha => exact ha t (List.mem_of_getElem? h2)
      have hws' : HasTy.Values Th Γ (Binder.boundTypes (positionContext Δ V (some σ) i)) ws := by
        rw [positionContext, partsContext, Binder.boundTypes_positionAliases]
        exact hws
      exact .step (σ := σ ++ [.idx i]) (hel i s Ss'[i] h1 hSs) (hel' i Ss'[i] t hSs h2) htf hws'

/-- A chain into a record type starts at a record type. -/
theorem SubChain.record_src {Γ : List Ty} {U W : Ty} (h : SubChain Th Γ U W) :
    ∀ {fs : List (String × Ty)}, W.peel.1 = .record fs → ∃ fs', U.peel.1 = .record fs' := by
  induction h with
  | refl => exact fun hW => ⟨_, hW⟩
  | step _ hVW _ _ ih =>
      intro fs hW
      obtain ⟨fs', hV⟩ := hVW.record_src hW
      exact ih hV

/-- The heads whose leaves the theory does not read and that carry no lifted refinement. -/
def Ty.opaqueHead : Ty → Bool
  | .fn .. | .variant _ | .dataSource _ | .txn => true
  | _ => false

theorem Ty.isProduct_of_opaqueHead : {t : Ty} → t.opaqueHead = true → t.isProduct = false
  | .fn .., _ | .variant _, _ | .dataSource _, _ | .txn, _ => rfl
  | .base _, h | .uintRange _, h | .tuple _, h | .openTuple _, h | .record _, h
  | .refined _ _, h => by simp [Ty.opaqueHead] at h

/-- A type structurally below an opaque head peels to an opaque head. -/
theorem StructurallyBelow.opaqueHead_src {Δ : List Binder} {m : Option Path} {V W : Ty}
    (h : StructurallyBelow Th Δ m V W) (hW : W.peel.1.opaqueHead = true) :
    V.peel.1.opaqueHead = true := by
  have hWp := Ty.isProduct_of_opaqueHead hW
  have h' := h.peel (h.isProduct_peel ▸ hWp)
  have hV := Ty.peel_fst_not_refined V
  have hW' := Ty.peel_fst_not_refined W
  generalize V.peel.1 = a at h' hV ⊢
  generalize W.peel.1 = b at h' hW hW'
  cases h' with
  | chain _ hb => cases b <;> simp_all [Ty.opaqueHead, inIntChain]
  | tuple _ hy | tupleOpen _ hy | openTuple _ hy | record _ hy =>
      cases b <;> simp_all [Ty.opaqueHead, Ty.peel, Ty.isRefined]
  | _ => simp_all [Ty.opaqueHead, Ty.isRefined]

/-- Every type is within an opaque head, under any context. -/
theorem Theory.within_opaqueHead {Δ : List Binder} {S W : Ty} (hW : W.opaqueHead = true) :
    Th.Within Δ S W := by
  refine Th.within_of_opaque (fun p e he => ?_) ?_
  · cases W <;> simp_all [Ty.opaqueHead, Ty.leaves] <;> (subst he; trivial)
  · cases W <;> simp_all [Ty.opaqueHead, Ty.liftedRefinements]

/-! ## Canonical forms (modulo refinement peeling)

Each is an induction over the typing derivation: the head rule supplies the shape, `refineV` peels a
layer, and `sub` crosses one relation link by the head inversion. `IsVal` dismisses every non-value
rule. -/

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
  | @sub Γ' e S W' Δ ws _ hsub _ _ _ _ _ ih _ =>
      intro hv n k d c hW
      obtain ⟨n', k', d', c', hS⟩ :=
        (hsub.1.peel_to hW rfl).fn_src (Ty.peel_fst_not_refined _)
      exact ih hv n' k' d' c' hS

theorem HasTy.canonical_tuple {Γ : List Ty} {v : Term} {W : Ty}
    (h : HasTy Th Γ v W) : (∀ X ∈ Γ, X.TermFragment) →
    v.IsVal → ∀ Ts, W.peel.1 = .tuple Ts →
      ∃ es, v = .tuple es ∧ es.length = Ts.length ∧
        (∀ (i : Nat) e T, es[i]? = some e → Ts[i]? = some T →
          ∃ U, HasTy Th Γ e U ∧ SubChain Th Γ U T) := by
  induction h with
  | lit l =>
      intro _ _ Ts hW
      cases l <;> simp [Lit.ty, Ty.peel] at hW
  | lam _ _ _ =>
      intro _ _ Ts hW
      simp [Ty.peel] at hW
  | var _ => intro _ hv; cases hv
  | app _ _ _ _ => intro _ hv; cases hv
  | letE _ _ _ _ => intro _ hv; cases hv
  | @tuple Γ' es Ts' hlen helem _ =>
      intro _ _ Ts hW
      rw [Ty.peel_of_not_refined (by simp [Ty.isRefined])] at hW
      injection hW with hTs
      subst hTs
      exact ⟨es, rfl, hlen, fun i e T h1 h2 => ⟨T, helem i e T h1 h2, .refl _⟩⟩
  | proj _ _ _ => intro _ hv; cases hv
  | variant _ _ _ _ =>
      intro _ _ Ts hW
      simp [Ty.peel] at hW
  | caseE _ _ _ _ _ _ => intro _ hv; cases hv
  | cast _ _ _ _ _ => intro _ hv; cases hv
  | refineV _ _ _ _ _ _ ih =>
      intro hΓ hv Ts hW
      simp only [Ty.peel] at hW
      exact ih hΓ hv Ts hW
  | @sub Γ' e S W' Δ ws hty hsub hfrag hΔ hlen hval hwit ih _ =>
      intro hΓ hv Ts hW
      obtain ⟨Ss, hS, hwidth, hsubel⟩ := hsub.1.tuple_src hW
      obtain ⟨es, hes, hlen', hcomp⟩ := ih hΓ hv Ss hS
      have hWp : (Ty.tuple Ts).TermFragment := hW ▸ hfrag.peel_fst
      have hws : HasTy.Values Th Γ' (Binder.boundTypes Δ) ws := ⟨hΔ, hlen, hval, hwit⟩
      -- The root of each position's context holds the tuple value itself.
      have hroot : ∀ i, HasTy.Values Th Γ' (Binder.boundTypes (positionContext Δ S none i))
          (e :: ws) := by
        intro i
        rw [positionContext, partsContext, Binder.boundTypes_positionAliases]
        exact hws.cons (hasTy_fragment hty hΓ) hv hty
      refine ⟨es, hes, hlen'.trans hwidth, ?_⟩
      intro i c T h1 h2
      have hiS : i < Ss.length := by
        have := (List.getElem?_eq_some_iff.mp h2).1
        omega
      have hSs : Ss[i]? = some Ss[i] := List.getElem?_eq_getElem hiS
      obtain ⟨U, hU, hUS⟩ := hcomp i c Ss[i] h1 hSs
      have hTf : T.TermFragment := by
        cases hWp with | tuple ha => exact ha T (List.mem_of_getElem? h2)
      exact ⟨U, hU, .step hUS (hsubel i Ss[i] T hSs h2) hTf (hroot i)⟩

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
  | sub _ hsub _ _ _ _ _ ih _ =>
      intro hv fs hW
      obtain ⟨fs', hS⟩ := hsub.1.record_src hW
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
  | @sub Γ' e S W' Δ ws _ hsub hfrag hΔ hlen hval hwit ih _ =>
      intro hv tags hW
      obtain ⟨tagsS, hS, hpay⟩ :=
        (hsub.1.peel_to hW rfl).variant_inv (Ty.peel_fst_not_refined _)
      obtain ⟨tag, w, T', hw, hlkS, hty⟩ := ih hv tagsS hS
      obtain ⟨T, hlkW, hsubT⟩ := hpay tag T' (lookupBy_mem hlkS)
      have hWp : (Ty.variant tags).TermFragment := hW ▸ hfrag.peel_fst
      have hTfrag : T.TermFragment := by
        cases hWp with | variant ha => exact ha _ (lookupBy_mem hlkW)
      exact ⟨tag, w, T, hw, hlkW, hty.subUnder hsubT hTfrag ⟨hΔ, hlen, hval, hwit⟩⟩

/-! ## Lambda inversion by typing transport -/

/-- Typing transport in `Γ`: whatever is typed at `X` is typed at `Y`. The inversion's slack —
reflexive without `Subtyping.refl`'s `WellFormed` side condition, and composable across a
subsumption chain without transitivity of `Subtyping`. -/
def TyImplication (Th : Theory) (Γ : List Ty) (X Y : Ty) : Prop :=
  ∀ a, HasTy Th Γ a X → HasTy Th Γ a Y

/-- A lambda typed at a function type: its body is typed at some `c₀`, the function type's domain
transports to the lambda's, and given an argument value of the domain, `c₀` transports to the
codomain. Each subsumption in the chain relates the codomains under its binder, which the argument
value holds. -/
theorem HasTy.lam_inv {Γ : List Ty} {L : Term} {W : Ty} (h : HasTy Th Γ L W) :
    ∀ {d body}, L = .lam d body → (∀ X ∈ Γ, X.TermFragment) →
      ∀ n k dom cod, W.peel.1 = .fn n k dom cod →
        ∃ c₀, HasTy Th (d :: Γ) body c₀ ∧ TyImplication Th Γ dom d ∧
          ∀ a, a.IsVal → HasTy Th Γ a dom → TyImplication Th Γ c₀ cod := by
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
      exact ⟨_, hbody, fun _ ha => ha, fun _ _ _ _ hb => hb⟩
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
  | @sub Γ' e S W' Δ ws hty hsub hfrag hΔ hlen hval hwit ih _ =>
      intro d body hL hΓ n k dom cod hW
      subst hL
      have hws : HasTy.Values Th Γ' (Binder.boundTypes Δ) ws := ⟨hΔ, hlen, hval, hwit⟩
      have hpeel := hsub.1.peel_to hW rfl
      obtain ⟨n', k', d', c', hS⟩ := hpeel.fn_src (Ty.peel_fst_not_refined _)
      rw [hS] at hpeel
      have hSfrag : S.TermFragment := hasTy_fragment hty hΓ
      have hSp : (Ty.fn n' k' d' c').TermFragment := hS ▸ hSfrag.peel_fst
      have hWp : (Ty.fn n k dom cod).TermFragment := hW ▸ hfrag.peel_fst
      cases hSp with | fn hd' hc' =>
      cases hWp with | fn hdW hcW =>
      obtain ⟨hdom_sub, hcod_sub⟩ := hpeel.fn_inv
      obtain ⟨c₀, hbody, himp_dom, himp_cod⟩ := ih rfl hΓ n' k' d' c' hS
      refine ⟨c₀, hbody, fun a ha => himp_dom a (ha.subUnder hdom_sub hd' hws), ?_⟩
      intro a hva ha b hb
      exact (himp_cod a hva (ha.subUnder hdom_sub hd' hws) b hb).subUnder hcod_sub hcW
        (hws.cons hdW hva ha)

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
          he.canonical_tuple (by simp) hve Ts (by simp [Ty.peel])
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
  | sub _ _ _ _ _ _ _ ih _ => exact ih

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

theorem atom_lift (q : Predicate) : Th.atom (R.pt [v]) (q.lift π) = Th.atom (R.pt [w]) q := by
  rw [R.atom_eval [v] (by simpa using hv),
    R.atom_eval [w] (by simpa using Term.isVal_valueAt π hv hw), Predicate.evalIn_lift hw]

theorem allHold_map_lift (qs : List Predicate) :
    Predicate.allHold (Th.atom (R.pt [v])) (qs.map (·.lift π)) =
      Predicate.allHold (Th.atom (R.pt [w])) qs := by
  rw [Predicate.allHold_lift]
  congr 1
  funext q
  exact R.atom_lift hv hw q

theorem prim_append (σ : Path) (b : BaseTy) :
    Th.prim (R.pt [v]) (π ++ σ) b ↔ Th.prim (R.pt [w]) σ b := by
  rw [R.prim_lit v [] hv (by simp), R.prim_lit w [] (Term.isVal_valueAt π hv hw) (by simp),
    Term.litAt_append hw]

theorem inLeaf_append (σ : Path) (l : Ty) :
    Th.inLeaf (R.pt [v]) (π ++ σ) l ↔ Th.inLeaf (R.pt [w]) σ l := by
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
    (∀ e ∈ t.leaves π, Th.inLeaf (R.pt [v]) e.1 e.2) ↔ Th.inBase (R.pt [w]) t := by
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
    Predicate.allHold (Th.atom (R.pt [v])) (t.liftedRefinements π) =
      Predicate.allHold (Th.atom (R.pt [w])) (t.liftedRefinements []) := by
  have h := Ty.liftedRefinements_append π [] t
  simp only [List.append_nil] at h
  rw [h, R.allHold_map_lift hv hw]

end Theory.ValueReading

/-- An element-only predicate reads no binder, so every relocation keeps it. -/
theorem Predicate.relocate_of_elemOnly (ρ : Nat → Loc) :
    (q : Predicate) → q.elemOnly = true → q.relocate ρ = q
  | .elem, _ | .litInt _, _ | .litBool _, _ | .litStr _, _ | .litUnit, _ => rfl
  | .unop op a, h => by
      simp only [Predicate.elemOnly] at h
      simp [Predicate.relocate, Predicate.relocate_of_elemOnly ρ a h]
  | .binop op a b, h => by
      simp only [Predicate.elemOnly, Bool.and_eq_true] at h
      simp [Predicate.relocate, Predicate.relocate_of_elemOnly ρ a h.1,
        Predicate.relocate_of_elemOnly ρ b h.2]
  | .proj a k, h => by
      simp only [Predicate.elemOnly] at h
      simp [Predicate.relocate, Predicate.relocate_of_elemOnly ρ a h]
  | .app f a, h => by
      simp only [Predicate.elemOnly, Bool.and_eq_true] at h
      simp [Predicate.relocate, Predicate.relocate_of_elemOnly ρ f h.1,
        Predicate.relocate_of_elemOnly ρ a h.2]
  | .var _, h | .piBound _, h | .lam _, h | .boundVar _, h | .cast _ _, h => by
      simp [Predicate.elemOnly] at h

/-- The lifted refinements of a fragment type are element-only. -/
theorem Ty.TermFragment.lifted_elemOnly {T : Ty} (hT : T.TermFragment) :
    ∀ (π : Path), ∀ q ∈ T.liftedRefinements π, q.elemOnly = true := by
  induction hT with
  | base | uintRange | dataSource | txn | fn | variant =>
      intro π q hq
      simp [Ty.liftedRefinements] at hq
  | @tuple ts _ ih =>
      intro π
      suffices h : ∀ (i : Nat) (us : List Ty), (∀ u ∈ us, u ∈ ts) →
          ∀ q ∈ Ty.liftedRefinementsSeq π i us, q.elemOnly = true from
        h 0 ts fun _ hu => hu
      intro i us hus
      induction us generalizing i with
      | nil => intro q hq; simp [Ty.liftedRefinementsSeq] at hq
      | cons u us ihu =>
          intro q hq
          simp only [Ty.liftedRefinementsSeq, List.mem_append, List.mem_map] at hq
          rcases hq with ⟨a, ha, rfl⟩ | hq
          · have hae := ih u (hus u (by simp)) _ a ha
            rw [Predicate.telescopeAt, Predicate.relocate_of_elemOnly _ a hae]
            exact hae
          · exact ihu (i + 1) (fun x hx => hus x (List.mem_cons_of_mem _ hx)) q hq
  | @record fs _ ih =>
      intro π
      suffices h : ∀ (gs : List (String × Ty)), (∀ g ∈ gs, g ∈ fs) →
          ∀ q ∈ Ty.liftedRefinementsFields π gs, q.elemOnly = true from
        h fs fun _ hg => hg
      intro gs hgs
      induction gs with
      | nil => intro q hq; simp [Ty.liftedRefinementsFields] at hq
      | cons g gs ihg =>
          intro q hq
          obtain ⟨n, t⟩ := g
          simp only [Ty.liftedRefinementsFields, List.mem_append] at hq
          rcases hq with hq | hq
          · exact ih (n, t) (hgs _ (by simp)) _ q hq
          · exact ihg (fun x hx => hgs x (List.mem_cons_of_mem _ hx)) q hq
  | @refined b ps hps _ _ _ ih =>
      intro π q hq
      simp only [Ty.liftedRefinements, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨q', hq', rfl⟩ | hq
      · exact Predicate.elemOnly_lift π q' (hps q' hq')
      · exact ih π q hq

/-- A tuple value's component `j` sits at the path `[.idx j]`. -/
theorem Term.valueAt_tuple_idx {es : List Term} {j : Nat} {e : Term} (h : es[j]? = some e) :
    (Term.tuple es).valueAt [.idx j] = some e := by
  simp [Term.valueAt, Term.child, h]

/-- A tuple value's point satisfies the description of a tuple type exactly where each component's
point satisfies its position's. -/
theorem Theory.ValueReading.tuple_iff (R : Th.ValueReading) {es : List Term} {Ts : List Ty}
    (hv : (Term.tuple es).IsVal) (hlen : es.length = Ts.length)
    (hTs : ∀ T ∈ Ts, T.TermFragment) :
    (Th.inBase (R.pt [.tuple es]) (.tuple Ts) ∧
      Predicate.allHold (Th.atom (R.pt [.tuple es])) ((Ty.tuple Ts).liftedRefinements []) = true) ↔
    ∀ (j : Nat) e T, es[j]? = some e → Ts[j]? = some T →
      Th.inBase (R.pt [e]) T ∧
        Predicate.allHold (Th.atom (R.pt [e])) (T.liftedRefinements []) = true := by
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
      have hq' : q ∈ T.liftedRefinements [.idx j] := by simpa using hq
      have hqe := (hTs T (List.mem_of_getElem? h2)).lifted_elemOnly _ q hq'
      exact hr q (Ty.mem_liftedRefinementsSeq.mpr
        ⟨j, T, h2, by simpa using ⟨q, hq', Predicate.relocate_of_elemOnly _ q hqe⟩⟩)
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
      simp only [List.nil_append, List.mem_map] at hqT
      obtain ⟨a, ha, rfl⟩ := hqT
      have hae := (hTs T (List.mem_of_getElem? hT)).lifted_elemOnly _ a ha
      rw [Predicate.telescopeAt, Predicate.relocate_of_elemOnly _ a hae]
      exact this a (by simpa using ha)

/-! ## Reading values under binder values

A value's point under binder values reads the element-only predicates, and so the fragment's types,
as the value's own point does. A subsumption under a context reads its semantic part at the point of
the value under the values the context's binders hold (`HasTy.value_refinements`). -/

namespace Theory.ValueReading

variable (R : Th.ValueReading) {v : Term} {ws : List Term} (hv : v.IsVal)
  (hws : ∀ w ∈ ws, w.IsVal)
include hv hws

theorem atom_cons {q : Predicate} (hq : q.elemOnly = true) :
    Th.atom (R.pt (v :: ws)) q = Th.atom (R.pt [v]) q := by
  have hall : ∀ x ∈ v :: ws, x.IsVal := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv
    · exact hws x hx
  rw [R.atom_eval _ hall, R.atom_eval [v] (by simpa using hv),
    Predicate.evalIn_cons_of_elemOnly (ws := []) q hq]

theorem allHold_cons {qs : List Predicate} (hqs : ∀ q ∈ qs, q.elemOnly = true) :
    Predicate.allHold (Th.atom (R.pt (v :: ws))) qs =
      Predicate.allHold (Th.atom (R.pt [v])) qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      simp only [Predicate.allHold, List.all_cons] at ih ⊢
      rw [Predicate.holds_congr_elemOnly (fun a ha => R.atom_cons hv hws ha) q
        (hqs q (by simp)), ih fun x hx => hqs x (List.mem_cons_of_mem _ hx)]

theorem prim_cons (π : Path) (b : BaseTy) :
    Th.prim (R.pt (v :: ws)) π b ↔ Th.prim (R.pt [v]) π b := by
  rw [R.prim_lit v ws hv hws, R.prim_lit v [] hv (by simp)]

theorem inLeaf_cons (π : Path) (l : Ty) :
    Th.inLeaf (R.pt (v :: ws)) π l ↔ Th.inLeaf (R.pt [v]) π l := by
  cases l with
  | base b => exact R.prim_cons hv hws π b
  | uintRange n =>
      have hrb : Predicate.allHold (Th.atom (R.pt (v :: ws))) ((rangeBound n).map (·.lift π)) =
          Predicate.allHold (Th.atom (R.pt [v])) ((rangeBound n).map (·.lift π)) := by
        refine R.allHold_cons hv hws fun q hq => ?_
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        refine Predicate.elemOnly_lift π q' ?_
        simp only [rangeBound, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl <;> rfl
      simp only [Theory.inLeaf]
      constructor
      · intro h
        have hp := (R.prim_cons hv hws π .int).mp (Th.below_int h)
        have := (Th.allHold_rangeBound_iff _ (Th.below_int h) n).mpr h
        rw [hrb] at this
        exact (Th.allHold_rangeBound_iff _ hp n).mp this
      · intro h
        have hp := (R.prim_cons hv hws π .int).mpr (Th.below_int h)
        have := (Th.allHold_rangeBound_iff _ (Th.below_int h) n).mpr h
        rw [← hrb] at this
        exact (Th.allHold_rangeBound_iff _ hp n).mp this
  | refined _ _ | dataSource _ | txn | fn _ _ _ _ | tuple _ | openTuple _ | record _
  | variant _ => exact Iff.rfl

theorem inBase_cons (t : Ty) : Th.inBase (R.pt (v :: ws)) t ↔ Th.inBase (R.pt [v]) t :=
  ⟨fun h e he => (R.inLeaf_cons hv hws e.1 e.2).mp (h e he),
    fun h e he => (R.inLeaf_cons hv hws e.1 e.2).mpr (h e he)⟩

/-- A value is in a fragment type under binder values exactly where it is in it alone. -/
theorem inType_cons {T : Ty} (hT : T.TermFragment) :
    (Th.inBase (R.pt (v :: ws)) T ∧
        Predicate.allHold (Th.atom (R.pt (v :: ws))) (T.liftedRefinements []) = true) ↔
      (Th.inBase (R.pt [v]) T ∧
        Predicate.allHold (Th.atom (R.pt [v])) (T.liftedRefinements []) = true) := by
  rw [R.allHold_cons hv hws (hT.lifted_elemOnly [])]
  exact and_congr (R.inBase_cons hv hws T) Iff.rfl

end Theory.ValueReading

/-- A fragment type reads the same in every context: its refinements read no binder. -/
theorem Ty.TermFragment.refinementsIn {T : Ty} (hT : T.TermFragment) (Δ : List Binder) :
    T.refinementsIn Δ = T.liftedRefinements [] := by
  unfold Ty.refinementsIn
  conv => rhs; rw [← List.map_id (T.liftedRefinements [])]
  exact List.map_congr_left fun q hq =>
    Predicate.relocate_of_elemOnly _ q (hT.lifted_elemOnly [] q hq)

/-- The point of a value under a context's values has its binders in the context's entries, where
each value is in its entry's type. -/
theorem Theory.ValueReading.inBinders_values (R : Th.ValueReading) {Γ : List Ty} :
    ∀ {Δ : List Binder} {ws : List Term}, HasTy.Values Th Γ (Binder.boundTypes Δ) ws →
      (∀ (i : Nat) w D, ws[i]? = some w → (Binder.boundTypes Δ)[i]? = some D →
        Th.inBase (R.pt [w]) D ∧
          Predicate.allHold (Th.atom (R.pt [w])) (D.liftedRefinements []) = true) →
      ∀ v, v.IsVal → Th.inBinders (R.pt (v :: ws)) Δ
  | [], _, _, _, _, _ => trivial
  | .alias _ :: Δ, ws, hws, hin, v, hv => Theory.ValueReading.inBinders_values R (Δ := Δ) hws hin v hv
  | .dom _ :: _, [], hws, _, _, _ | .root _ :: _, [], hws, _, _, _ => by
      have := hws.length
      simp [Binder.boundTypes] at this
  | .dom D :: Δ, w :: ws, hws, hin, v, hv
  | .root D :: Δ, w :: ws, hws, hin, v, hv => by
      have hws' : HasTy.Values Th Γ (D :: Binder.boundTypes Δ) (w :: ws) := hws
      have hwv : w.IsVal := hws'.isVal 0 w rfl
      have hwsv : ∀ x ∈ ws, x.IsVal := hws'.tail.all_isVal
      have hvs : ∀ x ∈ w :: ws, x.IsVal := hws'.all_isVal
      have hD : D.TermFragment := hws'.fragment D (by simp)
      unfold Theory.inBinders
      rw [R.binder_pt v (w :: ws) hv hvs]
      refine ⟨?_, Theory.ValueReading.inBinders_values R hws'.tail
        (fun i x X h1 h2 => hin (i + 1) x X (by simpa using h1)
          (by simpa [Binder.boundTypes] using h2)) w hwv⟩
      unfold Theory.inTypeIn
      rw [hD.refinementsIn Δ]
      exact (R.inType_cons hwv hwsv hD).mpr (hin 0 w D rfl rfl)

/-- A value is in the type it is typed at, at its point in a reading, and satisfies the type's whole
lifted description there: `lit` and `refineV` by evaluation, `tuple` position by position, and `sub`
by the relation's semantic part, read at the value's point under the values of the context's
binders. -/
theorem HasTy.value_refinements (R : Th.ValueReading) {Γ : List Ty} {v : Term} {W : Ty}
    (h : HasTy Th Γ v W) : (∀ X ∈ Γ, X.TermFragment) →
    v.IsVal → Th.inBase (R.pt [v]) W ∧
      Predicate.allHold (Th.atom (R.pt [v])) (W.liftedRefinements []) = true := by
  induction h with
  | lit l =>
      intro _ hv
      rw [Lit.ty_eq]
      refine ⟨fun e he => ?_, rfl⟩
      simp only [Ty.leaves, List.mem_singleton] at he
      subst he
      exact (R.prim_lit _ [] hv (by simp) [] l.base).mpr ⟨l, rfl, rfl⟩
  | lam _ _ _ =>
      intro _ _
      refine ⟨fun e he => ?_, rfl⟩
      simp only [Ty.leaves, List.mem_singleton] at he
      subst he
      trivial
  | var _ => intro _ hv; cases hv
  | app _ _ _ _ => intro _ hv; cases hv
  | letE _ _ _ _ => intro _ hv; cases hv
  | @tuple Γ' es Ts hlen helem ih =>
      intro hΓ hv
      have hall : ∀ e ∈ es, e.IsVal := by cases hv with | tuple h => exact h
      have hTs : ∀ T ∈ Ts, T.TermFragment := by
        intro T hT
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hT
        have hjl : j < es.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1
          omega
        exact hasTy_fragment (helem j es[j] T (List.getElem?_eq_getElem hjl) hj) hΓ
      exact (R.tuple_iff hv hlen hTs).mpr fun j e T h1 h2 =>
        ih j e T h1 h2 hΓ (hall e (List.mem_of_getElem? h1))
  | proj _ _ _ => intro _ hv; cases hv
  | variant _ _ _ _ =>
      intro _ _
      refine ⟨fun e he => ?_, rfl⟩
      simp only [Ty.leaves, List.mem_singleton] at he
      subst he
      trivial
  | caseE _ _ _ _ _ _ => intro _ hv; cases hv
  | cast _ _ _ _ _ => intro _ hv; cases hv
  | @refineV Γ' v' T ps _ _ hch _ _ _ ih =>
      intro hΓ hv
      obtain ⟨hbase, hrest⟩ := ih hΓ hv
      refine ⟨by simpa [Theory.inBase, Ty.leaves] using hbase, ?_⟩
      rw [Ty.liftedRefinements_refined_nil, Predicate.allHold_append, hrest, R.allHold_eq hv, hch]
      rfl
  | @sub Γ' e S W' Δ ws hty hsub hfrag hΔ hlen hval hwit ih ihw =>
      intro hΓ hv
      have hws : HasTy.Values Th Γ' (Binder.boundTypes Δ) ws := ⟨hΔ, hlen, hval, hwit⟩
      have hin := R.inBinders_values hws
        (fun i w D h1 h2 => ihw i w D h1 h2 hΓ (hval i w h1)) e hv
      have hSf := hasTy_fragment hty hΓ
      obtain ⟨hb, hr⟩ := (R.inType_cons hv hws.all_isVal hSf).mpr (ih hΓ hv)
      have hW := hsub.2 _ hin hb (by rw [hSf.refinementsIn Δ]; exact hr)
      rw [hfrag.refinementsIn Δ] at hW
      exact (R.inType_cons hv hws.all_isVal hfrag).mp hW

/-- A value crosses a chain into an opaque head edge by edge: each edge relates its type to the peel
of the next, which the theory does not read. -/
theorem HasTy.of_chain_opaque {Γ : List Ty} {v : Term} {U W : Ty} (hty : HasTy Th Γ v U)
    (h : SubChain Th Γ U W) (hW : W.peel.1.opaqueHead = true) :
    U = W ∨ HasTy Th Γ v W.peel.1 := by
  induction h with
  | refl => exact .inl rfl
  | @step V W Δ σ ws _ hVW hWf hws ih =>
      right
      have hWp : W.peel.1.peel.1 = W.peel.1 := by
        rw [Ty.peel_of_not_refined (Ty.peel_fst_not_refined W)]
      have hWnp : W.peel.1.isProduct = false := Ty.isProduct_of_opaqueHead hW
      have hVnp : V.peel.1.isProduct = false := hVW.isProduct_peel ▸ hWnp
      have hedge : StructurallyBelow Th Δ none V.peel.1 W.peel.1 :=
        (hVW.peel hVnp).remode (by rw [hWp]; exact hWnp) none
      have hsub : ∀ X, X.peel.1 = V.peel.1 → Subtyping Th Δ X W.peel.1 := by
        intro X hX
        have hXnp : X.peel.1.isProduct = false := by rw [hX]; exact hVnp
        refine ⟨(StructurallyBelow.peel_iff hXnp (by rw [hWp]; exact hWnp)).mpr ?_,
          Th.within_opaqueHead hW⟩
        rw [hX, hWp]
        exact hedge
      rcases ih (hVW.opaqueHead_src hW) with rfl | hV
      · exact hty.subUnder (hsub U rfl) hWf.peel_fst hws
      · exact hV.subUnder (hsub V.peel.1 (by rw [Ty.peel_of_not_refined
          (Ty.peel_fst_not_refined V)])) hWf.peel_fst hws


/-- **A value is typed at every type its point satisfies**, given its shape: a value typed at `U`,
with `U` chained to a fragment type `T`, is typed at `T` wherever its point is in `T` and satisfies
`T`'s lifted refinements. A leaf is a literal of its base, a range a literal
whose range bound holds (`refineV`, then `sub`), a tuple each component at its position's type, a
refinement layer its base by `refineV`, and every other head is opaque to the theory, so `sub`
crosses the chain edge by edge (`HasTy.of_chain_opaque`). -/
theorem HasTy.of_reading (R : Th.ValueReading) {T : Ty} (hT : T.TermFragment) :
    ∀ {Γ : List Ty} {v : Term} {U : Ty}, (∀ X ∈ Γ, X.TermFragment) → HasTy Th Γ v U → v.IsVal →
      SubChain Th Γ U T →
      Th.inBase (R.pt [v]) T →
      Predicate.allHold (Th.atom (R.pt [v])) (T.liftedRefinements []) = true →
      HasTy Th Γ v T := by
  induction hT with
  | base b =>
      intro Γ v U hΓ _ hv _ hb _
      have hp := hb ([], .base b) (by simp [Ty.leaves])
      obtain ⟨l, hl, hlb⟩ := (R.prim_lit v [] hv (by simp) [] b).mp hp
      rw [Term.eq_lit_of_litAt_nil hl, ← hlb, ← Lit.ty_eq]
      exact .lit _
  | uintRange n =>
      intro Γ v U hΓ _ hv _ hb _
      have hbelow : Th.below (R.pt [v]) [] n := hb ([], .uintRange n) (by simp [Ty.leaves])
      obtain ⟨l, hl, hlb⟩ := (R.prim_lit v [] hv (by simp) [] .int).mp (Th.below_int hbelow)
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
      refine hty.subNil ⟨.refinedL rfl (.chain rfl rfl), fun p _ hp hH => ⟨?_, rfl⟩⟩ (.uintRange n)
      intro e he
      simp only [Ty.leaves, List.mem_singleton] at he
      subst he
      have hpi : Th.prim p [] .int := hp ([], .base .int) (by simp [Ty.leaves])
      rw [Ty.refinementsIn_nil, Ty.liftedRefinements_refined_nil] at hH
      simp only [Ty.liftedRefinements, List.append_nil] at hH
      refine (Th.allHold_rangeBound_iff p hpi n).mp ?_
      simpa [Predicate.lift_nil] using hH
  | dataSource s =>
      intro Γ v U hΓ hty _ hc _ _
      rcases hty.of_chain_opaque hc rfl with rfl | h
      · exact hty
      · exact h
  | txn =>
      intro Γ v U hΓ hty _ hc _ _
      rcases hty.of_chain_opaque hc rfl with rfl | h
      · exact hty
      · exact h
  | fn hd hc =>
      intro Γ v U hΓ hty _ hc _ _
      rcases hty.of_chain_opaque hc rfl with rfl | h
      · exact hty
      · exact h
  | variant htags =>
      intro Γ v U hΓ hty _ hc _ _
      rcases hty.of_chain_opaque hc rfl with rfl | h
      · exact hty
      · exact h
  | @record fs _ _ =>
      intro Γ v U hΓ hty hv hc _ _
      exfalso
      obtain ⟨fs', hS⟩ := hc.record_src (fs := fs) rfl
      exact hty.not_record hv fs' hS
  | @tuple ts hts ih =>
      intro Γ v U hΓ hty hv hc hb hr
      -- The components, each chained to its position's type.
      obtain ⟨Ss, hU, hwidth, hel⟩ := hc.tuple_inv (ts := ts) rfl
      obtain ⟨es, rfl, hlen, hcomp⟩ := hty.canonical_tuple hΓ hv Ss hU
      have hall : ∀ e ∈ es, e.IsVal := by cases hv with | tuple h => exact h
      have hsat := (R.tuple_iff hv (hlen.trans hwidth) hts).mp ⟨hb, hr⟩
      refine .tuple (hlen.trans hwidth) fun i e T h1 h2 => ?_
      have hiS : i < Ss.length := by
        have := (List.getElem?_eq_some_iff.mp h2).1
        omega
      have hSs : Ss[i]? = some Ss[i] := List.getElem?_eq_getElem hiS
      obtain ⟨U', hU', hUS⟩ := hcomp i e Ss[i] h1 hSs
      obtain ⟨hbT, hrT⟩ := hsat i e T h1 h2
      exact ih T (List.mem_of_getElem? h2) hΓ hU' (hall e (List.mem_of_getElem? h1))
        (hUS.trans (hel i Ss[i] T hSs h2)) hbT hrT
  | @refined b ps hps hne hbr hbf ih =>
      intro Γ v U hΓ hty hv hc hb hr
      cases hc with
      | refl => exact hty
      | step hUV hVW _ hws =>
          have hVb := hVW.of_refined_right hbr
          rw [Ty.liftedRefinements_refined_nil, Predicate.allHold_append, Bool.and_eq_true] at hr
          have hbb : Th.inBase (R.pt [v]) b := by simpa [Theory.inBase, Ty.leaves] using hb
          have hvb := ih hΓ hty hv (.step hUV hVb hbf hws) hbb hr.2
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
          exact himp_cod _ hva ha _ (hbody.subst_one (himp_dom _ ha))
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
            he.canonical_tuple hΓ (.tuple hall) Ts (by simp [Ty.peel])
          injection heq with heq
          subst heq
          obtain ⟨U, hU, hUT⟩ := hty i _ T hes hi
          have hsat :=
            (R.tuple_iff (.tuple hall) hlen (by cases hasTy_fragment he hΓ with | tuple ha => exact ha)).mp
              (he.value_refinements R hΓ (.tuple hall))
          obtain ⟨hbT, hrT⟩ := hsat i _ T hes hi
          have hTfrag : T.TermFragment := by
            cases hasTy_fragment he hΓ with | tuple ha => exact ha T (List.mem_of_getElem? hi)
          exact HasTy.of_reading R hTfrag hΓ hU (hall _ (List.mem_of_getElem? hes)) hUT hbT hrT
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
  | sub _ hsub hfrag hΔ hlen hval hwit ih _ =>
      intro e' hs hΓ
      exact .sub (ih _ hs hΓ) hsub hfrag hΔ hlen hval hwit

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
  have hcl := (hty.value_refinements R (by simp) hv).2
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
