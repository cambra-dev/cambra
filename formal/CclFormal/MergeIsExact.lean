import CclFormal.MaterializedMergeIsTheLeastBound

/-!
# Where the merge is exact

`merge_is_least_type` asks the merge to be exact at its root and at every frame it reaches
(`MergeExact`). A negative merge is exact wherever its operands are well-formed (`meetAt`): the meet
keeps the narrower leaf and both refinement sets, unites the fields, and pairs the rows, so a value
of both operands at a path is a value of the meet there.

At a positive merge, atoms and the refinement slots of variants and functions join by `or`, so a
value of the join is one of an operand at the same point (`joinCovers_root`). A product join keeps
the fields both operands carry and each side's rows restricted to them, and a value of the join is
one of a side only where it extends to one (`Extends`). `merge_is_least_type_of_extends` takes that
hypothesis at every positive product merge the merge reaches.

Two sufficient conditions discharge `Extends`, both on faithful rows (`RowsFaithful`), which
`rowsFaithfulCheck` decides a sufficient condition for. Where the join keeps every path of a side,
faithful rows suffice (`merge_is_least_type_of_keeps`). Where it drops paths, a local theory
(`Theory.Local`) suffices if no conjunct reads both a kept and a dropped path and each row's dropped
conjuncts are satisfiable (`merge_is_least_type_of_local`). The free theory is local
(`free_local`).
-/

namespace CclFormal
namespace CompactTy

variable {T : Theory}

/-! ## A type's values at a path -/

/-- `t`, sitting at `π`, holds at `p`: `p` is in each of `t`'s leaves and satisfies its lifted
refinements. `Holds` is the root's. -/
def HoldsAt (T : Theory) (p : T.Point) (π : Path) (t : Ty) : Prop :=
  (∀ e ∈ t.leaves π, T.inLeaf p e.1 e.2) ∧
    Predicate.allHold (T.atom p) (t.liftedRefinements π) = true

theorem holds_iff_holdsAt {p : T.Point} {t : Ty} : Holds T p t ↔ HoldsAt T p [] t := Iff.rfl

/-- A layer of refinements holds where its base does and its refinements, read at `π`, do. -/
theorem holdsAt_attach {p : T.Point} {π : Path} {base : Ty} (hnr : base.isRefined = false)
    (c : Option (List Predicate)) :
    HoldsAt T p π (attachRefinements base c) ↔
      HoldsAt T p π base ∧ Predicate.allHold (readAtPath T p π) (c.getD []) = true := by
  unfold HoldsAt
  rw [leaves_attachRefinements, liftedRefinements_attachRefinements π hnr, Predicate.allHold_append,
    allHold_lifted, Bool.and_eq_true]
  constructor
  · rintro ⟨hl, hc, hr⟩
    exact ⟨⟨hl, hr⟩, hc⟩
  · rintro ⟨⟨hl, hr⟩, hc⟩
    exact ⟨hl, hc, hr⟩

/-- A product holds where each of its fields holds, each at its own path. -/
theorem holdsAt_product {p : T.Point} {π : Path} {base : Ty}
    (hk : (productKind base).isSome = true)
    (hnd : ∀ gs : List (String × Ty), base = .record gs → (gs.map (·.1)).Nodup) :
    HoldsAt T p π base ↔ ∀ k t, productAt base k = some t → HoldsAt T p (π ++ [k]) t := by
  cases base with
  | tuple ts | openTuple ts =>
    simp only [HoldsAt, Ty.leaves, Ty.liftedRefinements, Predicate.allHold_iff]
    constructor
    · rintro ⟨hl, hr⟩ k t hkt
      cases k with
      | name n => cases hkt
      | idx i =>
        refine ⟨fun e he => hl e (Ty.mem_leavesSeq.mpr ⟨i, t, hkt, by simpa using he⟩),
          fun q hq => hr q (Ty.mem_liftedRefinementsSeq.mpr ⟨i, t, hkt, by simpa using hq⟩)⟩
    · intro h
      refine ⟨fun e he => ?_, fun q hq => ?_⟩
      · obtain ⟨j, t, hj, he⟩ := Ty.mem_leavesSeq.mp he
        exact (h (.idx j) t hj).1 e (by simpa using he)
      · obtain ⟨j, t, hj, hq⟩ := Ty.mem_liftedRefinementsSeq.mp hq
        exact (h (.idx j) t hj).2 q (by simpa using hq)
  | record fs =>
    have hn := hnd fs rfl
    simp only [HoldsAt, Ty.leaves, Ty.liftedRefinements, Predicate.allHold_iff]
    constructor
    · rintro ⟨hl, hr⟩ k t hkt
      cases k with
      | idx i => cases hkt
      | name n =>
        have hmem := mem_of_lookup (show fs.lookup n = some t from hkt)
        exact ⟨fun e he => hl e (Ty.mem_leavesFields.mpr ⟨n, t, hmem, he⟩),
          fun q hq => hr q (Ty.mem_liftedRefinementsFields.mpr ⟨n, t, hmem, hq⟩)⟩
    · intro h
      have hlk : ∀ n t, (n, t) ∈ fs → productAt (.record fs) (.name n) = some t := by
        intro n t hmem
        show fs.lookup n = some t
        rw [← lookupBy_eq_lookup]
        exact lookupBy_of_mem_nodup hn hmem
      refine ⟨fun e he => ?_, fun q hq => ?_⟩
      · obtain ⟨n, t, hmem, he⟩ := Ty.mem_leavesFields.mp he
        exact (h (.name n) t (hlk n t hmem)).1 e he
      · obtain ⟨n, t, hmem, hq⟩ := Ty.mem_liftedRefinementsFields.mp hq
        exact (h (.name n) t (hlk n t hmem)).2 q hq
  | _ => simp [productKind] at hk

/-! ## A materialized product's tree is its record slot's

`coalesce` presents each key of the record slot as a position or field carrying the payload's
materialization, and every other shape is a leaf, so the materialized type has exactly the compact
position's paths. -/

theorem Ty.hasPath_cons_productAt {base : Ty} (hnr : base.isRefined = false) (k : FieldKey)
    (σ : Path) :
    base.hasPath (k :: σ) = match productAt base k with
      | some t => t.hasPath σ
      | none => false := by
  cases base with
  | tuple ts =>
    cases k with
    | idx i => rw [Ty.hasPath_tuple]; rfl
    | name n => simp [Ty.hasPath, productAt]
  | openTuple ts =>
    cases k with
    | idx i => rw [Ty.hasPath_openTuple]; rfl
    | name n => simp [Ty.hasPath, productAt]
  | record fs =>
    cases k with
    | idx i => simp [Ty.hasPath, productAt]
    | name n => rw [Ty.hasPath_record, lookupBy_eq_lookup]; rfl
  | refined b ps => simp [Ty.isRefined] at hnr
  | _ => simp [Ty.hasPath, productAt]

theorem hasPath_attachRefinements (t : Ty) (c : Option (List Predicate)) :
    (attachRefinements t c).hasPath = t.hasPath := by
  funext σ
  rcases c with _ | _ | ⟨q, qs⟩
  · rfl
  · rfl
  · cases t <;> simp [attachRefinements, Ty.hasPath_refined]

theorem coalesce_hasPath : ∀ (n : Nat) (pol : Bool) (t : CompactTy) (ty : Ty), depth t < n →
    wellFormed t = true → coalesce pol t = .ok (some ty) → ty.hasPath = t.hasPath := by
  intro n
  induction n with
  | zero => intro _ _ _ h; exact absurd h (by omega)
  | succ n ih =>
    intro pol t ty hd hwt hct
    obtain ⟨as, r, v, f, c, wd⟩ := t
    funext σ
    rcases σ with _ | ⟨k, σ⟩
    · rw [Ty.hasPath_nil, hasPath_nil]
    rcases coalesce_shape pol hct with ⟨hane, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨m, L⟩, rfl⟩, rfl, rfl⟩
        | ⟨rfl, rfl, ⟨m, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨g, rfl⟩⟩
    · obtain ⟨s, hs, rfl, hnr, -⟩ := coalesce_atoms_ok pol hct
      obtain ⟨⟨α, -, rfl⟩, -⟩ := atomShapes_singleton hs
      rw [hasPath_attachRefinements, hasPath_cons_none]
      cases α <;> simp [atomTy, Ty.hasPath]
    · obtain ⟨-, hnd, -⟩ := wellFormed_record_parts hwt
      obtain ⟨base, rfl, hnr, -, -, hfw, hbw, -, -⟩ := coalesce_record_view pol hnd hct
      rw [hasPath_attachRefinements, withRows, hasPath_attachRefinements,
        Ty.hasPath_cons_productAt hnr, hasPath_record, mapHasPath_cons]
      rcases hpk : productAt base k with _ | t
      · rcases hl : m.lookup k with _ | w
        · rfl
        · obtain ⟨t, ht, -⟩ := hfw k w hl
          rw [hpk] at ht
          cases ht
      · obtain ⟨w, hl, hcw⟩ := hbw k t hpk
        rw [hl]
        dsimp only
        have hwk := (wellFormed_record_parts hwt).1
        have hww := wfKeys_iff.mp hwk k (mem_keys_of_lookup hl) w hl
        have hdw := depth_recordPayload_lt (wd := wd) (a := []) (L := L) (v := none) (f := none)
          (c := c) (mem_of_lookup hl)
        rw [ih pol w t (by simp only at hdw; omega) hww hcw]
    · obtain ⟨-, hnd⟩ := wellFormed_variant_parts hwt
      obtain ⟨base, rfl, hnr, hvar, -⟩ := coalesce_variant_view pol hnd hct
      rw [hasPath_attachRefinements, hasPath_cons_none]
      obtain ⟨tags, rfl⟩ := isVariant_ex hvar
      simp [Ty.hasPath]
    · obtain ⟨kf, d, cod⟩ := g
      have hk := (wellFormed_fn_parts hwt).1
      rw [hasPath_cons_none]
      cases kf with
      | data =>
        obtain ⟨-, -, -, -, rfl⟩ := coalesce_fun_data_ok pol hct
        rw [hasPath_attachRefinements]; simp [Ty.hasPath]
      | compute =>
        obtain ⟨-, -, -, -, rfl⟩ := coalesce_fun_compute_ok pol hct
        rw [hasPath_attachRefinements]; simp [Ty.hasPath]
      | unknown =>
        obtain ⟨-, -, -, -, rfl⟩ := coalesce_fun_unknown_ok pol hct
        rw [hasPath_attachRefinements]; simp [Ty.hasPath]
      | conflict => exact absurd rfl hk

/-! ## Atoms

A positive merge keeps the widest leaf and joins the refinement sets over it, keeping a narrower
leaf's set under that leaf's bound (`widenSlot`), so a value of the join at a path is a value of one
operand there. A negative merge keeps the narrowest leaf and both sets. -/

theorem holdsAt_atomTy {p : T.Point} {π : Path} (α : Atom) :
    HoldsAt T p π (atomTy α) ↔ T.inLeaf p π (atomTy α) := by
  cases α <;> simp [HoldsAt, atomTy, Ty.leaves, Ty.liftedRefinements, Predicate.allHold]

/-- At a positive merge, a point of the kept leaf where the merge keeps a narrower leaf's
refinements is a point of that leaf: the merge keeps them under the narrower leaf's own bound. -/
theorem inLeaf_of_keptBy {α β : Atom} {p : T.Point} {π : Path}
    (hrel : LeafLe (atomTy α) (atomTy β)) (hx : T.inLeaf p π (atomTy β))
    (hk : keptBy (readAtPath T p π) true α.chainRank β.chainRank = true) :
    T.inLeaf p π (atomTy α) := by
  rcases hrel with h | h
  · rw [h]; exact hx
  have hbound : ∀ n, T.prim p π .int →
      Predicate.allHold (readAtPath T p π) (rangeBound n) = true → T.below p π n := by
    intro n hi hb
    rw [← allHold_lifted] at hb
    exact (T.allHold_rangeBound_iff p hi n).mp hb
  rcases α with (b | n | s | _) <;> rcases β with (b' | n' | s' | _) <;>
    (try cases b) <;> (try cases b') <;>
    simp [atomTy, intChainLe] at h
  · exact hx
  · simp only [Atom.chainRank, keptBy, ChainRank.keepsBy, ChainRank.lt, Bool.not_true,
      Bool.false_or, rankBound] at hk
    exact hbound n hx hk
  · simp only [Atom.chainRank, keptBy, ChainRank.keepsBy, ChainRank.lt, rankBound] at hk
    by_cases hlt : n < n'
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_or] at hk
      exact hbound n hx.1 hk
    · obtain rfl : n = n' := by omega
      exact hx

/-- A positive merge of atoms: a value of the join at `π` is a value of an operand there. -/
theorem joinAt_atoms {as bs : List Atom} {P Q : List Predicate} {ta tb tm : Ty}
    (hane : as ≠ []) (hbne : bs ≠ [])
    (ha : coalesce true (.mk as none none none (some P) wda) = .ok (some ta))
    (hb : coalesce true (.mk bs none none none (some Q) wdb) = .ok (some tb))
    (hm : coalesce true (merge true (.mk as none none none (some P) wda)
      (.mk bs none none none (some Q) wdb)) = .ok (some tm))
    {x : T.Point} {π : Path} (h : HoldsAt T x π tm) : HoldsAt T x π ta ∨ HoldsAt T x π tb := by
  obtain ⟨sa, hea, rfl, hnra, -⟩ := coalesce_atoms_ok true ha
  obtain ⟨sb, heb, rfl, hnrb, -⟩ := coalesce_atoms_ok true hb
  rw [merge_atoms_slot (has := hane) (hbs := hbne)] at hm
  obtain ⟨sm, hem, rfl, hnrm, -⟩ := coalesce_atoms_ok true hm
  have hsm := merged_atom true hea heb hem
  obtain ⟨M, hMeq⟩ := mergeSlot_shaped true (widestRank as) (widestRank bs) P Q
  have hread := slotRead_mergeSlot (readAtPath T x π) true true (widestRank as) (some P) true
    (widestRank bs) (some Q)
  rw [hMeq] at h hread
  simp only [slotRead, contributed_shaped, Option.map_some, mergeTruth, Option.some.injEq,
    ↓reduceIte] at hread
  obtain ⟨⟨α, hα, rfl⟩, htopa⟩ := atomShapes_singleton hea
  obtain ⟨⟨β, hβ, rfl⟩, htopb⟩ := atomShapes_singleton heb
  obtain ⟨-, htopm⟩ := atomShapes_singleton hem
  simp only [↓reduceIte] at htopa htopb htopm
  rw [widestRank_of_top hα htopa, widestRank_of_top hβ htopb] at hread
  rw [holdsAt_attach hnrm, Option.getD_some] at h
  rw [holdsAt_attach hnra, Option.getD_some, holdsAt_atomTy]
  rw [holdsAt_attach hnrb, Option.getD_some, holdsAt_atomTy]
  obtain ⟨hx, hM⟩ := h
  rw [hread, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hM
  rcases hsm with hsm | hsm
  · rw [← hsm, holdsAt_atomTy] at hx
    rw [← hsm] at htopm
    rcases hM with hM | hM
    · exact .inl ⟨hx, hM.1⟩
    · exact .inr ⟨inLeaf_of_keptBy (htopm β (List.mem_append_right _ hβ)) hx hM.2, hM.1⟩
  · rw [← hsm, holdsAt_atomTy] at hx
    rw [← hsm] at htopm
    rcases hM with hM | hM
    · exact .inl ⟨inLeaf_of_keptBy (htopm α (List.mem_append_left _ hα)) hx hM.2, hM.1⟩
    · exact .inr ⟨hx, hM.1⟩

/-- A negative merge of atoms: a value of both operands at `π` is a value of the meet there. -/
theorem meetAt_atoms {as bs : List Atom} {P Q : List Predicate} {ta tb tm : Ty}
    (hane : as ≠ []) (hbne : bs ≠ [])
    (ha : coalesce false (.mk as none none none (some P) wda) = .ok (some ta))
    (hb : coalesce false (.mk bs none none none (some Q) wdb) = .ok (some tb))
    (hm : coalesce false (merge false (.mk as none none none (some P) wda)
      (.mk bs none none none (some Q) wdb)) = .ok (some tm))
    {x : T.Point} {π : Path} (h1 : HoldsAt T x π ta) (h2 : HoldsAt T x π tb) :
    HoldsAt T x π tm := by
  obtain ⟨sa, hea, rfl, hnra, -⟩ := coalesce_atoms_ok false ha
  obtain ⟨sb, heb, rfl, hnrb, -⟩ := coalesce_atoms_ok false hb
  rw [merge_atoms_slot (has := hane) (hbs := hbne)] at hm
  obtain ⟨sm, hem, rfl, hnrm, -⟩ := coalesce_atoms_ok false hm
  have hsm := merged_atom false hea heb hem
  obtain ⟨M, hMeq⟩ := mergeSlot_shaped false (widestRank as) (widestRank bs) P Q
  have hread := slotRead_mergeSlot (readAtPath T x π) false true (widestRank as) (some P) true
    (widestRank bs) (some Q)
  rw [hMeq] at hread ⊢
  simp only [slotRead, contributed_shaped, Option.map_some, mergeTruth, Option.some.injEq,
    keptBy_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hread
  rw [holdsAt_attach hnra, Option.getD_some] at h1
  rw [holdsAt_attach hnrb, Option.getD_some] at h2
  rw [holdsAt_attach hnrm, Option.getD_some, hread, Bool.and_eq_true]
  rcases hsm with rfl | rfl
  · exact ⟨h1.1, h1.2, h2.2⟩
  · exact ⟨h2.1, h1.2, h2.2⟩

/-! ## A shape's own refinements

A variant's and a function's values are read at the root only through their refinement slots, and
the merge combines two present slots by `or` at a positive position and by `and` at a negative one
(`mergeRefinements`). -/

theorem allHold_mergeRefinements (v : Predicate → Bool) (pol : Bool) (P Q : List Predicate) :
    Predicate.allHold v ((mergeRefinements pol (some P) (some Q)).getD []) =
      if pol then Predicate.allHold v P || Predicate.allHold v Q
      else Predicate.allHold v P && Predicate.allHold v Q := by
  simp [mergeRefinements, allHold_mergeSets]

/-! ## Leaves the theory reads only through their slots -/

theorem holdsAt_variant (x : T.Point) (π : Path) (tags : List (FieldKey × Ty)) :
    HoldsAt T x π (.variant tags) := by
  simp [HoldsAt, Ty.leaves, Ty.liftedRefinements, Theory.inLeaf, Predicate.allHold]

theorem holdsAt_fn (x : T.Point) (π : Path) (n : Option String) (k : FunKind) (d e : Ty) :
    HoldsAt T x π (.fn n k d e) := by
  simp [HoldsAt, Ty.leaves, Ty.liftedRefinements, Theory.inLeaf, Predicate.allHold]

/-- A function position materializes to a function carrying its refinement slot. -/
theorem coalesce_fn_view (pol : Bool) {g : KindMerge × CompactTy × CompactTy}
    {c : Option (List Predicate)} {ty : Ty}
    (h : coalesce pol (.mk [] none none (some g) c wd) = .ok (some ty)) :
    ∃ n k d e, ty = attachRefinements (.fn n k d e) c := by
  obtain ⟨kf, d, cod⟩ := g
  cases kf with
  | data =>
    obtain ⟨dt, ct, -, -, rfl⟩ := coalesce_fun_data_ok pol h
    exact ⟨_, _, _, _, rfl⟩
  | compute =>
    obtain ⟨dt, ct, -, -, rfl⟩ := coalesce_fun_compute_ok pol h
    exact ⟨_, _, _, _, rfl⟩
  | unknown =>
    obtain ⟨dt, ct, -, -, rfl⟩ := coalesce_fun_unknown_ok pol h
    exact ⟨_, _, _, _, rfl⟩
  | conflict => exact (coalesce_fun_conflict pol h).elim

/-! ## Rows read at a path -/

/-- Rows reading only kept paths read alike under the restriction to them. -/
theorem rowsHold_keepingAt_of_readsOnly {keep : Path → Bool} {v : Predicate → Bool}
    {L : List (List Predicate)} (h : ∀ r ∈ L, ∀ q ∈ r, q.readsOnly keep = true) :
    rowsHold (keepingAt keep v) L = rowsHold v L := by
  have hq : ∀ r ∈ L, ∀ q ∈ r, q.holds (keepingAt keep v) = q.holds v := fun r hr q hq' =>
    Predicate.holds_congr_readsOnly (fun a ha => by simp [keepingAt, ha]) q (h r hr q hq')
  apply Bool.eq_iff_iff.mpr
  simp only [rowsHold_iff, Predicate.allHold_iff]
  constructor
  · rintro ⟨r, hr, hall⟩
    exact ⟨r, hr, fun q hq' => by rw [← hq r hr q hq']; exact hall q hq'⟩
  · rintro ⟨r, hr, hall⟩
    exact ⟨r, hr, fun q hq' => by rw [hq r hr q hq']; exact hall q hq'⟩


/-- A materialized product's bare type has its record slot's paths. -/
theorem product_tree {pol : Bool} {m : List (FieldKey × CompactTy)} {L : List (List Predicate)}
    {c : Option (List Predicate)} {B : Ty}
    (hw : wellFormed (.mk [] (some (m, L)) none none c wd) = true)
    (h : coalesce pol (.mk [] (some (m, L)) none none c wd)
      = .ok (some (attachRefinements (withRows L B) c))) :
    B.hasPath = mapHasPath m := by
  have := coalesce_hasPath (depth (CompactTy.mk [] (some (m, L)) none none c wd) + 1) pol _ _
    (by omega) hw h
  rwa [hasPath_attachRefinements, withRows, hasPath_attachRefinements, hasPath_record] at this

theorem productKind_isSome_of_keys {B : Ty} {m : List (FieldKey × CompactTy)} (hne : m ≠ [])
    (hk : ∀ k ∈ m.map Prod.fst, productKind B = some (keyKind k)) :
    (productKind B).isSome = true := by
  obtain ⟨k, hk'⟩ := exists_mem_keys hne
  rw [hk k hk']
  rfl

/-- A product's value at `π` satisfies its rows read at `π`: they hold under the product's own
description, which the value satisfies, and they read only the product's paths. -/
theorem rowsHold_of_holdsAt {m : List (FieldKey × CompactTy)} {L : List (List Predicate)}
    {B : Ty} {x : T.Point} {π : Path} (hL : L ≠ [])
    (hreads : ∀ r ∈ L, ∀ q ∈ r, q.readsOnly (mapHasPath m) = true)
    (htree : B.hasPath = mapHasPath m)
    (hB : HoldsAt T x π B)
    (hR : Predicate.allHold (readAtPath T x π)
      (rowsRefinements B.hasPath (B.liftedRefinements [] ++ B.leafBounds) L) = true) :
    rowsHold (readAtPath T x π) L = true := by
  have hF :
      Predicate.allHold (readAtPath T x π) (B.liftedRefinements [] ++ B.leafBounds) = true := by
    have hlift := Ty.liftedRefinements_append π [] B
    rw [List.append_nil] at hlift
    rw [Predicate.allHold_append, ← allHold_lifted, ← hlift, hB.2, allHold_leafBounds hB.1]
    rfl
  have h := rowsHold_of_rowsRefinements hL hF hR
  rwa [htree, rowsHold_keepingAt_of_readsOnly hreads] at h

/-- **A negative merge is exact.** A value of both operands at `π` is a value of their meet there:
the meet keeps the narrower leaf and both refinement sets, unites the fields, and pairs the rows,
each side's rows restricted to paths it has. -/
theorem meetAt : ∀ (n : Nat) (a b : CompactTy), depth a + depth b < n →
    wellFormed a = true → wellFormed b = true →
    ∀ {ta tb tm : Ty}, coalesce false a = .ok (some ta) → coalesce false b = .ok (some tb) →
    coalesce false (merge false a b) = .ok (some tm) →
    ∀ (x : T.Point) (π : Path), HoldsAt T x π ta → HoldsAt T x π tb → HoldsAt T x π tm := by
  intro n
  induction n with
  | zero => intro _ _ h; exact absurd h (by omega)
  | succ n ih =>
    intro a b hd hwa hwb ta tb tm ha hb hm x π h1 h2
    obtain ⟨as, ra, va, fa, ca, wda⟩ := a
    obtain ⟨bs, rb, vb, fb, cb, wdb⟩ := b
    rcases coalesce_shape false ha with ⟨hane, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨ma, La⟩, rfl⟩, rfl, rfl⟩
        | ⟨rfl, rfl, ⟨ma, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨ga, rfl⟩⟩ <;>
      rcases coalesce_shape false hb with ⟨hbne, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨mb, Lb⟩, rfl⟩, rfl, rfl⟩
        | ⟨rfl, rfl, ⟨mb, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨gb, rfl⟩⟩
    -- atoms / atoms
    · obtain ⟨P, rfl⟩ := wellFormed_refs hwa (Or.inl hane)
      obtain ⟨Q, rfl⟩ := wellFormed_refs hwb (Or.inl hbne)
      exact meetAt_atoms hane hbne ha hb hm h1 h2
    · exact absurd (merge_shape_agrees false hm) (by simp_all)
    · exact absurd (merge_shape_agrees false hm) (by simp_all)
    · exact absurd (merge_shape_agrees false hm) (by simp_all)
    · exact absurd (merge_shape_agrees false hm) (by simp_all)
    -- record / record
    · obtain ⟨hwka, hnda, hLa, hra⟩ := wellFormed_record_parts hwa
      obtain ⟨hwkb, hndb, hLb, hrb⟩ := wellFormed_record_parts hwb
      obtain ⟨P, rfl⟩ := wellFormed_refs hwa (Or.inr (Or.inl (by simp)))
      obtain ⟨Q, rfl⟩ := wellFormed_refs hwb (Or.inr (Or.inl (by simp)))
      obtain ⟨Ba, rfl, hnra, hnea, hkia, hfwa, -, hnpa, -⟩ := coalesce_record_view false hnda ha
      obtain ⟨Bb, rfl, hnrb, hneb, hkib, hfwb, -, hnpb, -⟩ := coalesce_record_view false hndb hb
      have htreea := product_tree hwa ha
      have htreeb := product_tree hwb hb
      rw [merge_record_slot, show (if false then intersectMap false ma mb
          else unionMapGo false ma mb ++ mb.filter (fun kw => (ma.lookup kw.1).isNone))
          = mergeKeyed false false ma mb from rfl] at hm
      have hndM : nodupKeys ((mergeKeyed false false ma mb).map Prod.fst) = true :=
        nodupKeys_unionMap hnda hndb
      obtain ⟨Bm, rfl, hnrm, hnem, hkim, -, hbwm, hnpm, -⟩ := coalesce_record_view false hndM hm
      rw [withRows, attachRefinements_attachRefinements hnra, holdsAt_attach hnra,
        Option.getD_some, Predicate.allHold_append, Bool.and_eq_true] at h1
      rw [withRows, attachRefinements_attachRefinements hnrb, holdsAt_attach hnrb,
        Option.getD_some, Predicate.allHold_append, Bool.and_eq_true] at h2
      rw [withRows, attachRefinements_attachRefinements hnrm, holdsAt_attach hnrm,
        Option.getD_some, Predicate.allHold_append, Bool.and_eq_true]
      have hpa := (holdsAt_product (productKind_isSome_of_keys hnea hkia) hnpa).mp h1.1
      have hpb := (holdsAt_product (productKind_isSome_of_keys hneb hkib) hnpb).mp h2.1
      refine ⟨(holdsAt_product (productKind_isSome_of_keys hnem hkim) hnpm).mpr
        fun k t hkt => ?_, ?_, ?_⟩
      · -- A field both operands carry is their payloads' meet; one only one carries is its own.
        obtain ⟨w, hw, hcw⟩ := hbwm k t hkt
        rw [mergeKeyed_lookup] at hw
        rcases hv : ma.lookup k with _ | v <;> rcases hv' : mb.lookup k with _ | v' <;>
          rw [hv, hv'] at hw
        · cases hw
        · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at hw
          subst hw
          obtain ⟨tv, htv, hcv⟩ := hfwb k v' hv'
          rw [hcv] at hcw
          cases hcw
          exact hpb k _ htv
        · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at hw
          subst hw
          obtain ⟨tv, htv, hcv⟩ := hfwa k v hv
          rw [hcv] at hcw
          cases hcw
          exact hpa k _ htv
        · simp only [Option.some.injEq] at hw
          subst hw
          obtain ⟨tv, htv, hcv⟩ := hfwa k v hv
          obtain ⟨tv', htv', hcv'⟩ := hfwb k v' hv'
          have hsv := depth_recordPayload_lt (wd := wda) (a := []) (L := La) (v := none) (f := none)
            (c := some P) (mem_of_lookup hv)
          have hsv' := depth_recordPayload_lt (wd := wdb) (a := []) (L := Lb) (v := none)
            (f := none) (c := some Q) (mem_of_lookup hv')
          exact ih v v' (by simp only at hsv hsv'; omega)
            (wfKeys_iff.mp hwka k (mem_keys_of_lookup hv) v hv)
            (wfKeys_iff.mp hwkb k (mem_keys_of_lookup hv') v' hv') hcv hcv' hcw x (π ++ [k])
            (hpa k tv htv) (hpb k tv' htv')
      · -- The paired rows hold where both sides' rows do, restriction only forgetting.
        refine rowsRefinements_of_rowsHold (rowsHold_mono (keepingAt_ge _ _) ?_)
        simp only [mergeRows, Bool.false_eq_true, if_false, rowsHold_conjProd, Bool.and_eq_true]
        exact ⟨rowsHold_restrictRows_of_rowsHold
            (rowsHold_of_holdsAt hLa hra htreea h1.1 h1.2.1),
          rowsHold_restrictRows_of_rowsHold (rowsHold_of_holdsAt hLb hrb htreeb h2.1 h2.2.1)⟩
      · rw [allHold_mergeRefinements]
        simp only [Bool.false_eq_true, if_false, Bool.and_eq_true]
        exact ⟨h1.2.2, h2.2.2⟩
    · exact absurd (merge_shape_agrees false hm) (by simp_all)
    · exact absurd (merge_shape_agrees false hm) (by simp_all)
    · exact absurd (merge_shape_agrees false hm) (by simp_all)
    · exact absurd (merge_shape_agrees false hm) (by simp_all)
    -- variant / variant
    · obtain ⟨P, rfl⟩ := wellFormed_refs hwa (Or.inr (Or.inr (Or.inl (by simp))))
      obtain ⟨Q, rfl⟩ := wellFormed_refs hwb (Or.inr (Or.inr (Or.inl (by simp))))
      obtain ⟨-, hnda⟩ := wellFormed_variant_parts hwa
      obtain ⟨-, hndb⟩ := wellFormed_variant_parts hwb
      obtain ⟨Ba, rfl, hnra, -⟩ := coalesce_variant_view false hnda ha
      obtain ⟨Bb, rfl, hnrb, -⟩ := coalesce_variant_view false hndb hb
      rw [merge_variant_slot] at hm
      simp only [Bool.false_eq_true, ↓reduceIte] at hm
      obtain ⟨Bm, rfl, hnrm, hvm, -⟩ := coalesce_variant_view false (nodupKeys_intersectMap hnda) hm
      rw [holdsAt_attach hnra, Option.getD_some] at h1
      rw [holdsAt_attach hnrb, Option.getD_some] at h2
      obtain ⟨tags, rfl⟩ := isVariant_ex hvm
      rw [holdsAt_attach hnrm, allHold_mergeRefinements]
      simp only [Bool.false_eq_true, if_false, Bool.and_eq_true]
      exact ⟨holdsAt_variant x π tags, h1.2, h2.2⟩
    · exact absurd (merge_shape_agrees false hm) (by simp_all)
    · exact absurd (merge_shape_agrees false hm) (by simp_all)
    · exact absurd (merge_shape_agrees false hm) (by simp_all)
    · exact absurd (merge_shape_agrees false hm) (by simp_all)
    -- function / function
    · obtain ⟨P, rfl⟩ := wellFormed_refs hwa (Or.inr (Or.inr (Or.inr (by simp))))
      obtain ⟨Q, rfl⟩ := wellFormed_refs hwb (Or.inr (Or.inr (Or.inr (by simp))))
      obtain ⟨n1, k1, d1, e1, rfl⟩ := coalesce_fn_view false ha
      obtain ⟨n2, k2, d2, e2, rfl⟩ := coalesce_fn_view false hb
      rw [merge_fn_slot] at hm
      obtain ⟨nm, km, dm, em, rfl⟩ := coalesce_fn_view false hm
      rw [holdsAt_attach rfl, Option.getD_some] at h1 h2
      rw [holdsAt_attach rfl, allHold_mergeRefinements]
      simp only [Bool.false_eq_true, if_false, Bool.and_eq_true]
      exact ⟨holdsAt_fn x π _ _ _ _, h1.2, h2.2⟩


/-! ## Where a positive merge is exact

A positive merge keeps the fields both products carry and each side's rows restricted to them. A
value of the join satisfying one side's restricted rows is a value of that side once the fields the
join drops are given values the side allows, which a theory need not offer (`docs/chl-spec.md`,
"Dropping a field drops what reads it"). `Extends` states it of one side. Atoms and the refinement
slots of variants and functions join by `or`, so there a value of the join is one of an operand at
the same point. -/

/-- Every value of the join `tm` that satisfies the side's rows `L`, each atom reading a path `tm`
lacks counted as true, reads at `tm`'s paths as a value of the side `t`. -/
def Extends (T : Theory) (tm t : Ty) (L : List (List Predicate)) : Prop :=
  ∀ p, Holds T p tm → rowsHold (keepingAt tm.hasPath (T.atom p)) L = true →
    ∃ p', AgreeOn T tm.hasPath p p' ∧ Holds T p' t

theorem readAtPath_nil (p : T.Point) : readAtPath T p [] = T.atom p := by
  funext q
  simp only [readAtPath, Predicate.lift_nil]

theorem AgreeOn.refl (keep : Path → Bool) (p : T.Point) : AgreeOn T keep p p :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ => Iff.rfl, rfl⟩⟩

/-- Rows reading only `own`'s paths read alike restricted to `own ∧ keep` and to `keep`. -/
theorem rowsHold_keepingAt_and {own keep : Path → Bool} {v : Predicate → Bool}
    {L : List (List Predicate)} (h : ∀ r ∈ L, ∀ q ∈ r, q.readsOnly own = true) :
    rowsHold (keepingAt (fun π => own π && keep π) v) L = rowsHold (keepingAt keep v) L := by
  rw [← rowsHold_restrictRows_iff, ← rowsHold_restrictRows_iff]
  congr 1
  apply restrictRows_congr
  intro r hr q hq π hπ
  have hown : own π = true := by
    have h' := h r hr q hq
    simp only [Predicate.readsOnly, List.all_eq_true] at h'
    exact h' π hπ
  simp [hown]

/-- At a positive merge of two products, a value of the join satisfies one side's rows, read at
the join's paths, so it is covered where that side extends. -/
theorem joinCovers_record {ma mb : List (FieldKey × CompactTy)} {La Lb : List (List Predicate)}
    {P Q : List Predicate} {ta tb tm : Ty}
    (hwa : wellFormed (.mk [] (some (ma, La)) none none (some P) wda) = true)
    (hwb : wellFormed (.mk [] (some (mb, Lb)) none none (some Q) wdb) = true)
    (ha : coalesce true (.mk [] (some (ma, La)) none none (some P) wda) = .ok (some ta))
    (hb : coalesce true (.mk [] (some (mb, Lb)) none none (some Q) wdb) = .ok (some tb))
    (hm : coalesce true (merge true (.mk [] (some (ma, La)) none none (some P) wda)
      (.mk [] (some (mb, Lb)) none none (some Q) wdb)) = .ok (some tm))
    (hea : Extends T tm ta La) (heb : Extends T tm tb Lb) : JoinCovers T tm ta tb := by
  have hwm := wellFormed_merge _ true _ _ (Nat.lt_succ_self _) hwa hwb ta tb tm ha hb hm
  have hra := (wellFormed_record_parts hwa).2.2.2
  have hrb := (wellFormed_record_parts hwb).2.2.2
  rw [merge_record_slot] at hm hwm
  simp only [↓reduceIte] at hm hwm
  obtain ⟨-, hndM, hLm, hrm⟩ := wellFormed_record_parts hwm
  obtain ⟨Bm, rfl, hnrm, -⟩ := coalesce_record_view true hndM hm
  have htree := product_tree hwm hm
  have hpath : (attachRefinements (withRows (mergeRows true
      (fun π => mapHasPath ma π && mapHasPath (intersectMap true ma mb) π)
      (fun π => mapHasPath mb π && mapHasPath (intersectMap true ma mb) π) La Lb) Bm)
      (mergeRefinements true (some P) (some Q))).hasPath =
        mapHasPath (intersectMap true ma mb) := by
    rw [hasPath_attachRefinements, withRows, hasPath_attachRefinements, htree]
  intro x hx
  have hx0 := hx
  rw [holds_iff_holdsAt, withRows, attachRefinements_attachRefinements hnrm, holdsAt_attach hnrm,
    Option.getD_some, Predicate.allHold_append, Bool.and_eq_true] at hx
  have hrows := rowsHold_of_holdsAt hLm hrm htree hx.1 hx.2.1
  rw [readAtPath_nil, rowsHold_mergeRows] at hrows
  simp only [↓reduceIte, Bool.or_eq_true] at hrows
  rcases hrows with h | h
  · rw [rowsHold_keepingAt_and (keep := mapHasPath (intersectMap true ma mb)) hra, ← hpath] at h
    obtain ⟨p', hag, hp'⟩ := hea x hx0 h
    exact ⟨p', hag, .inl hp'⟩
  · rw [rowsHold_keepingAt_and (keep := mapHasPath (intersectMap true ma mb)) hrb, ← hpath] at h
    obtain ⟨p', hag, hp'⟩ := heb x hx0 h
    exact ⟨p', hag, .inr hp'⟩

/-- Option 1's hypothesis at a merge's root: at a positive merge of two products, each side
extends (`Extends`) from the join through its own rows. -/
def RootExtends (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  match a, b with
  | .mk _ (some (_, La)) _ _ _ _, .mk _ (some (_, Lb)) _ _ _ _ =>
    pol = true → ∀ ta tb tm, coalesce true a = .ok (some ta) → coalesce true b = .ok (some tb) →
      coalesce true (merge true a b) = .ok (some tm) → Extends T tm ta La ∧ Extends T tm tb Lb
  | _, _ => True

/-- A positive merge is exact at its root where its products extend. -/
theorem joinCovers_root {a b : CompactTy} (hwa : wellFormed a = true) (hwb : wellFormed b = true)
    (hext : RootExtends T true a b) {ta tb tm : Ty}
    (ha : coalesce true a = .ok (some ta)) (hb : coalesce true b = .ok (some tb))
    (hm : coalesce true (merge true a b) = .ok (some tm)) : JoinCovers T tm ta tb := by
  obtain ⟨as, ra, va, fa, ca, wda⟩ := a
  obtain ⟨bs, rb, vb, fb, cb, wdb⟩ := b
  rcases coalesce_shape true ha with ⟨hane, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨ma, La⟩, rfl⟩, rfl, rfl⟩
      | ⟨rfl, rfl, ⟨ma, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨ga, rfl⟩⟩ <;>
    rcases coalesce_shape true hb with ⟨hbne, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨mb, Lb⟩, rfl⟩, rfl, rfl⟩
      | ⟨rfl, rfl, ⟨mb, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨gb, rfl⟩⟩
  -- atoms / atoms
  · obtain ⟨P, rfl⟩ := wellFormed_refs hwa (Or.inl hane)
    obtain ⟨Q, rfl⟩ := wellFormed_refs hwb (Or.inl hbne)
    intro x hx
    exact ⟨x, AgreeOn.refl _ x, joinAt_atoms (π := []) hane hbne ha hb hm hx⟩
  · exact absurd (merge_shape_agrees true hm) (by simp_all)
  · exact absurd (merge_shape_agrees true hm) (by simp_all)
  · exact absurd (merge_shape_agrees true hm) (by simp_all)
  · exact absurd (merge_shape_agrees true hm) (by simp_all)
  -- record / record
  · obtain ⟨P, rfl⟩ := wellFormed_refs hwa (Or.inr (Or.inl (by simp)))
    obtain ⟨Q, rfl⟩ := wellFormed_refs hwb (Or.inr (Or.inl (by simp)))
    obtain ⟨hea, heb⟩ := hext rfl ta tb tm ha hb hm
    exact joinCovers_record hwa hwb ha hb hm hea heb
  · exact absurd (merge_shape_agrees true hm) (by simp_all)
  · exact absurd (merge_shape_agrees true hm) (by simp_all)
  · exact absurd (merge_shape_agrees true hm) (by simp_all)
  · exact absurd (merge_shape_agrees true hm) (by simp_all)
  -- variant / variant
  · obtain ⟨P, rfl⟩ := wellFormed_refs hwa (Or.inr (Or.inr (Or.inl (by simp))))
    obtain ⟨Q, rfl⟩ := wellFormed_refs hwb (Or.inr (Or.inr (Or.inl (by simp))))
    obtain ⟨-, hnda⟩ := wellFormed_variant_parts hwa
    obtain ⟨-, hndb⟩ := wellFormed_variant_parts hwb
    obtain ⟨Ba, rfl, hnra, hva, -⟩ := coalesce_variant_view true hnda ha
    obtain ⟨Bb, rfl, hnrb, hvb, -⟩ := coalesce_variant_view true hndb hb
    obtain ⟨tagsA, rfl⟩ := isVariant_ex hva
    obtain ⟨tagsB, rfl⟩ := isVariant_ex hvb
    rw [merge_variant_slot] at hm
    obtain ⟨Bm, rfl, hnrm, -⟩ := coalesce_variant_view true
      (by simpa using nodupKeys_unionMap hnda hndb) hm
    intro x hx
    rw [holds_iff_holdsAt, holdsAt_attach hnrm, allHold_mergeRefinements] at hx
    simp only [↓reduceIte, Bool.or_eq_true] at hx
    refine ⟨x, AgreeOn.refl _ x, ?_⟩
    rw [holds_iff_holdsAt, holdsAt_attach hnra, Option.getD_some, holds_iff_holdsAt,
      holdsAt_attach hnrb, Option.getD_some]
    rcases hx.2 with h | h
    · exact .inl ⟨holdsAt_variant x [] tagsA, h⟩
    · exact .inr ⟨holdsAt_variant x [] tagsB, h⟩
  · exact absurd (merge_shape_agrees true hm) (by simp_all)
  · exact absurd (merge_shape_agrees true hm) (by simp_all)
  · exact absurd (merge_shape_agrees true hm) (by simp_all)
  · exact absurd (merge_shape_agrees true hm) (by simp_all)
  -- function / function
  · obtain ⟨P, rfl⟩ := wellFormed_refs hwa (Or.inr (Or.inr (Or.inr (by simp))))
    obtain ⟨Q, rfl⟩ := wellFormed_refs hwb (Or.inr (Or.inr (Or.inr (by simp))))
    obtain ⟨n1, k1, d1, e1, rfl⟩ := coalesce_fn_view true ha
    obtain ⟨n2, k2, d2, e2, rfl⟩ := coalesce_fn_view true hb
    rw [merge_fn_slot] at hm
    obtain ⟨nm, km, dm, em, rfl⟩ := coalesce_fn_view true hm
    intro x hx
    rw [holds_iff_holdsAt, holdsAt_attach rfl, allHold_mergeRefinements] at hx
    simp only [↓reduceIte, Bool.or_eq_true] at hx
    refine ⟨x, AgreeOn.refl _ x, ?_⟩
    rw [holds_iff_holdsAt, holdsAt_attach rfl, Option.getD_some, holds_iff_holdsAt,
      holdsAt_attach rfl, Option.getD_some]
    rcases hx.2 with h | h
    · exact .inl ⟨holdsAt_fn x [] _ _ _ _, h⟩
    · exact .inr ⟨holdsAt_fn x [] _ _ _ _, h⟩

/-- A merge is exact at its root where its products extend: a negative merge always is
(`meetAt`). -/
theorem exactAt_of_rootExtends {pol : Bool} {a b : CompactTy} (hwa : wellFormed a = true)
    (hwb : wellFormed b = true) (hext : RootExtends T pol a b) : ExactAt T pol a b := by
  intro ta tb tm ha hb hm
  cases pol
  · show MeetExact T tm ta tb
    exact fun x h1 h2 => meetAt (depth a + depth b + 1) a b (by omega) hwa hwb ha hb hm x [] h1 h2
  · exact joinCovers_root hwa hwb hext ha hb hm

/-- Option 1's hypothesis at a merge's root and at every frame it reaches. -/
def MergeExtends (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  RootExtends T pol a b ∧ ∀ pol' a' b', Reaches pol a b pol' a' b' → RootExtends T pol' a' b'

/-- The frames a merge of well-formed operands reaches are well-formed. -/
theorem Reaches.wellFormed {pol pol' : Bool} {a b a' b' : CompactTy}
    (h : Reaches pol a b pol' a' b') :
    wellFormed a = true → wellFormed b = true → wellFormed a' = true ∧ wellFormed b' = true := by
  induction h with
  | payload hv hw =>
    intro hwa hwb
    exact ⟨wfKeys_iff.mp (wellFormed_variant_parts hwa).1 _ (mem_keys_of_lookup hv) _ hv,
      wfKeys_iff.mp (wellFormed_variant_parts hwb).1 _ (mem_keys_of_lookup hw) _ hw⟩
  | dom =>
    intro hwa hwb
    exact ⟨(wellFormed_fn_parts hwa).2.1, (wellFormed_fn_parts hwb).2.1⟩
  | cod =>
    intro hwa hwb
    exact ⟨(wellFormed_fn_parts hwa).2.2, (wellFormed_fn_parts hwb).2.2⟩
  | field hv hw _ ih =>
    intro hwa hwb
    exact ih (wfKeys_iff.mp (wellFormed_record_parts hwa).1 _ (mem_keys_of_lookup hv) _ hv)
      (wfKeys_iff.mp (wellFormed_record_parts hwb).1 _ (mem_keys_of_lookup hw) _ hw)
  | trans _ _ ih1 ih2 =>
    intro hwa hwb
    obtain ⟨h1, h2⟩ := ih1 hwa hwb
    exact ih2 h1 h2

theorem mergeExact_of_mergeExtends {pol : Bool} {a b : CompactTy} (hwa : wellFormed a = true)
    (hwb : wellFormed b = true) (hext : MergeExtends T pol a b) : MergeExact T pol a b :=
  ⟨exactAt_of_rootExtends hwa hwb hext.1, fun pol' a' b' hr =>
    exactAt_of_rootExtends (hr.wellFormed hwa hwb).1 (hr.wellFormed hwa hwb).2
      (hext.2 pol' a' b' hr)⟩

theorem wellFormed_of_concrete {a : CompactTy} (h : concrete a = true) : wellFormed a = true := by
  simp only [concrete, Bool.and_eq_true] at h
  exact h.1

/-- **The merge is the least type** where its products extend: at every positive merge of two
products the merge reaches, each side extends from the join through its own rows (`Extends`). -/
theorem merge_is_least_type_of_extends (pol : Bool) {a b : CompactTy} {u ta tb tm : Ty}
    (hga : concrete a = true) (hgb : concrete b = true) (hwu : u.WellFormed) (hou : OwnReads u)
    (hext : MergeExtends T pol a b)
    (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm))
    (h1 : bounds T pol u ta) (h2 : bounds T pol u tb) : bounds T pol u tm :=
  merge_is_least_type pol hga hgb hwu hou
    (mergeExact_of_mergeExtends (wellFormed_of_concrete hga) (wellFormed_of_concrete hgb) hext)
    ha hb hm h1 h2

/-! ## Faithful rows

A product's rows are faithful to its materialization where a point that satisfies them is a value
of it, given only the primitive kinds of its leaves, which no predicate states. Design R records
each contribution's whole description as a row, its own refinements included. -/

/-- `p`'s value at `π` has the primitive kind the leaf names: its base, and `Int` for a range.
`Theory.inLeaf` asks a range's bound beside it, which a product's rows carry (`Ty.leafBounds`). -/
def KindAt (T : Theory) (p : T.Point) (π : Path) : Ty → Prop
  | .base b => T.prim p π b
  | .uintRange _ => T.prim p π .int
  | _ => True

/-- `p` has the primitive kinds of `t`'s leaves. -/
def KindIn (T : Theory) (p : T.Point) (t : Ty) : Prop := ∀ e ∈ t.leaves [], KindAt T p e.1 e.2

/-- The rows `L` describe `t`: a point of `t`'s primitive kinds that satisfies them is a value of
`t`. -/
def RowsFaithful (T : Theory) (L : List (List Predicate)) (t : Ty) : Prop :=
  ∀ p, KindIn T p t → rowsHold (T.atom p) L = true → Holds T p t

theorem kindAt_congr {p p' : T.Point} {π : Path} (h : ∀ b, T.prim p π b ↔ T.prim p' π b)
    (l : Ty) : KindAt T p π l ↔ KindAt T p' π l := by
  cases l <;> simp only [KindAt, h]

theorem kindAt_of_inLeaf {p : T.Point} {π : Path} {l : Ty} (h : T.inLeaf p π l) :
    KindAt T p π l := by
  cases l with
  | base b => exact h
  | uintRange n => exact T.below_int h
  | _ => trivial

theorem Ty.leaves_of_inIntChain {t : Ty} (h : inIntChain t = true) (π : Path) :
    t.leaves π = [(π, t)] := by
  cases t <;> simp_all [inIntChain, Ty.leaves]

theorem prim_int_of_kindAt {p : T.Point} {π : Path} {l : Ty} (hc : inIntChain l = true)
    (h : KindAt T p π l) : T.prim p π .int := by
  cases l with
  | base b => cases b <;> simp_all [inIntChain, KindAt]
  | uintRange n => exact h
  | _ => simp [inIntChain] at hc

/-- Two leaves of the `Int` chain have the same primitive kind. -/
theorem kindAt_of_chain {p : T.Point} {π : Path} {x y : Ty} (hx : inIntChain x = true)
    (hy : inIntChain y = true) (h : T.inLeaf p π y) : KindAt T p π x := by
  have hint := prim_int_of_kindAt hy (kindAt_of_inLeaf h)
  cases x with
  | base b => cases b <;> simp_all [inIntChain, KindAt]
  | uintRange n => exact hint
  | _ => simp [inIntChain] at hx

/-- Where `y`, above `x` in the trees' order, has a leaf's path, a point in `y`'s leaves has the
primitive kind of `x`'s leaf there. -/
theorem kindAt_of_shapeBelow {p : T.Point} {x y : Ty} (h : ShapeBelow x y) :
    x.WellFormed → ∀ π, (∀ e ∈ y.leaves π, T.inLeaf p e.1 e.2) →
    ∀ e ∈ x.leaves π, ∀ σ, e.1 = π ++ σ → y.hasPath σ = true → KindAt T p e.1 e.2 := by
  induction h with
  | base b =>
    intro _ π hy e he _ _ _
    simp only [Ty.leaves, List.mem_singleton] at he
    subst he
    exact kindAt_of_inLeaf (hy _ (by simp [Ty.leaves]))
  | @chain a b hx hy' =>
    intro _ π hy e he _ _ _
    rw [Ty.leaves_of_inIntChain hx, List.mem_singleton] at he
    subst he
    exact kindAt_of_chain hx hy' (hy (π, b) (by rw [Ty.leaves_of_inIntChain hy']; simp))
  | dataSource s =>
    intro _ π _ e he _ _ _
    simp only [Ty.leaves, List.mem_singleton] at he
    subst he
    trivial
  | txn =>
    intro _ π _ e he _ _ _
    simp only [Ty.leaves, List.mem_singleton] at he
    subst he
    trivial
  | fn =>
    intro _ π _ e he _ _ _
    simp only [Ty.leaves, List.mem_singleton] at he
    subst he
    trivial
  | variant =>
    intro _ π _ e he _ _ _
    simp only [Ty.leaves, List.mem_singleton] at he
    subst he
    trivial
  | @tuple a b _ _ ih =>
    intro hw π hy e he σ hσ hpath
    obtain ⟨j, t0, hj, het⟩ := Ty.mem_leavesSeq.mp he
    rw [Nat.zero_add] at het
    have hwt := hw.tuple_mem (List.mem_of_getElem? hj)
    obtain ⟨τ, hτ, -⟩ := Ty.hasPath_of_mem_leaves hwt het
    have hστ : σ = .idx j :: τ := by
      have h' := hσ.symm.trans hτ
      rw [List.append_assoc] at h'
      simpa using h'
    subst hστ
    rw [Ty.hasPath_tuple] at hpath
    rcases ht1 : b[j]? with _ | t1
    · rw [ht1] at hpath; cases hpath
    rw [ht1] at hpath
    exact ih j t0 t1 hj ht1 hwt (π ++ [.idx j])
      (fun e' he' => hy e' (Ty.mem_leavesSeq.mpr ⟨j, t1, ht1, by simpa using he'⟩)) e het τ hτ
      hpath
  | @tupleOpen a b _ _ ih =>
    intro hw π hy e he σ hσ hpath
    obtain ⟨j, t0, hj, het⟩ := Ty.mem_leavesSeq.mp he
    rw [Nat.zero_add] at het
    have hwt := hw.tuple_mem (List.mem_of_getElem? hj)
    obtain ⟨τ, hτ, -⟩ := Ty.hasPath_of_mem_leaves hwt het
    have hστ : σ = .idx j :: τ := by
      have h' := hσ.symm.trans hτ
      rw [List.append_assoc] at h'
      simpa using h'
    subst hστ
    rw [Ty.hasPath_openTuple] at hpath
    rcases ht1 : b[j]? with _ | t1
    · rw [ht1] at hpath; cases hpath
    rw [ht1] at hpath
    exact ih j t0 t1 hj ht1 hwt (π ++ [.idx j])
      (fun e' he' => hy e' (Ty.mem_leavesSeq.mpr ⟨j, t1, ht1, by simpa using he'⟩)) e het τ hτ
      hpath
  | @openTuple a b _ _ ih =>
    intro hw π hy e he σ hσ hpath
    obtain ⟨j, t0, hj, het⟩ := Ty.mem_leavesSeq.mp he
    rw [Nat.zero_add] at het
    have hwt := hw.openTuple_mem (List.mem_of_getElem? hj)
    obtain ⟨τ, hτ, -⟩ := Ty.hasPath_of_mem_leaves hwt het
    have hστ : σ = .idx j :: τ := by
      have h' := hσ.symm.trans hτ
      rw [List.append_assoc] at h'
      simpa using h'
    subst hστ
    rw [Ty.hasPath_openTuple] at hpath
    rcases ht1 : b[j]? with _ | t1
    · rw [ht1] at hpath; cases hpath
    rw [ht1] at hpath
    exact ih j t0 t1 hj ht1 hwt (π ++ [.idx j])
      (fun e' he' => hy e' (Ty.mem_leavesSeq.mpr ⟨j, t1, ht1, by simpa using he'⟩)) e het τ hτ
      hpath
  | @record a b _ _ ih =>
    intro hw π hy e he σ hσ hpath
    obtain ⟨n, t0, hmem, het⟩ := Ty.mem_leavesFields.mp he
    have hnd : (a.map (·.1)).Nodup := by cases hw with | record hnd _ => exact hnd
    have hwt := hw.record_mem hmem
    obtain ⟨τ, hτ, -⟩ := Ty.hasPath_of_mem_leaves hwt het
    have hστ : σ = .name n :: τ := by
      have h' := hσ.symm.trans hτ
      rw [List.append_assoc] at h'
      simpa using h'
    subst hστ
    rw [Ty.hasPath_record] at hpath
    rcases ht1 : lookupBy b n with _ | t1
    · rw [ht1] at hpath; cases hpath
    rw [ht1] at hpath
    have hmem1 := lookupBy_mem ht1
    exact ih n t0 t1 hmem1 (lookupBy_of_mem_nodup hnd hmem) hwt (π ++ [.name n])
      (fun e' he' => hy e' (Ty.mem_leavesFields.mpr ⟨n, t1, hmem1, he'⟩)) e het τ hτ hpath
  | @refinedL b ps _ _ ih =>
    intro hw π hy e he σ hσ hpath
    have hwb : b.WellFormed := by cases hw with | refined _ _ hb => exact hb
    exact ih hwb π hy e he σ hσ hpath
  | refinedR _ ih =>
    intro hw π hy e he σ hσ hpath
    rw [Ty.hasPath_refined] at hpath
    exact ih hw π hy e he σ hσ hpath

/-- Where the join keeps every path of a side whose rows are faithful, the side extends: a value of
the join has the side's leaves' kinds, and satisfies its rows. -/
theorem extends_of_keeps {ta tm : Ty} {L : List (List Predicate)} (hw : ta.WellFormed)
    (hs : ShapeBelow ta tm) (hkeep : ∀ σ, ta.hasPath σ = true → tm.hasPath σ = true)
    (hreads : ∀ r ∈ L, ∀ q ∈ r, q.readsOnly ta.hasPath = true) (hf : RowsFaithful T L ta) :
    Extends T tm ta L := by
  intro p hp hrows
  refine ⟨p, AgreeOn.refl _ p, hf p (fun e he => ?_) ?_⟩
  · obtain ⟨σ, hσ, hpath⟩ := Ty.hasPath_of_mem_leaves hw he
    exact kindAt_of_shapeBelow hs hw [] hp.1 e he σ hσ (hkeep σ hpath)
  · rwa [rowsHold_keepingAt_of_readsOnly
      (fun r hr q hq => Predicate.readsOnly_mono hkeep (hreads r hr q hq))] at hrows

/-- A coalesced position whose record slot is present is a product and nothing else. -/
theorem coalesce_record_shape {pol : Bool} {as : List Atom}
    {x : List (FieldKey × CompactTy) × List (List Predicate)}
    {va : Option (List (FieldKey × CompactTy))} {fa : Option (KindMerge × CompactTy × CompactTy)}
    {ca : Option (List Predicate)} {ty : Ty}
    (h : coalesce pol (.mk as (some x) va fa ca wd) = .ok (some ty)) :
    as = [] ∧ va = none ∧ fa = none := by
  rcases coalesce_shape pol h with ⟨-, h1, -⟩ | ⟨h1, -, h2, h3⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
  · cases h1
  · exact ⟨h1, h2, h3⟩
  · cases h1
  · cases h1

/-- A side of a positive merge of products materializes well-formed, below the join's tree, with
rows reading only its own paths. -/
theorem side_facts {ma : List (FieldKey × CompactTy)} {La : List (List Predicate)}
    {ca : Option (List Predicate)} {m : CompactTy} {ta tm : Ty}
    (hwa : wellFormed (.mk [] (some (ma, La)) none none ca wda) = true) (hwm : wellFormed m = true)
    (habs : absorbedBy true (.mk [] (some (ma, La)) none none ca wda) m)
    (ha : coalesce true (.mk [] (some (ma, La)) none none ca wda) = .ok (some ta))
    (hm : coalesce true m = .ok (some tm)) :
    ta.WellFormed ∧ ShapeBelow ta tm ∧ ∀ r ∈ La, ∀ q ∈ r, q.readsOnly ta.hasPath = true := by
  have hs := coalesce_within Theory.free _ true _ m (Nat.lt_succ_self _) hwa hwm habs ta tm ha hm
  simp only [BoundedBy, if_true] at hs
  have hwt := coalesce_wellFormed _ true _ ta (Nat.lt_succ_self _) hwa ha
  have hpath := coalesce_hasPath _ true _ ta (Nat.lt_succ_self _) hwa ha
  refine ⟨hwt, hs.1, fun r hr q hq => ?_⟩
  rw [hpath, hasPath_record]
  exact (wellFormed_record_parts hwa).2.2.2 r hr q hq

/-- The hypothesis of the merge with no dropped path at its root: at a positive merge of two
products, each side's rows are faithful and the join keeps every path of each side. -/
def RootKeeps (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  match a, b with
  | .mk _ (some (_, La)) _ _ _ _, .mk _ (some (_, Lb)) _ _ _ _ =>
    pol = true → ∀ ta tb tm, coalesce true a = .ok (some ta) → coalesce true b = .ok (some tb) →
      coalesce true (merge true a b) = .ok (some tm) →
      RowsFaithful T La ta ∧ RowsFaithful T Lb tb ∧
        (∀ σ, ta.hasPath σ = true → tm.hasPath σ = true) ∧
        (∀ σ, tb.hasPath σ = true → tm.hasPath σ = true)
  | _, _ => True

theorem rootExtends_of_rootKeeps {pol : Bool} {a b : CompactTy} (hwa : wellFormed a = true)
    (hwb : wellFormed b = true) (h : RootKeeps T pol a b) : RootExtends T pol a b := by
  obtain ⟨as, ra, va, fa, ca, wda⟩ := a
  obtain ⟨bs, rb, vb, fb, cb, wdb⟩ := b
  rcases ra with _ | ⟨ma, La⟩ <;> rcases rb with _ | ⟨mb, Lb⟩
  · trivial
  · trivial
  · trivial
  intro hpol ta tb tm ha hb hm
  subst hpol
  obtain ⟨hfa, hfb, hka, hkb⟩ := h rfl ta tb tm ha hb hm
  have hwm := wellFormed_merge _ true _ _ (Nat.lt_succ_self _) hwa hwb ta tb tm ha hb hm
  have habs := absorbedBy_merge_left true _ (.mk bs (some (mb, Lb)) vb fb cb wdb) hwa
  have habs' := absorbedBy_merge_right true (.mk as (some (ma, La)) va fa ca wda) _ hwb
  obtain ⟨rfl, rfl, rfl⟩ := coalesce_record_shape ha
  obtain ⟨rfl, rfl, rfl⟩ := coalesce_record_shape hb
  obtain ⟨hwta, hsa, hra⟩ := side_facts hwa hwm habs ha hm
  obtain ⟨hwtb, hsb, hrb⟩ := side_facts hwb hwm habs' hb hm
  exact ⟨extends_of_keeps hwta hsa hka hra hfa, extends_of_keeps hwtb hsb hkb hrb hfb⟩

/-- The hypothesis of the merge with no dropped path, at its root and at every frame it reaches. -/
def MergeKeeps (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  RootKeeps T pol a b ∧ ∀ pol' a' b', Reaches pol a b pol' a' b' → RootKeeps T pol' a' b'

theorem mergeExtends_of_mergeKeeps {pol : Bool} {a b : CompactTy} (hwa : wellFormed a = true)
    (hwb : wellFormed b = true) (h : MergeKeeps T pol a b) : MergeExtends T pol a b :=
  ⟨rootExtends_of_rootKeeps hwa hwb h.1, fun pol' a' b' hr =>
    rootExtends_of_rootKeeps (hr.wellFormed hwa hwb).1 (hr.wellFormed hwa hwb).2
      (h.2 pol' a' b' hr)⟩

/-- **The merge is the least type** where it drops no path of a product and each product's rows
are faithful. -/
theorem merge_is_least_type_of_keeps (pol : Bool) {a b : CompactTy} {u ta tb tm : Ty}
    (hga : concrete a = true) (hgb : concrete b = true) (hwu : u.WellFormed) (hou : OwnReads u)
    (hkeeps : MergeKeeps T pol a b)
    (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm))
    (h1 : bounds T pol u ta) (h2 : bounds T pol u tb) : bounds T pol u tm :=
  merge_is_least_type_of_extends pol hga hgb hwu hou
    (mergeExtends_of_mergeKeeps (wellFormed_of_concrete hga) (wellFormed_of_concrete hgb) hkeeps)
    ha hb hm h1 h2

/-! ## A decidable check of faithful rows -/

/-- Each row entails `t`'s range bounds and lifted refinements wherever every `Int` leaf of `t`
holds an integer. -/
def rowsFaithfulCheck (L : List (List Predicate)) (t : Ty) : Bool :=
  L.all fun r => pathBoundEntails t.intLeafPaths r (t.leafBounds ++ t.liftedRefinements [])

/-- A point of `t`'s primitive kinds satisfying its range bounds is in its leaves. -/
theorem inBase_of_kindIn {p : T.Point} {t : Ty} (hk : KindIn T p t)
    (hb : Predicate.allHold (T.atom p) t.leafBounds = true) : T.inBase p t := by
  intro e he
  obtain ⟨π, l⟩ := e
  have hkl := hk (π, l) he
  cases l with
  | base b => exact hkl
  | uintRange n =>
    refine (T.allHold_rangeBound_iff p hkl n).mp ?_
    rw [Predicate.allHold_iff] at hb ⊢
    exact fun q hq => hb q (List.mem_flatMap.mpr ⟨(π, .uintRange n), he, hq⟩)
  | _ => trivial

/-- Rows passing the check are faithful in every theory. -/
theorem rowsFaithful_of_check {L : List (List Predicate)} {t : Ty}
    (h : rowsFaithfulCheck L t = true) : RowsFaithful T L t := by
  intro p hk hrows
  simp only [rowsHold, List.any_eq_true] at hrows
  obtain ⟨r, hr, hall⟩ := hrows
  have hent := pathBoundEntails_iff.mp (List.all_eq_true.mp h r hr)
  have hR : ∀ π ∈ t.intLeafPaths, (T.numsOf p π).isSome = true := by
    intro π hπ
    obtain ⟨⟨σ, l⟩, he, hl⟩ := List.mem_filterMap.mp hπ
    by_cases hc : inIntChain l = true
    · simp only [hc, if_true, Option.some.injEq] at hl
      subst hl
      have hint := prim_int_of_kindAt hc (hk _ he)
      simp [Theory.numsOf, hint]
    · simp [hc] at hl
  have hcoh : PathCoherent (Predicate.readIn (T.atom p) (T.numsOf p)) := by
    rw [← T.atom_eq_readIn p]
    exact T.atom_coherent p
  have hD := hent (T.atom p) (T.numsOf p) hcoh hR (by rw [← T.atom_eq_readIn p]; exact hall)
  rw [← T.atom_eq_readIn p, Predicate.allHold_append, Bool.and_eq_true] at hD
  exact ⟨inBase_of_kindIn hk hD.1, hD.2⟩

/-! ## Locality

Where the join drops a path of a side, a value of the join extends to one of the side only if the
dropped paths can hold values of their own beside the kept ones. A local theory offers the point
that does. -/

theorem AgreeOn.symm {keep : Path → Bool} {p p' : T.Point} (h : AgreeOn T keep p p') :
    AgreeOn T keep p' p :=
  ⟨fun a ha => (h.1 a ha).symm, fun π hπ => ⟨fun b => ((h.2 π hπ).1 b).symm, (h.2 π hπ).2.symm⟩⟩

/-- **Locality**: some point reads the paths `keep` holds as `p` does and the others as `q` does,
where `p` and `q` read every atom that reads no path alike. -/
def _root_.CclFormal.Theory.Local (T : Theory) : Prop :=
  ∀ (keep : Path → Bool) (p q : T.Point),
    (∀ a : Predicate, a.readPaths = [] → T.atom p a = T.atom q a) →
    ∃ r : T.Point, AgreeOn T keep r p ∧ AgreeOn T (fun π => !keep π) r q

theorem Predicate.mem_readPaths_of_asPath : {e : Predicate} → {π : Path} → e.asPath = some π →
    π ∈ e.readPaths := by
  intro e
  cases e with
  | elem =>
    intro π h
    simp only [Predicate.asPath, Option.some.injEq] at h
    subst h
    simp [Predicate.readPaths]
  | proj a k =>
    intro π h
    simp only [Predicate.asPath] at h
    rcases ha : a.asPath with _ | σ
    · rw [ha] at h; cases h
    · rw [ha] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp [Predicate.readPaths, ha]
  | _ => intro π h; simp [Predicate.asPath] at h

theorem Predicate.mem_readPaths_of_boundPath {a : Predicate} {π : Path} {n : Int}
    (h : a.boundPath = some (π, n)) : π ∈ a.readPaths := by
  match a, h with
  | .binop op x y, h =>
      dsimp only [Predicate.boundPath] at h
      simp only [Predicate.readPaths, List.mem_append]
      by_cases hlg : op = "lt" ∨ op = "ge"
      · rw [if_pos hlg] at h
        obtain ⟨k, rfl⟩ : ∃ k, y = .litInt k := by
          cases y <;> first | exact ⟨_, rfl⟩ | exact nomatch h
        cases hx : x.asPath with
        | none => rw [hx] at h; exact nomatch h
        | some σ =>
            rw [hx] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .inl (Predicate.mem_readPaths_of_asPath hx)
      · rw [if_neg hlg] at h
        by_cases hg : op = "gt"
        · rw [if_pos hg] at h
          obtain ⟨k, rfl⟩ : ∃ k, x = .litInt k := by
            cases x <;> first | exact ⟨_, rfl⟩ | exact nomatch h
          cases hy : y.asPath with
          | none => rw [hy] at h; exact nomatch h
          | some σ =>
              rw [hy] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .inr (Predicate.mem_readPaths_of_asPath hy)
        · rw [if_neg hg] at h
          exact nomatch h

theorem Predicate.readPaths_foldl (e : Predicate) (σ : Path) (he : e.asPath = some σ)
    (hr : e.readPaths = [σ]) : (π : Path) → (π.foldl .proj e).readPaths = [σ ++ π]
  | [] => by simpa using hr
  | k :: π => by
      have := Predicate.readPaths_foldl (.proj e k) (σ ++ [k]) (by simp [Predicate.asPath, he])
        (by simp [Predicate.readPaths, he]) π
      simpa using this

theorem Predicate.readPaths_atPath (π : Path) : (Predicate.atPath π).readPaths = [π] := by
  simpa [Predicate.atPath] using Predicate.readPaths_foldl .elem [] rfl rfl π

/-- Lifting to `π` puts `π` in front of each path a predicate reads. -/
theorem Predicate.readPaths_lift (π : Path) :
    (q : Predicate) → (q.lift π).readPaths = q.readPaths.map (π ++ ·)
  | .elem => by
      simp only [Predicate.lift, Predicate.readPaths, List.map_cons, List.map_nil,
        List.append_nil]
      exact Predicate.readPaths_atPath π
  | .proj a k => by
      simp only [Predicate.lift, Predicate.readPaths, Predicate.asPath_lift]
      cases ha : a.asPath with
      | none => simpa using Predicate.readPaths_lift π a
      | some σ => simp
  | .unop _ a => by simp only [Predicate.lift, Predicate.readPaths, Predicate.readPaths_lift π a]
  | .binop _ a b => by
      simp only [Predicate.lift, Predicate.readPaths, Predicate.readPaths_lift π a,
        Predicate.readPaths_lift π b, List.map_append]
  | .app f a => by
      simp only [Predicate.lift, Predicate.readPaths, Predicate.readPaths_lift π f,
        Predicate.readPaths_lift π a, List.map_append]
  | .lam b => by simp only [Predicate.lift, Predicate.readPaths, Predicate.readPaths_lift π b]
  | .cast v _ => by simp only [Predicate.lift, Predicate.readPaths, Predicate.readPaths_lift π v]
  | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .boundVar _ => rfl

theorem Predicate.readPaths_of_isLit {l : Predicate} (h : l.isLit = true) : l.readPaths = [] := by
  cases l <;> first | rfl | exact nomatch h

/-- An atom `__elem == 𝑙` reads the root alone. -/
theorem Predicate.readPaths_of_elemEquals {a l : Predicate} (h : a.elemEquals = some l) :
    a.readPaths = [[]] := by
  match a, h with
  | .binop op x y, h =>
      have hop := Predicate.op_of_elemEquals h
      subst hop
      dsimp only [Predicate.elemEquals] at h
      rw [if_pos rfl] at h
      by_cases h1 : (x.isElem && y.isLit) = true
      · rw [Bool.and_eq_true] at h1
        obtain rfl := Predicate.eq_elem_of_isElem h1.1
        simp only [Predicate.readPaths, Predicate.readPaths_of_isLit h1.2, List.append_nil]
      · rw [if_neg h1] at h
        by_cases h2 : (y.isElem && x.isLit) = true
        · rw [Bool.and_eq_true] at h2
          obtain rfl := Predicate.eq_elem_of_isElem h2.1
          simp only [Predicate.readPaths, Predicate.readPaths_of_isLit h2.2, List.nil_append]
        · rw [if_neg h2] at h
          exact nomatch h

/-- A bound `__elem < 𝑛` reads the root alone. -/
theorem Predicate.readPaths_of_elemBelow {a : Predicate} {n : Int} (h : a.elemBelow = some n) :
    a.readPaths = [[]] := by
  match a, h with
  | .binop op x y, h =>
      dsimp only [Predicate.elemBelow] at h
      by_cases hl : op = "lt"
      · rw [if_pos hl] at h
        by_cases hx : x.isElem = true
        · rw [if_pos hx] at h
          obtain rfl := Predicate.eq_elem_of_isElem hx
          cases y <;> cases h
          rfl
        · rw [if_neg hx] at h
          exact nomatch h
      · rw [if_neg hl] at h
        by_cases hg : op = "gt"
        · rw [if_pos hg] at h
          by_cases hy : y.isElem = true
          · rw [if_pos hy] at h
            obtain rfl := Predicate.eq_elem_of_isElem hy
            cases x <;> cases h
            rfl
          · rw [if_neg hy] at h
            exact nomatch h
        · rw [if_neg hg] at h
          exact nomatch h

/-- A predicate reading the root alone, lifted to `π`, reads `π` alone. -/
theorem Predicate.readsOnly_lift_of_root {a : Predicate} (h : a.readPaths = [[]])
    (keep : Path → Bool) (π : Path) : (a.lift π).readsOnly keep = keep π := by
  simp [Predicate.readsOnly, Predicate.readPaths_lift, h]

/-- A comparison atom reads its integer only at the paths it reads. -/
theorem Predicate.boundIn_congr_readPaths {ns ns' : Path → Option Int} (a : Predicate)
    (h : ∀ π ∈ a.readPaths, ns π = ns' π) : a.boundIn ns = a.boundIn ns' := by
  apply Predicate.boundIn_congr
  intro π n hb
  rw [h π (Predicate.mem_readPaths_of_boundPath hb)]
  exact ⟨rfl, fun m m' h1 h2 => by rw [h1] at h2; cases h2; exact Iff.rfl⟩

/-- The free theory is local: a point's atoms, integers and primitive bases are independent. -/
theorem free_local : Theory.free.Local := by
  intro keep p q hpq
  rcases p with ⟨⟨vp, np, pp⟩, hcp⟩
  rcases q with ⟨⟨vq, nq, pq⟩, hcq⟩
  have hpq' : ∀ a : Predicate, a.readPaths = [] →
      Predicate.readIn vp np a = Predicate.readIn vq nq a := hpq
  let nr : Path → Option Int := fun π => if keep π then np π else nq π
  let vr : Predicate → Bool := fun a => if a.readsOnly keep then vp a else vq a
  let pr : Path → BaseTy → Bool := fun π b => if keep π then pp π b else pq π b
  have hkeepPaths : ∀ a : Predicate, a.readsOnly keep = true → ∀ π ∈ a.readPaths,
      keep π = true := by
    intro a ha π hπ
    simp only [Predicate.readsOnly, List.all_eq_true] at ha
    exact ha π hπ
  have hp : ∀ a : Predicate, a.readsOnly keep = true →
      Predicate.readIn vr nr a = Predicate.readIn vp np a := by
    intro a ha
    simp only [Predicate.readIn, vr, ha, if_true]
    rw [Predicate.boundIn_congr_readPaths a (ns' := np)
      (fun π hπ => by simp [nr, hkeepPaths a ha π hπ])]
  have hq : ∀ a : Predicate, a.readsOnly (fun π => !keep π) = true →
      Predicate.readIn vr nr a = Predicate.readIn vq nq a := by
    intro a ha
    have hdrop : ∀ π ∈ a.readPaths, keep π = false := by
      intro π hπ
      simp only [Predicate.readsOnly, List.all_eq_true] at ha
      simpa using ha π hπ
    by_cases hk : a.readsOnly keep = true
    · have hnil : a.readPaths = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro π hπ
        have h1 := hkeepPaths a hk π hπ
        rw [hdrop π hπ] at h1
        cases h1
      rw [hp a hk]
      exact hpq' a hnil
    · simp only [Predicate.readIn, vr, hk, Bool.false_eq_true, if_false]
      rw [Predicate.boundIn_congr_readPaths a (ns' := nq)
        (fun π hπ => by simp [nr, hdrop π hπ])]
  -- The `==` atoms and the bounds at a path read that path alone, so each path's are `p`'s or
  -- `q`'s.
  have hroot : ∀ a : Predicate, (∃ l, a.elemEquals = some l) ∨ (∃ n, a.elemBelow = some n) →
      a.readPaths = [[]] := by
    rintro a (⟨l, hl⟩ | ⟨n, hn⟩)
    · exact Predicate.readPaths_of_elemEquals hl
    · exact Predicate.readPaths_of_elemBelow hn
  have hcoh : PathCoherent (Predicate.readIn vr nr) := fun π => by
    by_cases hk : keep π = true
    · refine (hcp π).congr fun a ha => ?_
      exact hp _ (by rw [Predicate.readsOnly_lift_of_root (hroot a ha)]; exact hk)
    · refine (hcq π).congr fun a ha => ?_
      exact hq _ (by rw [Predicate.readsOnly_lift_of_root (hroot a ha)]; simpa using hk)
  refine ⟨⟨(vr, nr, pr), hcoh⟩, ⟨fun a ha => hp a ha, fun π hπ => ?_⟩,
    ⟨fun a ha => hq a ha, fun π hπ => ?_⟩⟩
  · refine ⟨fun b => ?_, ?_⟩ <;> simp [Theory.free, nr, pr, hπ]
  · have hk : keep π = false := by simpa using hπ
    refine ⟨fun b => ?_, ?_⟩ <;> simp [Theory.free, nr, pr, hk]

/-- The hypothesis of one side of a positive merge of products in a local theory: the side's rows
are faithful, no conjunct of a row reads both a path the join `tm` keeps and one it drops, and each
row's dropped conjuncts hold at some point that gives the side's dropped leaves their kinds and
reads the atoms that read no path as any given point does. -/
def SideLocal (T : Theory) (L : List (List Predicate)) (t tm : Ty) : Prop :=
  RowsFaithful T L t ∧
    (∀ r ∈ L, ∀ c ∈ r,
      c.readsOnly tm.hasPath = true ∨ c.readsOnly (fun π => !tm.hasPath π) = true) ∧
    ∀ r ∈ L, ∀ p : T.Point, ∃ q : T.Point,
      (∀ a : Predicate, a.readPaths = [] → T.atom p a = T.atom q a) ∧
      (∀ e ∈ t.leaves [], tm.hasPath e.1 = false → KindAt T q e.1 e.2) ∧
      ∀ c ∈ r, c.readsOnly tm.hasPath = false → c.holds (T.atom q) = true

/-- In a local theory, a side extends from the join where its hypothesis holds: a value of the join
satisfying a row's kept conjuncts is read at the kept paths, and the point satisfying the row's
dropped conjuncts at the dropped ones. -/
theorem extends_of_local {ta tm : Ty} {L : List (List Predicate)} (hloc : T.Local)
    (hw : ta.WellFormed) (hs : ShapeBelow ta tm) (h : SideLocal T L ta tm) : Extends T tm ta L := by
  obtain ⟨hf, hcross, hsat⟩ := h
  intro p hp hrows
  simp only [rowsHold, List.any_eq_true] at hrows
  obtain ⟨r0, hr0, hall⟩ := hrows
  obtain ⟨q, hpq, hkq, hdq⟩ := hsat r0 hr0 p
  obtain ⟨r, hrp, hrq⟩ := hloc tm.hasPath p q hpq
  refine ⟨r, hrp.symm, hf r (fun e he => ?_) ?_⟩
  · cases hkeep : tm.hasPath e.1
    · exact (kindAt_congr (hrq.2 e.1 (by simp [hkeep])).1 e.2).mpr (hkq e he hkeep)
    · obtain ⟨σ, hσ, -⟩ := Ty.hasPath_of_mem_leaves hw he
      have hσ' : tm.hasPath σ = true := by rw [hσ, List.nil_append] at hkeep; exact hkeep
      exact (kindAt_congr (hrp.2 e.1 hkeep).1 e.2).mpr
        (kindAt_of_shapeBelow hs hw [] hp.1 e he σ hσ hσ')
  · simp only [rowsHold, List.any_eq_true]
    refine ⟨r0, hr0, ?_⟩
    rw [Predicate.allHold_iff] at hall ⊢
    intro c hc
    by_cases hk : c.readsOnly tm.hasPath = true
    · have h1 := hall c hc
      rw [Predicate.holds_congr_readsOnly (v := keepingAt tm.hasPath (T.atom p)) (w := T.atom p)
        (fun a ha => by simp [keepingAt, ha]) c hk] at h1
      rw [Predicate.holds_congr_readsOnly (fun a ha => hrp.1 a ha) c hk]
      exact h1
    · have hd := (hcross r0 hr0 c hc).resolve_left hk
      rw [Predicate.holds_congr_readsOnly (fun a ha => hrq.1 a ha) c hd]
      exact hdq c hc (by simpa using hk)

/-- The hypothesis of the merge in a local theory at its root: at a positive merge of two products,
each side's (`SideLocal`). -/
def RootLocal (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  match a, b with
  | .mk _ (some (_, La)) _ _ _ _, .mk _ (some (_, Lb)) _ _ _ _ =>
    pol = true → ∀ ta tb tm, coalesce true a = .ok (some ta) → coalesce true b = .ok (some tb) →
      coalesce true (merge true a b) = .ok (some tm) → SideLocal T La ta tm ∧ SideLocal T Lb tb tm
  | _, _ => True

theorem rootExtends_of_rootLocal {pol : Bool} {a b : CompactTy} (hloc : T.Local)
    (hwa : wellFormed a = true) (hwb : wellFormed b = true) (h : RootLocal T pol a b) :
    RootExtends T pol a b := by
  obtain ⟨as, ra, va, fa, ca, wda⟩ := a
  obtain ⟨bs, rb, vb, fb, cb, wdb⟩ := b
  rcases ra with _ | ⟨ma, La⟩ <;> rcases rb with _ | ⟨mb, Lb⟩
  · trivial
  · trivial
  · trivial
  intro hpol ta tb tm ha hb hm
  subst hpol
  obtain ⟨hla, hlb⟩ := h rfl ta tb tm ha hb hm
  have hwm := wellFormed_merge _ true _ _ (Nat.lt_succ_self _) hwa hwb ta tb tm ha hb hm
  have habs := absorbedBy_merge_left true _ (.mk bs (some (mb, Lb)) vb fb cb wdb) hwa
  have habs' := absorbedBy_merge_right true (.mk as (some (ma, La)) va fa ca wda) _ hwb
  obtain ⟨rfl, rfl, rfl⟩ := coalesce_record_shape ha
  obtain ⟨rfl, rfl, rfl⟩ := coalesce_record_shape hb
  obtain ⟨hwta, hsa, -⟩ := side_facts hwa hwm habs ha hm
  obtain ⟨hwtb, hsb, -⟩ := side_facts hwb hwm habs' hb hm
  exact ⟨extends_of_local hloc hwta hsa hla, extends_of_local hloc hwtb hsb hlb⟩

/-- The hypothesis of the merge in a local theory, at its root and at every frame it reaches. -/
def MergeLocal (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  RootLocal T pol a b ∧ ∀ pol' a' b', Reaches pol a b pol' a' b' → RootLocal T pol' a' b'

/-- **The merge is the least type in a local theory** where each product's rows are faithful, read
no path the join keeps beside one it drops, and can satisfy their dropped conjuncts. -/
theorem merge_is_least_type_of_local (pol : Bool) {a b : CompactTy} {u ta tb tm : Ty}
    (hloc : T.Local) (hga : concrete a = true) (hgb : concrete b = true) (hwu : u.WellFormed)
    (hou : OwnReads u) (hlocal : MergeLocal T pol a b)
    (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm))
    (h1 : bounds T pol u ta) (h2 : bounds T pol u tb) : bounds T pol u tm := by
  have hwa := wellFormed_of_concrete hga
  have hwb := wellFormed_of_concrete hgb
  refine merge_is_least_type_of_extends pol hga hgb hwu hou ⟨rootExtends_of_rootLocal hloc hwa hwb
    hlocal.1, fun pol' a' b' hr => ?_⟩ ha hb hm h1 h2
  exact rootExtends_of_rootLocal hloc (hr.wellFormed hwa hwb).1 (hr.wellFormed hwa hwb).2
    (hlocal.2 pol' a' b' hr)

end CompactTy
end CclFormal
