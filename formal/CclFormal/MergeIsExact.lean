import CclFormal.MaterializedMergeIsTheLeastBound

/-!
# Where the merge is exact

`merge_is_least_type` asks the merge to be exact at its root and at every frame it reaches, in
every binder context (`MergeExact`). A value of a type in a context is a value at the root of the
point reading each binder reference where the context holds it (`inTypeIn_iff_holds`), so a fact
about every value at the root holds in every context (`meetExact_of_holds`, `joinCovers_of_holds`).

A negative merge is exact wherever its operands are well-formed (`meetAt`): the meet keeps the
narrower leaf and both refinement sets, unites the fields, and pairs the rows, so a value of both
operands at a path is a value of the meet there.

At a positive merge, atoms and the refinement slots of variants and functions join by `or`, so a
value of the join is one of an operand at the same point (`joinCovers_root`). A product join keeps
the fields both operands carry and each side's rows restricted to them, and a value of the join is
one of a side only where it extends to one (`Extends`). `Extends` is stated in each context: a fact
about values at the root names a value of the side at the point the context rereads, and no point of
the context need reread to it. `merge_is_least_type_of_extends` takes `Extends` at every positive
product merge the merge reaches, beside `MergeExact`'s requirement that each such merge join only
parts holding no function or variant (`JoinsFrameFree`).

Two sufficient conditions discharge `Extends`, both on faithful rows (`RowsFaithful`), which
`rowsFaithfulCheck` decides a sufficient condition for. Where the join keeps every path of a side,
faithful rows suffice (`merge_is_least_type_of_keeps`). Where it drops paths, a local theory
(`Theory.Local`) suffices if no conjunct reads both a kept and a dropped path and each row's dropped
conjuncts, read in each context, are satisfiable (`merge_is_least_type_of_local`). The free theory
is local (`free_local`).

`MergeExact` also asks a negative merge of two `compute` slots to carry each side's codomain from
the side's domain to the merged domain (`CarriesThrough`). It does where no operand's codomain holds
a function or variant, and each operand's domain description holds at a point of the merged domain
only where the point lies in its side's domain (`carriesThrough_of_codomainsCarry`).
-/

namespace CclFormal
namespace CompactTy

variable {T : Theory}

/-! ## A type's values at a path -/

theorem holds_iff_holdsAt {p : T.Point} {t : Ty} : Holds T p t ↔ HoldsAt T p [] t := Iff.rfl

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
theorem coalesce_fn_view (pol : Bool) {g : KindMerge × MergeTree (CompactTy × CompactTy)}
    {c : Option (List Predicate)} {ty : Ty}
    (h : coalesce pol (.mk [] none none (some g) c wd) = .ok (some ty)) :
    ∃ n k d e, ty = attachRefinements (.fn n k d e) c := by
  obtain ⟨kf, dt, ct, rfl⟩ := coalesce_fun_isFn pol h
  exact ⟨_, _, _, _, rfl⟩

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
            (wfKeys_iff.mp hwkb k (mem_keys_of_lookup hv') v' hv') hcv hcv' hcw
            (partPoint T x π k) (π ++ [k]) (hpa k tv htv) (hpb k tv' htv')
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

/-- In every context, every value of the join `tm` that satisfies the side's rows `L`, read in the
context and with each atom reading a path `tm` lacks counted as true, reads at `tm`'s paths and its
binders as a value of the side `t`. -/
def Extends (T : Theory) (tm t : Ty) (L : List (List Predicate)) : Prop :=
  ∀ (Δ : List Binder) p, T.inBinders p Δ → T.inTypeIn p Δ tm →
    rowsHold (keepingAt tm.hasPath (T.atom (T.reread p (ctxLoc Δ)))) L = true →
    ∃ p', AgreeOn T tm.hasPath p p' ∧ T.inTypeIn p' Δ t

theorem readAtPath_nil (p : T.Point) : readAtPath T p [] = T.atom p := by
  funext q
  simp only [readAtPath, Predicate.lift_nil]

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
  intro Δ x hΔ hx
  have hx0 := hx
  rw [inTypeIn_iff_holds, holds_iff_holdsAt, withRows, attachRefinements_attachRefinements hnrm,
    holdsAt_attach hnrm, Option.getD_some, Predicate.allHold_append, Bool.and_eq_true] at hx
  have hrows := rowsHold_of_holdsAt hLm hrm htree hx.1 hx.2.1
  rw [readAtPath_nil, rowsHold_mergeRows] at hrows
  simp only [↓reduceIte, Bool.or_eq_true] at hrows
  rcases hrows with h | h
  · rw [rowsHold_keepingAt_and (keep := mapHasPath (intersectMap true ma mb)) hra, ← hpath] at h
    obtain ⟨p', hag, hp'⟩ := hea Δ x hΔ hx0 h
    exact ⟨p', hag, .inl hp'⟩
  · rw [rowsHold_keepingAt_and (keep := mapHasPath (intersectMap true ma mb)) hrb, ← hpath] at h
    obtain ⟨p', hag, hp'⟩ := heb Δ x hΔ hx0 h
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
    exact joinCovers_of_holds fun x hx => joinAt_atoms (π := []) hane hbne ha hb hm hx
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
    refine joinCovers_of_holds fun x hx => ?_
    rw [holds_iff_holdsAt, holdsAt_attach hnrm, allHold_mergeRefinements] at hx
    simp only [↓reduceIte, Bool.or_eq_true] at hx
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
    refine joinCovers_of_holds fun x hx => ?_
    rw [holds_iff_holdsAt, holdsAt_attach rfl, allHold_mergeRefinements] at hx
    simp only [↓reduceIte, Bool.or_eq_true] at hx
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
    exact meetExact_of_holds fun x h1 h2 =>
      meetAt (depth a + depth b + 1) a b (by omega) hwa hwb ha hb hm x [] h1 h2
  · exact joinCovers_root hwa hwb hext ha hb hm

/-- Option 1's hypothesis at a merge's root and at every frame it reaches. -/
def MergeExtends (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  RootExtends T pol a b ∧ ∀ pol' a' b', Reaches pol a b pol' a' b' → RootExtends T pol' a' b'

/-- A keyed payload of a concrete position is concrete. -/
theorem concreteAt_of_keys {pol : Bool} {m : List (FieldKey × CompactTy)} {k : FieldKey}
    {v : CompactTy} (hw : wellFormedKeys m (m.map Prod.fst) = true)
    (hk : kindResolvedKeys pol m (m.map Prod.fst) = true) (hv : m.lookup k = some v) :
    concreteAt pol v = true := by
  simp only [concreteAt, Bool.and_eq_true]
  exact ⟨wfKeys_iff.mp hw k (mem_keys_of_lookup hv) v hv,
    kindResolvedKeys_iff.mp hk k (mem_keys_of_lookup hv) v hv⟩

/-- The frames a merge of concrete operands reaches are concrete. -/
theorem Reaches.concreteAt {pol pol' : Bool} {a b a' b' : CompactTy}
    (h : Reaches pol a b pol' a' b') :
    concreteAt pol a = true → concreteAt pol b = true →
      concreteAt pol' a' = true ∧ concreteAt pol' b' = true := by
  induction h with
  | payload hv hw =>
    intro hga hgb
    exact ⟨concreteAt_of_keys (concrete_variant_keys hga).1 (concrete_variant_keys hga).2 hv,
      concreteAt_of_keys (concrete_variant_keys hgb).1 (concrete_variant_keys hgb).2 hw⟩
  | dom =>
    intro hga hgb
    exact ⟨(concrete_fun hga).1, (concrete_fun hgb).1⟩
  | cod =>
    intro hga hgb
    exact ⟨(concrete_fun hga).2.1, (concrete_fun hgb).2.1⟩
  | field hv hw _ ih =>
    intro hga hgb
    exact ih (concreteAt_of_keys (concrete_record_keys hga).1 (concrete_record_keys hga).2 hv)
      (concreteAt_of_keys (concrete_record_keys hgb).1 (concrete_record_keys hgb).2 hw)
  | trans _ _ ih1 ih2 =>
    intro hga hgb
    obtain ⟨h1, h2⟩ := ih1 hga hgb
    exact ih2 h1 h2

theorem mergeExact_of_mergeExtends {pol : Bool} {a b : CompactTy}
    (hga : concreteAt pol a = true) (hgb : concreteAt pol b = true)
    (hext : MergeExtends T pol a b) (hcar : CarriesThrough T pol a b)
    (hjoin : JoinsFrameFree pol a b) : MergeExact T pol a b :=
  ⟨exactAt_of_rootExtends (wellFormed_of_concreteAt hga) (wellFormed_of_concreteAt hgb) hext.1,
    fun pol' a' b' hr =>
      exactAt_of_rootExtends (wellFormed_of_concreteAt (hr.concreteAt hga hgb).1)
        (wellFormed_of_concreteAt (hr.concreteAt hga hgb).2) (hext.2 pol' a' b' hr),
    hcar, hjoin⟩

/-- **The merge is the least type** where its products extend: at every positive merge of two
products the merge reaches, each side extends from the join through its own rows (`Extends`) and
the parts both sides carry hold no function or variant (`JoinsFrameFree`), and at every negative
`compute` function merge it reaches, each side's codomain carries (`CarriesThrough`). -/
theorem merge_is_least_type_of_extends (pol : Bool) {Δ : List Binder} {a b : CompactTy}
    {u ta tb tm : Ty} (hga : concreteAt pol a = true) (hgb : concreteAt pol b = true)
    (hwu : u.WellFormed) (hou : OwnReads u) (hext : MergeExtends T pol a b)
    (hcar : CarriesThrough T pol a b) (hjoin : JoinsFrameFree pol a b)
    (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm))
    (h1 : bounds T Δ pol u ta) (h2 : bounds T Δ pol u tb) : bounds T Δ pol u tm :=
  merge_is_least_type pol hga hgb hwu hou (mergeExact_of_mergeExtends hga hgb hext hcar hjoin)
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

/-- A point reread through `ρ` has the primitive kinds at the element's paths that the point has. -/
theorem kindAt_reread (p : T.Point) (ρ : Nat → Loc) (π : Path) (l : Ty) :
    KindAt T (T.reread p ρ) π l ↔ KindAt T p π l := by
  have hp := fun b => T.prim_reread p ρ (0, π) b
  simp only [iterBinder, Loc.relocate] at hp
  exact kindAt_congr hp l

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
  intro Δ p _ hp hrows
  have hp' := inTypeIn_iff_holds.mp hp
  refine ⟨p, AgreeOn.refl _ p, inTypeIn_iff_holds.mpr (hf _ (fun e he => ?_) ?_)⟩
  · obtain ⟨σ, hσ, hpath⟩ := Ty.hasPath_of_mem_leaves hw he
    exact kindAt_of_shapeBelow hs hw [] hp'.1 e he σ hσ (hkeep σ hpath)
  · rwa [rowsHold_keepingAt_of_readsOnly
      (fun r hr q hq => Predicate.readsOnly_mono hkeep (hreads r hr q hq))] at hrows

/-- A coalesced position whose record slot is present is a product and nothing else. -/
theorem coalesce_record_shape {pol : Bool} {as : List Atom}
    {x : List (FieldKey × CompactTy) × List (List Predicate)}
    {va : Option (List (FieldKey × CompactTy))}
    {fa : Option (KindMerge × MergeTree (CompactTy × CompactTy))}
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

theorem mergeExtends_of_mergeKeeps {pol : Bool} {a b : CompactTy}
    (hga : concreteAt pol a = true) (hgb : concreteAt pol b = true) (h : MergeKeeps T pol a b) :
    MergeExtends T pol a b :=
  ⟨rootExtends_of_rootKeeps (wellFormed_of_concreteAt hga) (wellFormed_of_concreteAt hgb) h.1,
    fun pol' a' b' hr =>
      rootExtends_of_rootKeeps (wellFormed_of_concreteAt (hr.concreteAt hga hgb).1)
        (wellFormed_of_concreteAt (hr.concreteAt hga hgb).2) (h.2 pol' a' b' hr)⟩

/-- **The merge is the least type** where it drops no path of a product and each product's rows
are faithful. -/
theorem merge_is_least_type_of_keeps (pol : Bool) {Δ : List Binder} {a b : CompactTy}
    {u ta tb tm : Ty} (hga : concreteAt pol a = true) (hgb : concreteAt pol b = true)
    (hwu : u.WellFormed) (hou : OwnReads u) (hkeeps : MergeKeeps T pol a b)
    (hcar : CarriesThrough T pol a b) (hjoin : JoinsFrameFree pol a b)
    (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm))
    (h1 : bounds T Δ pol u ta) (h2 : bounds T Δ pol u tb) : bounds T Δ pol u tm :=
  merge_is_least_type_of_extends pol hga hgb hwu hou
    (mergeExtends_of_mergeKeeps hga hgb hkeeps) hcar hjoin ha hb hm h1 h2

/-! ## A decidable check of faithful rows -/

/-- Each row entails `t`'s range bounds and lifted refinements wherever every `Int` leaf of `t`
holds an integer. -/
def rowsFaithfulCheck (L : List (List Predicate)) (t : Ty) : Bool :=
  L.all fun r => locBoundEntails (t.intLeafPaths.map (0, ·)) r
    (t.leafBounds ++ t.liftedRefinements [])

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
  have hent := locBoundEntails_iff.mp (List.all_eq_true.mp h r hr)
  have hR : ∀ l ∈ t.intLeafPaths.map (0, ·), (T.numsOf p l).isSome = true := by
    intro l hl
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hl
    obtain ⟨⟨σ, l⟩, he, hl⟩ := List.mem_filterMap.mp hπ
    by_cases hc : inIntChain l = true
    · simp only [hc, if_true, Option.some.injEq] at hl
      subst hl
      have hint := prim_int_of_kindAt hc (hk _ he)
      simp [Theory.numsOf, Theory.binders, hint]
    · simp [hc] at hl
  have hcl : Predicate.classical (Predicate.readIn (T.atom p) (T.numsOf p)) = T.atom p := by
    rw [← T.atom_eq_readIn p]
    funext a
    exact T.classical_atom p a
  have hcoh : LocCoherent (Predicate.readIn (T.atom p) (T.numsOf p)) := by
    rw [← T.atom_eq_readIn p]
    exact T.locCoherent p
  have hD := hent (T.atom p) (T.numsOf p) hcoh hR (by rw [hcl]; exact hall)
  rw [hcl, Predicate.allHold_append, Bool.and_eq_true] at hD
  exact ⟨inBase_of_kindIn hk hD.1, hD.2⟩

/-! ## Locality

Where the join drops a path of a side, a value of the join extends to one of the side only if the
dropped paths can hold values of their own beside the kept ones. A local theory offers the point
that does. -/

theorem AgreeOn.symm {keep : Path → Bool} {p p' : T.Point} (h : AgreeOn T keep p p') :
    AgreeOn T keep p' p :=
  ⟨fun a ha => (h.1 a ha).symm, fun π hπ => ⟨fun b => ((h.2 π hπ).1 b).symm, (h.2 π hπ).2.symm⟩,
    h.binder.symm⟩

/-- Two points that read the kept paths alike read an atom reading only kept paths alike once both
are reread through the same binder locations. -/
theorem AgreeOn.atom_reread {keep : Path → Bool} {p p' : T.Point} (h : AgreeOn T keep p p')
    {ρ : Nat → Loc} (hρ : Loc.AtBinders ρ) (a : Predicate) (ha : a.readsOnly keep = true) :
    T.atom (T.reread p ρ) a = T.atom (T.reread p' ρ) a := by
  rw [T.atom_reread, T.atom_reread]
  refine h.atoms _ ?_
  simp only [Predicate.readsOnly, (Predicate.paths_relocate hρ a).2] at ha ⊢
  exact ha

/-- **Locality**: some point reads the paths `keep` holds as `p` does and the others as `q` does,
where `p` and `q` have the same binder point and read every atom that reads no path alike. -/
def _root_.CclFormal.Theory.Local (T : Theory) : Prop :=
  ∀ (keep : Path → Bool) (p q : T.Point), T.binder p = T.binder q →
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

theorem Predicate.asPath_of_asLoc : {e : Predicate} → {π : Path} → e.asLoc = some (0, π) →
    e.asPath = some π
  | .elem, π, h => by
    simp only [Predicate.asLoc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  | .proj a k, π, h => by
    simp only [Predicate.asLoc, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨r, σ⟩, hl, hr, rfl⟩ := h
    simp only at hr
    subst hr
    simp [Predicate.asPath, Predicate.asPath_of_asLoc hl]
  | .piBound _, _, h => by simp [Predicate.asLoc] at h
  | .var _, _, h | .litInt _, _, h | .litBool _, _, h | .litStr _, _, h | .litUnit, _, h
  | .unop _ _, _, h | .binop _ _ _, _, h | .app _ _, _, h | .lam _, _, h | .boundVar _, _, h
  | .cast _ _, _, h => by simp [Predicate.asLoc] at h

/-- A comparison atom about the element reads the path of its location. -/
theorem Predicate.mem_readPaths_of_boundLoc {a : Predicate} {π : Path} {n : Int}
    (h : a.boundLoc = some ((0, π), n)) : π ∈ a.readPaths := by
  match a, h with
  | .binop op x y, h =>
      dsimp only [Predicate.boundLoc] at h
      simp only [Predicate.readPaths, List.mem_append]
      by_cases hlg : op = "lt" ∨ op = "ge"
      · rw [if_pos hlg] at h
        obtain ⟨k, rfl⟩ : ∃ k, y = .litInt k := by
          cases y <;> first | exact ⟨_, rfl⟩ | exact nomatch h
        cases hx : x.asLoc with
        | none => rw [hx] at h; exact nomatch h
        | some l =>
            rw [hx] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .inl (Predicate.mem_readPaths_of_asPath (Predicate.asPath_of_asLoc hx))
      · rw [if_neg hlg] at h
        by_cases hg : op = "gt"
        · rw [if_pos hg] at h
          obtain ⟨k, rfl⟩ : ∃ k, x = .litInt k := by
            cases x <;> first | exact ⟨_, rfl⟩ | exact nomatch h
          cases hy : y.asLoc with
          | none => rw [hy] at h; exact nomatch h
          | some l =>
              rw [hy] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .inr (Predicate.mem_readPaths_of_asPath (Predicate.asPath_of_asLoc hy))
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

/-- A predicate reading only kept paths has the same truth under two readings that agree on every
atom other than a `not` that reads only kept paths. -/
theorem Predicate.truth_congr_readsOnly {keep : Path → Bool} {v w : Predicate → Bool}
    (hvw : ∀ a : Predicate, (∀ x, a ≠ .unop "not" x) → a.readsOnly keep = true → v a = w a) :
    (q : Predicate) → q.readsOnly keep = true → q.truth v = q.truth w
  | .binop op a b, h => by
    have hab : a.readsOnly keep = true ∧ b.readsOnly keep = true := by
      simpa [Predicate.readsOnly, Predicate.readPaths, List.all_append] using h
    have ha := Predicate.truth_congr_readsOnly hvw a hab.1
    have hb := Predicate.truth_congr_readsOnly hvw b hab.2
    unfold Predicate.truth
    split
    · rw [ha, hb]
    · split
      · rw [ha, hb]
      · exact hvw _ (fun _ hx => by cases hx) h
  | .unop op a, h => by
    have ha : a.readsOnly keep = true := by
      simpa [Predicate.readsOnly, Predicate.readPaths] using h
    by_cases hop : op = "not"
    · simp only [Predicate.truth, if_pos hop]
      rw [Predicate.truth_congr_readsOnly hvw a ha]
    · simp only [Predicate.truth, if_neg hop]
      exact hvw _ (fun _ hx => by injection hx with h1; exact hop h1) h
  | .elem, h | .var _, h | .piBound _, h | .litInt _, h | .litBool _, h | .litStr _, h
  | .litUnit, h | .proj _ _, h | .app _ _, h | .lam _, h | .boundVar _, h
  | .cast _ _, h => by
    simp only [Predicate.truth]
    exact hvw _ (fun _ hx => by cases hx) h

/-- The classical readings of two readings agree where they agree on every atom other than a
`not` that reads only kept paths. -/
theorem Predicate.classical_congr_readsOnly {keep : Path → Bool} {v w : Predicate → Bool}
    (hvw : ∀ a : Predicate, (∀ x, a ≠ .unop "not" x) → a.readsOnly keep = true → v a = w a)
    (q : Predicate) (h : q.readsOnly keep = true) :
    Predicate.classical v q = Predicate.classical w q := by
  cases q with
  | unop op a =>
    have ha : a.readsOnly keep = true := by
      simpa [Predicate.readsOnly, Predicate.readPaths] using h
    by_cases hop : op = "not"
    · simp only [Predicate.classical, if_pos hop]
      rw [Predicate.truth_congr_readsOnly hvw a ha]
    · simp only [Predicate.classical, if_neg hop]
      exact hvw _ (fun _ hx => by injection hx with h1; exact hop h1) h
  | _ => exact hvw _ (fun _ hx => by cases hx) h

/-- Two integer readings read a comparison atom alike where they agree at every location of the
element at a path the atom reads, and at every binder location. -/
theorem Predicate.boundIn_congr_readPaths {ns ns' : Loc → Option Int} (a : Predicate)
    (h0 : ∀ π ∈ a.readPaths, ns (0, π) = ns' (0, π)) (hb : ∀ k σ, ns (k + 1, σ) = ns' (k + 1, σ)) :
    a.boundIn ns = a.boundIn ns' := by
  apply Predicate.boundIn_congr
  rintro ⟨k, σ⟩ n hl
  have heq : ns (k, σ) = ns' (k, σ) := by
    cases k with
    | zero => exact h0 σ (Predicate.mem_readPaths_of_boundLoc hl)
    | succ k => exact hb k σ
  rw [heq]
  exact ⟨rfl, fun m m' h1 h2 => by rw [h1] at h2; cases h2; exact Iff.rfl⟩

/-- The free theory is local: a point's atoms, and its integers and primitive bases at the element's
paths, are independent. -/
theorem free_local : Theory.free.Local := by
  intro keep p q hbin hpq
  rcases p with ⟨⟨vp, np, pp⟩, hcp⟩
  rcases q with ⟨⟨vq, nq, pq⟩, hcq⟩
  have hnb' : ∀ k σ, np (k + 1, σ) = nq (k + 1, σ) := fun k σ =>
    congrArg (fun x : Theory.free.Point => x.1.2.1 (k, σ)) hbin
  let nr : Loc → Option Int := fun l => if l.1 = 0 ∧ keep l.2 = false then nq l else np l
  let pr : Loc → BaseTy → Bool := fun l => if l.1 = 0 ∧ keep l.2 = false then pq l else pp l
  let vr : Predicate → Bool := fun a => if a.readsOnly keep then vp a else vq a
  have hnrp : ∀ k σ, nr (k + 1, σ) = np (k + 1, σ) := fun k σ => by simp [nr]
  have hprp : ∀ k σ, pr (k + 1, σ) = pp (k + 1, σ) := fun k σ => by simp [pr]
  have hkeepPaths : ∀ a : Predicate, a.readsOnly keep = true → ∀ π ∈ a.readPaths,
      keep π = true := by
    intro a ha π hπ
    simp only [Predicate.readsOnly, List.all_eq_true] at ha
    exact ha π hπ
  have hdropPaths : ∀ a : Predicate, a.readsOnly (fun π => !keep π) = true → ∀ π ∈ a.readPaths,
      keep π = false := by
    intro a ha π hπ
    simp only [Predicate.readsOnly, List.all_eq_true] at ha
    simpa using ha π hπ
  -- An atom reading only kept paths reads as at `p`.
  have hp : ∀ a : Predicate, a.readsOnly keep = true →
      Predicate.readIn vr nr a = Predicate.readIn vp np a := by
    intro a ha
    simp only [Predicate.readIn, vr, ha, if_true]
    rw [Predicate.boundIn_congr_readPaths a (ns' := np)
      (fun π hπ => by simp [nr, hkeepPaths a ha π hπ]) hnrp]
  -- An atom other than a `not` that reads no path reads alike at `p` and `q`.
  have hpq' : ∀ a : Predicate, (∀ x, a ≠ .unop "not" x) → a.readPaths = [] →
      Predicate.readIn vp np a = Predicate.readIn vq nq a := by
    intro a hn ha
    have h : Predicate.classical (Predicate.readIn vp np) a =
        Predicate.classical (Predicate.readIn vq nq) a := hpq a ha
    rwa [Predicate.classical_eq _ hn, Predicate.classical_eq _ hn] at h
  -- An atom other than a `not` reading only dropped paths reads as at `q`.
  have hq : ∀ a : Predicate, (∀ x, a ≠ .unop "not" x) →
      a.readsOnly (fun π => !keep π) = true →
      Predicate.readIn vr nr a = Predicate.readIn vq nq a := by
    intro a hn ha
    by_cases hk : a.readsOnly keep = true
    · have hnil : a.readPaths = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro π hπ
        have h1 := hkeepPaths a hk π hπ
        rw [hdropPaths a ha π hπ] at h1
        cases h1
      rw [hp a hk]
      exact hpq' a hn hnil
    · simp only [Predicate.readIn, vr, hk, Bool.false_eq_true, if_false]
      rw [Predicate.boundIn_congr_readPaths a (ns' := nq)
        (fun π hπ => by simp [nr, hdropPaths a ha π hπ])
        (fun k σ => (hnrp k σ).trans (hnb' k σ))]
  -- The `==` atoms and the bounds at a path read that path alone, and read at a binder they read no
  -- path, so each location's are `p`'s or `q`'s.
  have hroot : ∀ a : Predicate, (∃ l, a.elemEquals = some l) ∨ (∃ n, a.elemBelow = some n) →
      a.readPaths = [[]] := by
    rintro a (⟨l, hl⟩ | ⟨n, hn⟩)
    · exact Predicate.readPaths_of_elemEquals hl
    · exact Predicate.readPaths_of_elemBelow hn
  have hnot : ∀ a : Predicate, (∃ l, a.elemEquals = some l) ∨ (∃ n, a.elemBelow = some n) →
      ∀ (loc : Loc) (x : Predicate), a.liftLoc loc ≠ .unop "not" x := by
    rintro a (⟨l, hl⟩ | ⟨n, hn⟩) loc x hx
    · rcases (Predicate.elemEquals_cases hl).2 with rfl | rfl <;>
        rw [Predicate.liftLoc_binop] at hx <;> cases hx
    · rcases Predicate.elemBelow_cases hn with rfl | rfl <;>
        rw [Predicate.liftLoc_binop] at hx <;> cases hx
  have hcoh : LocCoherent (Predicate.readIn vr nr) := by
    rintro ⟨k, π⟩
    cases k with
    | zero =>
        by_cases hk : keep π = true
        · refine (hcp (0, π)).congr fun a ha => ?_
          refine hp _ ?_
          show (a.lift π).readsOnly keep = true
          rw [Predicate.readsOnly_lift_of_root (hroot a ha)]
          exact hk
        · refine (hcq (0, π)).congr fun a ha => ?_
          refine hq _ (hnot a ha (0, π)) ?_
          show (a.lift π).readsOnly (fun σ => !keep σ) = true
          rw [Predicate.readsOnly_lift_of_root (hroot a ha)]
          simpa using hk
    | succ k =>
        refine (hcp (k + 1, π)).congr fun a _ => ?_
        refine hp _ ?_
        show (Predicate.atBinders k (a.lift π)).atBinder.readsOnly keep = true
        simp [Predicate.readsOnly, Predicate.readPaths_atBinder]
  have hbr : Theory.free.binder ⟨(vr, nr, pr), hcoh⟩ =
      Theory.free.binder ⟨(vp, np, pp), hcp⟩ := by
    rw [free_binder, free_binder]
    apply Subtype.ext
    dsimp only
    refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun l => hnrp l.1 l.2)
      (funext fun l => hprp l.1 l.2))
    have : a.atBinder.readsOnly keep = true := by
      simp [Predicate.readsOnly, Predicate.readPaths_atBinder]
    simp only [vr, this, if_true]
  refine ⟨⟨(vr, nr, pr), hcoh⟩, ⟨fun a ha => ?_, fun π hπ => ?_, hbr⟩,
    ⟨fun a ha => ?_, fun π hπ => ?_, hbr.trans hbin⟩⟩
  · exact Predicate.classical_congr_readsOnly (fun b _ hb => hp b hb) a ha
  · refine ⟨fun b => ?_, ?_⟩ <;> simp [Theory.free, nr, pr, hπ]
  · exact Predicate.classical_congr_readsOnly (fun b hn hb => hq b hn hb) a ha
  · have hk : keep π = false := by simpa using hπ
    refine ⟨fun b => ?_, ?_⟩ <;> simp [Theory.free, nr, pr, hk]

/-- The hypothesis of one side of a positive merge of products in a local theory: the side's rows
are faithful, no conjunct of a row reads both a path the join `tm` keeps and one it drops, and in
every context each row's dropped conjuncts, read in the context, hold at some point. Given a point
whose binders hold values of the context, that point has its binder point, reads the atoms that read
no path as it does, and gives the side's dropped leaves their kinds. -/
def SideLocal (T : Theory) (L : List (List Predicate)) (t tm : Ty) : Prop :=
  RowsFaithful T L t ∧
    (∀ r ∈ L, ∀ c ∈ r,
      c.readsOnly tm.hasPath = true ∨ c.readsOnly (fun π => !tm.hasPath π) = true) ∧
    ∀ r ∈ L, ∀ (Δ : List Binder) (p : T.Point), T.inBinders p Δ →
      ∃ q : T.Point, T.binder p = T.binder q ∧
        (∀ a : Predicate, a.readPaths = [] → T.atom p a = T.atom q a) ∧
        (∀ e ∈ t.leaves [], tm.hasPath e.1 = false → KindAt T q e.1 e.2) ∧
        ∀ c ∈ r, c.readsOnly tm.hasPath = false →
          c.holds (T.atom (T.reread q (ctxLoc Δ))) = true

/-- In a local theory, a side extends from the join where its hypothesis holds: a value of the join
satisfying a row's kept conjuncts is read at the kept paths, and the point satisfying the row's
dropped conjuncts at the dropped ones. -/
theorem extends_of_local {ta tm : Ty} {L : List (List Predicate)} (hloc : T.Local)
    (hw : ta.WellFormed) (hs : ShapeBelow ta tm) (h : SideLocal T L ta tm) : Extends T tm ta L := by
  obtain ⟨hf, hcross, hsat⟩ := h
  intro Δ p hΔ hp hrows
  have hρ := ctxLoc_atBinders Δ
  simp only [rowsHold, List.any_eq_true] at hrows
  obtain ⟨r0, hr0, hall⟩ := hrows
  obtain ⟨q, hbq, hpq, hkq, hdq⟩ := hsat r0 hr0 Δ p hΔ
  obtain ⟨r, hrp, hrq⟩ := hloc tm.hasPath p q hbq hpq
  refine ⟨r, hrp.symm, inTypeIn_iff_holds.mpr (hf _ (fun e he => ?_) ?_)⟩
  · rw [kindAt_reread]
    cases hkeep : tm.hasPath e.1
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
      rw [Predicate.holds_congr_readsOnly
        (v := keepingAt tm.hasPath (T.atom (T.reread p (ctxLoc Δ))))
        (w := T.atom (T.reread p (ctxLoc Δ))) (fun a ha => by simp [keepingAt, ha]) c hk] at h1
      rw [Predicate.holds_congr_readsOnly (fun a ha => hrp.atom_reread hρ a ha) c hk]
      exact h1
    · have hd := (hcross r0 hr0 c hc).resolve_left hk
      rw [Predicate.holds_congr_readsOnly (fun a ha => hrq.atom_reread hρ a ha) c hd]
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
theorem merge_is_least_type_of_local (pol : Bool) {Δ : List Binder} {a b : CompactTy}
    {u ta tb tm : Ty} (hloc : T.Local) (hga : concreteAt pol a = true)
    (hgb : concreteAt pol b = true) (hwu : u.WellFormed) (hou : OwnReads u)
    (hlocal : MergeLocal T pol a b) (hcar : CarriesThrough T pol a b)
    (hjoin : JoinsFrameFree pol a b)
    (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm))
    (h1 : bounds T Δ pol u ta) (h2 : bounds T Δ pol u tb) : bounds T Δ pol u tm := by
  refine merge_is_least_type_of_extends pol hga hgb hwu hou
    ⟨rootExtends_of_rootLocal hloc (wellFormed_of_concreteAt hga) (wellFormed_of_concreteAt hgb)
      hlocal.1, fun pol' a' b' hr => ?_⟩ hcar hjoin ha hb hm h1 h2
  exact rootExtends_of_rootLocal hloc (wellFormed_of_concreteAt (hr.concreteAt hga hgb).1)
    (wellFormed_of_concreteAt (hr.concreteAt hga hgb).2) (hlocal.2 pol' a' b' hr)

/-! ## Where a negative `compute` merge carries its codomains

At a negative merge of two `compute` slots, each side's codomain is the meet of its operands'
codomains, each conditioned on its own domain's description (`conditionedOperand`). A bound below
that codomain with the binder in the side's domain `D` is one with the binder in the merged domain
`Dm` (`Carries`) where the side satisfies two conditions (`SideCarries`):

- Each operand's codomain holds no function or variant (`FrameFree`). The structural part of the
  bound then reads no binder context (`StructurallyBelow.reframe`).
- Where an operand's domain description holds at a point of `Dm`, the point lies in `D`.

Where the binder lies in `D`, the bound holds as given. Elsewhere in `Dm`, the second condition
holds of the binder's value reread where the context holds the binder references outside it, and
makes every operand's condition false there, so each conditioned refinement holds
(`RefinementsHoldAt`).
`conditioned` releases every range to `Int`, so the codomain has no range leaf, and the bound's
leaves lie in the codomain's (`StructurallyBelow.inLeaves`). -/

/-- Conditioning a frame-free position releases its ranges. -/
theorem frameFree_conditioned (g : Predicate) {c : CompactTy} (h : FrameFree true c) :
    FrameFree false (conditioned g c) := by
  induction h generalizing g with
  | @mk as r cc wd _ _ ih =>
    simp only [conditioned, conditionedVariant, conditionedFn]
    refine .mk ?_ ?_
    · intro _ α hα n
      obtain ⟨β, -, rfl⟩ := List.mem_map.mp hα
      cases β <;> simp [releaseRange]
    · intro m L hm k v hv
      rcases r with _ | ⟨m0, L0⟩
      · simp [conditionedRecord] at hm
      · simp only [conditionedRecord, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -⟩ := hm
        rw [lookup_conditionedFields] at hv
        obtain ⟨v0, hv0, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact ih m0 L0 rfl k v0 hv0 _

theorem frameFree_foldOps {ranges : Bool} (pol : Bool) (f : CompactTy × CompactTy → CompactTy) :
    (t : MergeTree (CompactTy × CompactTy)) → (∀ x ∈ t.leaves, FrameFree ranges (f x)) →
      FrameFree ranges (foldOps pol f t)
  | .leaf x, h => by
    rw [foldOps]
    exact h x (by simp [MergeTree.leaves])
  | .node l r, h => by
    rw [foldOps]
    exact frameFree_merge pol
      (frameFree_foldOps pol f l fun x hx => h x (by simp [MergeTree.leaves, hx]))
      (frameFree_foldOps pol f r fun x hx => h x (by simp [MergeTree.leaves, hx]))

theorem prim_int_of_inLeaf_chain {p : T.Point} {π : Path} {x : Ty} (hc : inIntChain x = true)
    (h : T.inLeaf p π x) : T.prim p π .int := by
  cases x with
  | base b => cases b <;> simp_all [inIntChain, Theory.inLeaf]
  | uintRange n => exact h.1
  | _ => simp [inIntChain] at hc

/-- A value in the leaves of a type is in the leaves of a type structurally above it that has no
function, variant or range leaf: the two relate leaf by leaf, an `Int`-chain leaf above any leaf of
the chain. -/
theorem _root_.CclFormal.StructurallyBelow.inLeaves {Δ : List Binder} {m : Option Path} {x y : Ty}
    (h : StructurallyBelow T Δ m x y) (p : T.Point) :
    Ty.FrameFree false y → ∀ π, (∀ e ∈ x.leaves π, T.inLeaf p e.1 e.2) →
      ∀ e ∈ y.leaves π, T.inLeaf p e.1 e.2 := by
  induction h with
  | base b => intro _ _ hx; exact hx
  | @chain Δ m x y hx' hy' =>
    intro hy π hx e he
    rw [Ty.leaves_of_inIntChain hx'] at hx
    rw [Ty.leaves_of_inIntChain hy', List.mem_singleton] at he
    subst he
    have hpx := prim_int_of_inLeaf_chain hx' (hx (π, x) (by simp))
    cases y with
    | base b => cases b <;> simp_all [inIntChain, Theory.inLeaf]
    | uintRange n => cases hy with | uintRange _ hn => cases hn
    | _ => simp [inIntChain] at hy'
  | dataSource s => intro _ _ hx; exact hx
  | txn => intro _ _ hx; exact hx
  | fnCompute => intro hy; cases hy
  | fnData => intro hy; cases hy
  | @tuple Δ m x y a b hx' hy' hlen _ ih =>
    intro hy π hx e he
    have hb := hy.peel_fst
    rw [hy'] at hb
    rw [Ty.leaves_peel π x, hx'] at hx
    rw [Ty.leaves_peel π y, hy'] at he
    cases hb with
    | tuple hts =>
      obtain ⟨j, t1, hj, he'⟩ := Ty.mem_leavesSeq.mp he
      have hja : j < a.length := by
        rw [hlen]
        exact (List.getElem?_eq_some_iff.mp hj).1
      exact ih j a[j] t1 (List.getElem?_eq_getElem hja) hj (hts t1 (List.mem_of_getElem? hj)) _
        (fun e' he'' => hx e' (Ty.mem_leavesSeq.mpr ⟨j, a[j], List.getElem?_eq_getElem hja, he''⟩))
        e he'
  | @tupleOpen Δ m x y a b hx' hy' hlen _ ih =>
    intro hy π hx e he
    have hb := hy.peel_fst
    rw [hy'] at hb
    rw [Ty.leaves_peel π x, hx'] at hx
    rw [Ty.leaves_peel π y, hy'] at he
    cases hb with
    | openTuple hts =>
      obtain ⟨j, t1, hj, he'⟩ := Ty.mem_leavesSeq.mp he
      have hja : j < a.length :=
        Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 hlen
      exact ih j a[j] t1 (List.getElem?_eq_getElem hja) hj (hts t1 (List.mem_of_getElem? hj)) _
        (fun e' he'' => hx e' (Ty.mem_leavesSeq.mpr ⟨j, a[j], List.getElem?_eq_getElem hja, he''⟩))
        e he'
  | @openTuple Δ m x y a b hx' hy' hlen _ ih =>
    intro hy π hx e he
    have hb := hy.peel_fst
    rw [hy'] at hb
    rw [Ty.leaves_peel π x, hx'] at hx
    rw [Ty.leaves_peel π y, hy'] at he
    cases hb with
    | openTuple hts =>
      obtain ⟨j, t1, hj, he'⟩ := Ty.mem_leavesSeq.mp he
      have hja : j < a.length :=
        Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 hlen
      exact ih j a[j] t1 (List.getElem?_eq_getElem hja) hj (hts t1 (List.mem_of_getElem? hj)) _
        (fun e' he'' => hx e' (Ty.mem_leavesSeq.mpr ⟨j, a[j], List.getElem?_eq_getElem hja, he''⟩))
        e he'
  | @record Δ m x y a b hx' hy' hsome _ ih =>
    intro hy π hx e he
    have hb := hy.peel_fst
    rw [hy'] at hb
    rw [Ty.leaves_peel π x, hx'] at hx
    rw [Ty.leaves_peel π y, hy'] at he
    cases hb with
    | record hfs =>
      obtain ⟨n, t1, hmem, he'⟩ := Ty.mem_leavesFields.mp he
      obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.mp (hsome n t1 hmem)
      exact ih n t0 t1 hmem ht0 (hfs (n, t1) hmem) _
        (fun e' he'' => hx e' (Ty.mem_leavesFields.mpr ⟨n, t0, lookupBy_mem ht0, he''⟩)) e he'
  | variant => intro hy; cases hy
  | refinedL _ _ ih => intro hy π hx; exact ih hy π hx
  | refinedR _ _ ih =>
    intro hy π hx
    cases hy with
    | refined hb => exact ih hb π hx

/-- The point satisfies, at `π`, every refinement a position states: its refinement slot, one of
its rows, and its fields' refinements, each at the field's path and its part's point. -/
inductive RefinementsHoldAt (T : Theory) : T.Point → Path → CompactTy → Prop where
  | mk {p : T.Point} {π : Path} {as : List Atom}
      {r : Option (List (FieldKey × CompactTy) × List (List Predicate))}
      {v : Option (List (FieldKey × CompactTy))}
      {f : Option (KindMerge × MergeTree (CompactTy × CompactTy))} {c : Option (List Predicate)}
      {wd : Option TupleWidth} :
      Predicate.allHold (readAtPath T p π) (c.getD []) = true →
      (∀ m L, r = some (m, L) → rowsHold (readAtPath T p π) L = true) →
      (∀ m L, r = some (m, L) → ∀ k w, m.lookup k = some w →
        RefinementsHoldAt T (partPoint T p π k) (π ++ [k]) w) →
      RefinementsHoldAt T p π (.mk as r v f c wd)

/-- A part's point holds the product's values in its leaves. -/
theorem inLeaf_partPoint {p : T.Point} {π : Path} {k : FieldKey} {σ : Path} {l : Ty} :
    T.inLeaf (partPoint T p π k) σ l ↔ T.inLeaf p σ l := by
  cases k with
  | idx i => exact Theory.inLeaf_reread _ _ _ _
  | name _ => exact Iff.rfl

/-- A predicate weakened for a product's part at `k` holds at the part's point as the predicate
does at the product's point. -/
theorem holds_weakenAt_partPoint (p : T.Point) (π : Path) (k : FieldKey) (g : Predicate) :
    (g.weakenAt k).holds (T.atom (partPoint T p π k)) = g.holds (T.atom p) := by
  cases k with
  | name _ => rfl
  | idx i =>
    have hv : T.atom (T.reread p (Loc.telescope π i)) =
        fun a => T.atom p (a.relocate (Loc.telescope π i)) := funext (T.atom_reread p _)
    simp only [partPoint, Predicate.weakenAt]
    rw [hv, ← Predicate.holds_relocate, Predicate.relocate_telescope_weakenBy]

theorem Predicate.readPaths_weakenAt (k : FieldKey) (g : Predicate) :
    (g.weakenAt k).readPaths = g.readPaths := by
  cases k with
  | idx i => exact Predicate.readPaths_weakenBy i g
  | name _ => rfl

/-- `not g or q` holds at a point where `g`, which reads no path of the value, fails. -/
theorem holds_implies_of_not {p : T.Point} {g : Predicate} (hg : g.holds (T.atom p) = false)
    (hgr : g.readPaths = []) (π : Path) (q : Predicate) :
    (Predicate.implies g q).holds (readAtPath T p π) = true := by
  have hn : readAtPath T p π (.unop "not" g) = true := by
    simp only [readAtPath]
    rw [Predicate.lift_of_readPaths_nil π (.unop "not" g)
      (by simpa [Predicate.readPaths] using hgr), T.atom_not, hg]
    rfl
  simp only [Predicate.implies, Predicate.holds]
  simp [hn]

/-- A conditioned position's refinements hold wherever its condition fails. -/
theorem refinementsHoldAt_conditioned {p : T.Point} {g : Predicate}
    (hg : g.holds (T.atom p) = false) (hgr : g.readPaths = []) {c : CompactTy}
    (h : FrameFree true c) :
    wellFormed c = true → ∀ π, RefinementsHoldAt T p π (conditioned g c) := by
  induction h generalizing p g with
  | @mk as r cc wd _ _ ih =>
    intro hw π
    simp only [conditioned, conditionedVariant, conditionedFn]
    refine .mk ?_ ?_ ?_
    · rcases cc with _ | ps
      · rfl
      · simp only [Option.map_some, Option.getD_some]
        rw [Predicate.allHold_iff]
        intro q hq
        obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq
        exact holds_implies_of_not hg hgr π q'
    · intro m L hm
      rcases r with _ | ⟨m0, L0⟩
      · simp [conditionedRecord] at hm
      · simp only [conditionedRecord, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨-, -, hLne, -⟩ := wellFormed_record_parts hw
        obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil L0 hLne
        refine rowsHold_iff.mpr ⟨r0.map (Predicate.implies g), List.mem_map.mpr ⟨r0, hr0, rfl⟩, ?_⟩
        rw [Predicate.allHold_iff]
        intro q hq
        obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq
        exact holds_implies_of_not hg hgr π q'
    · intro m L hm k w hkw
      rcases r with _ | ⟨m0, L0⟩
      · simp [conditionedRecord] at hm
      · simp only [conditionedRecord, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -⟩ := hm
        rw [lookup_conditionedFields] at hkw
        obtain ⟨w0, hw0, rfl⟩ := Option.map_eq_some_iff.mp hkw
        obtain ⟨hwk, -, -, -⟩ := wellFormed_record_parts hw
        exact ih m0 L0 rfl k w0 hw0 ((holds_weakenAt_partPoint p π k g).trans hg)
          ((Predicate.readPaths_weakenAt k g).trans hgr)
          (wfKeys_iff.mp hwk k (mem_keys_of_lookup hw0) w0 hw0) (π ++ [k])

/-- A negative merge's refinement slot is its operands' slots united. -/
theorem mergeSlot_neg (s1 : Bool) (w1 : Option ChainRank) (c1 : Option (List Predicate))
    (s2 : Bool) (w2 : Option ChainRank) (c2 : Option (List Predicate)) :
    mergeSlot false s1 w1 c1 s2 w2 c2 = mergeRefinements false c1 c2 := by
  have hw : ∀ (own other : Option ChainRank) (c : Option (List Predicate)),
      widenSlot false own other c = c := by
    intro own other c
    rcases c with _ | q
    · rfl
    · rcases own with _ | _ | n <;> rcases other with _ | _ | m <;> rfl
  simp only [mergeSlot, contributed, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    if_false, hw]

/-- A negative merge's refinements hold where both operands' do. -/
theorem refinementsHoldAt_merge {p : T.Point} {π : Path} {a : CompactTy}
    (ha : RefinementsHoldAt T p π a) :
    ∀ {b : CompactTy}, RefinementsHoldAt T p π b → RefinementsHoldAt T p π (merge false a b) := by
  induction ha with
  | @mk p π as1 r1 v1 f1 c1 wd1 hc1 hrows1 hf1 ih =>
    intro b hb
    cases hb with
    | @mk _ _ as2 r2 v2 f2 c2 wd2 hc2 hrows2 hf2 =>
      rw [merge.eq_def]
      refine .mk ?_ ?_ ?_
      · rw [mergeSlot_neg]
        rcases c1 with _ | P <;> rcases c2 with _ | Q
        · rfl
        · exact hc2
        · exact hc1
        · rw [allHold_mergeRefinements]
          simp only [Option.getD_some] at hc1 hc2
          simp [hc1, hc2]
      · intro m L hm
        rcases r1 with _ | ⟨m1, L1⟩ <;> rcases r2 with _ | ⟨m2, L2⟩
        · cases hm
        · exact hrows2 m L hm
        · exact hrows1 m L hm
        · simp only [Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨-, rfl⟩ := hm
          rw [rowsHold_mergeRows]
          simp only [Bool.false_eq_true, if_false, Bool.and_eq_true]
          exact ⟨rowsHold_mono (keepingAt_ge _ _) (hrows1 _ _ rfl),
            rowsHold_mono (keepingAt_ge _ _) (hrows2 _ _ rfl)⟩
      · intro m L hm k w hkw
        rcases r1 with _ | ⟨m1, L1⟩ <;> rcases r2 with _ | ⟨m2, L2⟩
        · cases hm
        · exact hf2 m L hm k w hkw
        · exact hf1 m L hm k w hkw
        · simp only [Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, -⟩ := hm
          have hk : (mergeKeyed false false m1 m2).lookup k = some w := hkw
          rw [mergeKeyed_lookup] at hk
          rcases h1 : m1.lookup k with _ | w1 <;> rcases h2 : m2.lookup k with _ | w2 <;>
            rw [h1, h2] at hk
          · cases hk
          · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at hk
            subst hk
            exact hf2 _ _ rfl k _ h2
          · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at hk
            subst hk
            exact hf1 _ _ rfl k _ h1
          · simp only [Option.some.injEq] at hk
            subst hk
            exact ih _ _ rfl k w1 h1 (hf2 _ _ rfl k w2 h2)

theorem refinementsHoldAt_foldOps {p : T.Point} {π : Path} (f : CompactTy × CompactTy → CompactTy) :
    (t : MergeTree (CompactTy × CompactTy)) → (∀ x ∈ t.leaves, RefinementsHoldAt T p π (f x)) →
      RefinementsHoldAt T p π (foldOps false f t)
  | .leaf x, h => by
    rw [foldOps]
    exact h x (by simp [MergeTree.leaves])
  | .node l r, h => by
    rw [foldOps]
    exact refinementsHoldAt_merge
      (refinementsHoldAt_foldOps f l fun x hx => h x (by simp [MergeTree.leaves, hx]))
      (refinementsHoldAt_foldOps f r fun x hx => h x (by simp [MergeTree.leaves, hx]))

/-- A product's field at `k` has its leaves among the product's, at `π ++ [k]`. -/
theorem leaves_productAt {p : T.Point} {π : Path} {base : Ty}
    (hl : ∀ e ∈ base.leaves π, T.inLeaf p e.1 e.2) {k : FieldKey} {t : Ty}
    (hkt : productAt base k = some t) : ∀ e ∈ t.leaves (π ++ [k]), T.inLeaf p e.1 e.2 := by
  intro e he
  cases base with
  | tuple ts | openTuple ts =>
    cases k with
    | name n => cases hkt
    | idx i => exact hl e (Ty.mem_leavesSeq.mpr ⟨i, t, hkt, by simpa using he⟩)
  | record fs =>
    cases k with
    | idx i => cases hkt
    | name n =>
      exact hl e (Ty.mem_leavesFields.mpr ⟨n, t, lookupBy_mem ((lookupBy_eq_lookup fs n).trans hkt),
        he⟩)
  | _ => cases hkt

/-- A materialization's values are those in its leaves that satisfy the position's refinements. -/
theorem holdsAt_of_refinementsHoldAt {p : T.Point} {π : Path} {c : CompactTy}
    (h : RefinementsHoldAt T p π c) :
    ∀ {pol : Bool} {ty : Ty}, keysUnique c = true → coalesce pol c = .ok (some ty) →
      (∀ e ∈ ty.leaves π, T.inLeaf p e.1 e.2) → HoldsAt T p π ty := by
  induction h with
  | @mk p π as r v f c wd hc hrows _ ih =>
    intro pol ty hku hco hl
    rcases coalesce_shape pol hco with ⟨-, rfl, rfl, rfl⟩ | ⟨rfl, ⟨⟨m, L⟩, rfl⟩, rfl, rfl⟩
      | ⟨rfl, rfl, ⟨m, rfl⟩, rfl⟩ | ⟨rfl, rfl, rfl, ⟨g, rfl⟩⟩
    · obtain ⟨t, hs, rfl, hnr, -⟩ := coalesce_atoms_ok pol hco
      rw [leaves_attachRefinements] at hl
      refine (holdsAt_attach hnr c).mpr ⟨⟨hl, ?_⟩, hc⟩
      obtain ⟨⟨α, -, rfl⟩, -⟩ := atomShapes_singleton hs
      cases α <;> rfl
    · obtain ⟨hnd, hkf⟩ := (keysUnique_iff.mp hku).1 m L rfl
      obtain ⟨base, rfl, hnr, hne, hkind, -, hbw, hnp, -⟩ := coalesce_record_view pol hnd hco
      rw [withRows, attachRefinements_attachRefinements hnr] at hl ⊢
      rw [leaves_attachRefinements] at hl
      refine (holdsAt_attach hnr _).mpr ⟨?_, ?_⟩
      · refine (holdsAt_product (productKind_isSome_of_keys hne hkind) hnp).mpr fun k t hkt => ?_
        obtain ⟨w, hw, hcw⟩ := hbw k t hkt
        exact ih m L rfl k w hw ((keysUniqueFields_iff m).mp hkf (k, w) (mem_of_lookup hw)) hcw
          fun e he => inLeaf_partPoint.mpr (leaves_productAt hl hkt e he)
      · simp only [Option.getD_some, Predicate.allHold_append, Bool.and_eq_true]
        exact ⟨rowsRefinements_of_rowsHold (rowsHold_mono (keepingAt_ge _ _) (hrows m L rfl)), hc⟩
    · obtain ⟨hnd, -⟩ := (keysUnique_iff.mp hku).2.1 m rfl
      obtain ⟨base, rfl, hnr, hvar, -⟩ := coalesce_variant_view pol hnd hco
      obtain ⟨tags, rfl⟩ := isVariant_ex hvar
      exact (holdsAt_attach hnr c).mpr ⟨holdsAt_variant p π tags, hc⟩
    · obtain ⟨n, k, d, e, rfl⟩ := coalesce_fn_view pol hco
      exact (holdsAt_attach rfl c).mpr ⟨holdsAt_fn p π n k d e, hc⟩

/-- The conditions under which one side of a negative merge of two `compute` slots carries its
codomain, with the side's operands `t`, its domain `d` and the merged domain `dm`: each operand's
codomain holds no function or variant, and where an operand's domain description holds at a point
of `dm`, the point lies in `d`. -/
def SideCarries (T : Theory) (t : MergeTree (CompactTy × CompactTy)) (d dm : Ty) : Prop :=
  ∀ x ∈ t.leaves, FrameFree true x.2 ∧
    ∀ q : T.Point, T.inType q dm → Predicate.allHold (T.atom q) (description x.1) = true →
      T.inType q d

/-- **A side carries its codomain** from its domain to the merged domain where `SideCarries`
holds. -/
theorem carries_of_sideCarries {t : MergeTree (CompactTy × CompactTy)} {D Dm C : Ty}
    (hw : ∀ x ∈ t.leaves, wellFormed x.1 = true ∧ wellFormed x.2 = true)
    (hside : SideCarries T t D Dm)
    (hC : coalesce false (opsCodomain false .compute t) = .ok (some C)) : Carries T D Dm C := by
  rw [opsCodomain_eq_foldOps] at hC
  have hop : ∀ x, codomainOperand false .compute x = conditionedOperand x.1 x.2 := fun x => by
    simp [codomainOperand]
  have hku : keysUnique (foldOps false (codomainOperand false .compute) t) = true :=
    keysUnique_foldOps false _ t fun x hx => keysUnique_codomainOperand false .compute
      (keysUnique_of_wellFormed _ _ (Nat.lt_succ_self _) (hw x hx).2)
  have hffC : Ty.FrameFree true C := by
    refine frameFree_coalesce (frameFree_foldOps false _ t fun x hx => ?_) hku hC
    rw [hop]
    unfold conditionedOperand
    split
    · exact (hside x hx).1
    · exact (frameFree_conditioned _ (hside x hx).1).ranges
  intro Δ u _ hsub
  refine ⟨hsub.1.reframe hffC _ _, fun p hp hu hur => ?_⟩
  -- A function binder's type does not change where the context reads a binder reference.
  have hre : ∀ d d' s : Ty, s.refinementsIn (.dom d :: Δ) = s.refinementsIn (.dom d' :: Δ) :=
    fun d d' s => by simp only [Ty.refinementsIn, ctxLoc_dom]
  by_cases hin : T.inTypeIn (T.binder p) Δ D
  · obtain ⟨hC, hCr⟩ := hsub.2 p ⟨hin, hp.2⟩ hu (by rw [hre D Dm]; exact hur)
    exact ⟨hC, by rw [hre Dm D]; exact hCr⟩
  -- Outside `D`, every operand's condition fails at the point reading the binder references where
  -- the context holds them, whose binder reads the context outside the function binder.
  let p' := T.reread p (Loc.cons (ctxLoc Δ))
  let q := T.reread (T.binder p) (ctxLoc Δ)
  have hag := Theory.agree_binder_reread (ctxLoc_atBinders Δ) p
  have hq : T.inType q Dm := inTypeIn_iff_holds.mp hp.1
  have hnq : ¬ T.inType q D := fun h => hin (inTypeIn_iff_holds.mpr h)
  have hfail : ∀ x ∈ t.leaves, binderFacts x.1 ≠ [] ∧
      (andAll (binderFacts x.1)).holds (T.atom p') = false := by
    intro x hx
    have hd : Predicate.allHold (T.atom q) (description x.1) = false := by
      cases h : Predicate.allHold (T.atom q) (description x.1)
      · rfl
      · exact absurd ((hside x hx).2 _ hq h) hnq
    have hne : binderFacts x.1 ≠ [] := by
      intro h0
      rw [binderFacts, List.map_eq_nil_iff] at h0
      rw [h0] at hd
      simp [Predicate.allHold] at hd
    refine ⟨hne, ?_⟩
    have hv : (fun a => T.atom p' a.atBinder) = T.atom q :=
      funext fun a => (T.atom_binder p' a).symm.trans (hag.1 a)
    rw [holds_andAll _ _ hne, binderFacts, Predicate.allHold_atBinder, hv]
    exact hd
  have hcond : ∀ x ∈ t.leaves,
      codomainOperand false .compute x = conditioned (andAll (binderFacts x.1)) x.2 := by
    intro x hx
    rw [hop]
    unfold conditionedOperand
    split
    · rename_i h
      exact absurd h (hfail x hx).1
    · rfl
  have hffC' : Ty.FrameFree false C := by
    refine frameFree_coalesce (frameFree_foldOps false _ t fun x hx => ?_) hku hC
    rw [hcond x hx]
    exact frameFree_conditioned _ (hside x hx).1
  have hrh : RefinementsHoldAt T p' [] (foldOps false (codomainOperand false .compute) t) :=
    refinementsHoldAt_foldOps _ t fun x hx => by
      rw [hcond x hx]
      exact refinementsHoldAt_conditioned (hfail x hx).2
        (readPaths_andAll _ (readPaths_binderFacts x.1)) (hside x hx).1 (hw x hx).2 []
  have hC' := holdsAt_of_refinementsHoldAt hrh hku hC
    (hsub.1.inLeaves p' hffC' [] ((Theory.inBase_reread p _ u).mpr hu))
  refine ⟨(Theory.inBase_reread p _ C).mp hC'.1, ?_⟩
  rw [Ty.refinementsIn, ctxLoc_dom, ← Theory.allHold_reread]
  exact hC'.2

/-- The conditions under which a merge carries its codomains at its root: at a negative merge of
two `compute` slots, each side's (`SideCarries`). Every other merge asks nothing. -/
def CodomainsCarry (T : Theory) (pol : Bool) (a b : CompactTy) : Prop :=
  match a, b with
  | .mk _ _ _ (some (.compute, t₁)) _ _, .mk _ _ _ (some (.compute, t₂)) _ _ =>
    pol = false → ∀ D₁ D₂ Dm : Ty,
      coalesce true (opsDomain true t₁) = .ok (some D₁) →
      coalesce true (opsDomain true t₂) = .ok (some D₂) →
      coalesce true (merge true (opsDomain true t₁) (opsDomain true t₂)) = .ok (some Dm) →
      SideCarries T t₁ D₁ Dm ∧ SideCarries T t₂ D₂ Dm
  | _, _ => True

theorem carriesAt_of_codomainsCarry {pol : Bool} {a b : CompactTy} (hwa : wellFormed a = true)
    (hwb : wellFormed b = true) (h : CodomainsCarry T pol a b) : CarriesAt T pol a b := by
  obtain ⟨as, ra, va, fa, ca, wda⟩ := a
  obtain ⟨bs, rb, vb, fb, cb, wdb⟩ := b
  rcases fa with _ | ⟨ka, t₁⟩
  · trivial
  rcases fb with _ | ⟨kb, t₂⟩
  · cases ka <;> trivial
  cases ka <;> cases kb <;> try trivial
  intro hpol D₁ C₁ D₂ C₂ Dm hD₁ hC₁ hD₂ hC₂ hDm
  obtain ⟨hs₁, hs₂⟩ := h hpol D₁ D₂ Dm hD₁ hD₂ hDm
  exact ⟨carries_of_sideCarries (wellFormed_fn_slot hwa).2 hs₁ hC₁,
    carries_of_sideCarries (wellFormed_fn_slot hwb).2 hs₂ hC₂⟩

/-- The positions a merge of concrete operands reaches are concrete. -/
theorem Inside.concreteAt {pol pol' : Bool} {a b a' b' : CompactTy}
    (h : Inside pol a b pol' a' b') :
    concreteAt pol a = true → concreteAt pol b = true →
      concreteAt pol' a' = true ∧ concreteAt pol' b' = true := by
  induction h with
  | refl => exact fun hga hgb => ⟨hga, hgb⟩
  | field hv hw _ ih =>
    intro hga hgb
    exact ih (concreteAt_of_keys (concrete_record_keys hga).1 (concrete_record_keys hga).2 hv)
      (concreteAt_of_keys (concrete_record_keys hgb).1 (concrete_record_keys hgb).2 hw)
  | frame hr _ ih =>
    intro hga hgb
    obtain ⟨h1, h2⟩ := hr.concreteAt hga hgb
    exact ih h1 h2

/-- **The merge carries its codomains** wherever `CodomainsCarry` holds at every position it
reaches. -/
theorem carriesThrough_of_codomainsCarry {pol : Bool} {a b : CompactTy}
    (hga : concreteAt pol a = true) (hgb : concreteAt pol b = true)
    (h : ∀ pol' a' b', Inside pol a b pol' a' b' → CodomainsCarry T pol' a' b') :
    CarriesThrough T pol a b := fun _ _ _ hi =>
  carriesAt_of_codomainsCarry (wellFormed_of_concreteAt (hi.concreteAt hga hgb).1)
    (wellFormed_of_concreteAt (hi.concreteAt hga hgb).2) (h _ _ _ hi)

end CompactTy
end CclFormal
