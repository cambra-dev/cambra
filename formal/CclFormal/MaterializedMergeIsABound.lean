import CclFormal.Coalesce
import CclFormal.SubtypeCheckDecidesSubtyping

/-!
# The materialized merge is a bound of both operands

`merge_is_a_bound` connects successful materialization to `Subtyping`.
It requires concrete operands and merge, plus each operand's `DataAgree` relation to the merge.
Its edges are decided with the free theory's answers (`freeAsk`), and a derivation there is one in
every theory, so `merge_is_a_bound_in` states the bound in every theory.
`merge_is_least_position` is a separate conditional statement over representation bounds.

The Boolean sample predicates do not quantify over every possible subtype bound.
See `formal/design.md`, "Bound and leastness hypotheses" and "Checked samples and their limits".
-/

namespace CclFormal
namespace CompactTy

/-- If all three positions materialize, check that the merge bounds both operand types
in the polarity's direction. Otherwise return true without asserting materialization. -/
def MergeIsBoundAt (pol : Bool) (a b : CompactTy) : Bool :=
  match coalesce pol a, coalesce pol b, coalesce pol (merge pol a b) with
  | .ok (some ta), .ok (some tb), .ok (some tm) =>
      if pol then subtypeCheck freeAsk ta tm && subtypeCheck freeAsk tb tm
      else subtypeCheck freeAsk tm ta && subtypeCheck freeAsk tm tb
  | _, _, _ => true

/-! ## Concrete positions

`concrete` combines `wellFormed` and recursive kind resolution. An `unknown` kind defaults
to compute but can merge to data, so separately defaulted operand types need not describe
the combined position.
-/

mutual

def kindResolved : CompactTy → Bool
  | .mk _ r v f _ _ =>
    (match r with
     | none => true
     | some m => kindResolvedKeys m (m.map Prod.fst))
      && (match v with
          | none => true
          | some m => kindResolvedKeys m (m.map Prod.fst))
      && (match f with
          | none => true
          | some (k, d, cod) =>
            (k == .data || k == .compute) && kindResolved d && kindResolved cod)
termination_by t => (sizeOf t, 0)

/-- All payloads of a map are `kindResolved` (worklist form, as `wellFormedKeys`). -/
def kindResolvedKeys (m : List (FieldKey × CompactTy)) : List FieldKey → Bool
  | [] => true
  | k :: ks =>
    (match h : m.lookup k with
     | some v => kindResolved v
     | none => true)
      && kindResolvedKeys m ks
termination_by ks => (sizeOf m, ks.length)
decreasing_by
  · have := lookup_sizeOf h
    apply Prod.Lex.left
    omega
  · apply Prod.Lex.right
    simp

end

/-- A *concrete position*: the input-bound invariant, plus a kind at every
function slot that is neither `unknown` nor `conflict`. The compact-form analogue of a concrete
`Ty`, and what `merge_is_a_bound` assumes of one
position. -/
def concrete (t : CompactTy) : Bool := wellFormed t && kindResolved t

/-- Pointwise reading of `kindResolvedKeys`, as `wfKeys_iff`. -/
theorem kindResolvedKeys_iff {m : List (FieldKey × CompactTy)} {ks : List FieldKey} :
    kindResolvedKeys m ks = true ↔
      ∀ k ∈ ks, ∀ v, m.lookup k = some v → kindResolved v = true := by
  induction ks with
  | nil => simp [kindResolvedKeys]
  | cons k ks ih =>
    rw [kindResolvedKeys, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hhead, htail⟩ k' hk'
      rcases List.mem_cons.mp hk' with h | h
      · subst h
        intro v hv
        rw [hv] at hhead
        exact hhead
      · exact htail k' h
    · intro h
      refine ⟨?_, fun k' hk' => h k' (by simp [hk'])⟩
      rcases hv : m.lookup k with _ | v
      · rfl
      · exact h k (by simp) v hv

/-- Conditional monotonicity from absorption to materialized subtyping.
The proof requires concrete positions and domain agreement. Type-level leastness is
proved separately, not by reflecting subtyping into absorption. -/
def CoalesceMonotoneAt (pol : Bool) (a b : CompactTy) : Bool :=
  if equiv (merge pol a b) b then
    match coalesce pol a, coalesce pol b with
    | .ok (some ta), .ok (some tb) => if pol then subtypeCheck freeAsk ta tb else subtypeCheck freeAsk tb ta
    | _, _ => true
  else true

/-! ## One slot at a time

A position with a single populated slot materializes to that slot's contribution with the position's
refinements attached: the other three helpers answer `none` and
their `if` drops them, so `combine` sees one entry. -/

theorem coalesce_atoms_only (pol : Bool) (as : List Atom) (c : Option (List Predicate)) :
    coalesce pol (.mk as none none none c wd) =
      combine ((atomShapes pol as).map some) c := by
  rw [coalesce, recordShapes_none, variantShapes_none, funShapes_none]
  show combine ((atomShapes pol as).map some ++ [] ++ [] ++ []) c = _
  simp

theorem coalesce_record_only (pol : Bool) (m : List (FieldKey × CompactTy))
    (c : Option (List Predicate)) :
    coalesce pol (.mk [] (some m) none none c wd) =
      (do
        let x ← recordShapes pol (.mk [] (some m) none none c wd)
        .ok (x.map (attachRefinements · c))) := by
  rw [coalesce, variantShapes_none, funShapes_none]
  rcases h : recordShapes pol (.mk [] (some m) none none c wd) with e | x
  · rfl
  · show combine ([] ++ [x] ++ [] ++ []) c = _
    simp [combine]
    rfl

theorem coalesce_variant_only (pol : Bool) (m : List (FieldKey × CompactTy))
    (c : Option (List Predicate)) :
    coalesce pol (.mk [] none (some m) none c wd) =
      (do
        let x ← variantShapes pol (.mk [] none (some m) none c wd)
        .ok (x.map (attachRefinements · c))) := by
  rw [coalesce, recordShapes_none, funShapes_none]
  rcases h : variantShapes pol (.mk [] none (some m) none c wd) with e | x
  · rfl
  · show combine ([] ++ [] ++ [x] ++ []) c = _
    simp [combine]
    rfl

theorem coalesce_fun_only (pol : Bool) (g : KindMerge × CompactTy × CompactTy)
    (c : Option (List Predicate)) :
    coalesce pol (.mk [] none none (some g) c wd) =
      (do
        let x ← funShapes pol (.mk [] none none (some g) c wd)
        .ok (x.map (attachRefinements · c))) := by
  rw [coalesce, recordShapes_none, variantShapes_none]
  rcases h : funShapes pol (.mk [] none none (some g) c wd) with e | x
  · rfl
  · show combine ([] ++ [] ++ [] ++ [x]) c = _
    simp [combine]
    rfl

/-! ## The atoms case

The first case of `CoalesceMonotoneAt`'s proof. Materializing at all means exactly one of the atom,
record, variant, and function shapes is populated, and `absorbedBy pol a b` forces
the same one on both sides, so each case reasons about a single slot. -/

/-- `coalesce` on a position whose only content is atoms and refinements. -/
theorem coalesce_atoms (pol : Bool) (as : List Atom) (c : Option (List Predicate)) :
    coalesce pol (.mk as none none none c wd) =
      (match atomShapes pol as with
       | [] => .ok none
       | [t] => .ok (some (attachRefinements t c))
       | _ => .error .incompatible) := by
  rw [coalesce_atoms_only]
  rcases h : atomShapes pol as with _ | ⟨x, xs⟩
  · simp [combine]
  · rcases xs with _ | ⟨y, ys⟩
    · simp [combine]
    · simp [combine]

/-- The free theory's question, answered from readings: `p` entails `q` over `t` when every
assignment the position compares reads them so, under `t`'s own bound. -/
theorem freeAsk_of_reads {t : Ty} {p q : List Predicate}
    (h : ∀ a, Compared (inIntChain t) a → Predicate.allHold a (baseBound t) = true →
      Predicate.allHold a p = true → Predicate.allHold a q = true) :
    freeAsk t none p q = true := by
  cases hi : inIntChain t
  · have hb : baseBound t = [] := by
      cases t <;> simp_all [baseBound, inIntChain]
    simp only [freeAsk, hi, Bool.false_eq_true, ↓reduceIte]
    exact coherentEntails_iff.mpr fun v hc hv => h v ⟨hc, Or.inl hi⟩ (by rw [hb]; rfl) hv
  · simp only [freeAsk, hi, ↓reduceIte]
    refine boundEntails_iff.mpr fun v m hc hv => ?_
    rw [Predicate.allHold_append] at hv
    simp only [Bool.and_eq_true] at hv
    exact h _ (by rw [hi]; exact ⟨hc, Or.inr (Or.inl ⟨v, m, rfl⟩)⟩) hv.1 hv.2

/-- A propositional entailment answers the free theory's question over every base. -/
theorem freeAsk_of_propEntails {t : Ty} {p q : List Predicate} (h : PropEntails p q) :
    freeAsk t none p q = true :=
  freeAsk_of_reads fun a _ _ hp => h a hp

/-- A coherent entailment answers the free theory's question over every base. -/
theorem freeAsk_of_coherentEntails {t : Ty} {p q : List Predicate} (h : CoherentEntails p q) :
    freeAsk t none p q = true :=
  freeAsk_of_reads fun a ha _ hp => h a ha.1 hp

/-- Refinements ride a subtyping edge: the side whose refinements entail the other's, as the free
theory asks it over the subtype's base, stays the subtype. -/
theorem subtypeCheck_attachRefinements {t u : Ty} {p q : List Predicate}
    (hnrt : t.isRefined = false) (hnru : u.isRefined = false)
    (htu : subtypeCheck freeAsk t u = true) (hq : freeAsk t none p q = true) :
    subtypeCheck freeAsk (attachRefinements t (some p)) (attachRefinements u (some q)) = true := by
  have hpt : t.peel = (t, []) := Ty.peel_of_not_refined hnrt
  have hpu : u.peel = (u, []) := Ty.peel_of_not_refined hnru
  have hrd : rangeDemand t u = false :=
    (subtyping_of_subtypeCheck freeAsk_decides t u htu).rangeDemand_eq_false hnrt hnru
  have hrhs : ∀ y ys, attachRefinements u (some (y :: ys)) = .refined u (y :: ys) := by
    intro y ys
    cases u <;> simp_all [attachRefinements, Ty.isRefined]
  rcases p with _ | ⟨x, xs⟩
  · rcases q with _ | ⟨y, ys⟩
    · simpa [attachRefinements] using htu
    · have hlhs : attachRefinements t (some []) = t := by
        cases t <;> simp_all [attachRefinements, Ty.isRefined]
      rw [hlhs, hrhs]
      cases t <;> simp_all [subtypeCheck, Ty.peel, Ty.isRefined]
  · have hlhs : attachRefinements t (some (x :: xs)) = .refined t (x :: xs) := by
      cases t <;> simp_all [attachRefinements, Ty.isRefined]
    rcases q with _ | ⟨y, ys⟩
    · rw [hlhs]
      simp only [attachRefinements, subtypeCheck, Ty.peel, hpt, hpu, List.append_nil]
      simp [hrd, htu, deficit]
    · rw [hlhs, hrhs]
      simp only [subtypeCheck, Ty.peel, hpt, hpu, List.append_nil]
      simp [hrd, htu, hq]

/-- A positive merge its upper operand absorbs: at every assignment the position compares where the
merge keeps the lower operand's refinements, they entail the upper operand's. -/
theorem reads_of_absorbed_true {ints : Bool} {w1 w2 : Option ChainRank} {p q : List Predicate}
    (h : refinementsEquiv ints (mergeSlot true true w1 (some p) true w2 (some q)) (some q) = true)
    {a : Predicate → Bool} (ha : Compared ints a) (hk : keptBy a true w1 w2 = true)
    (hp : Predicate.allHold a p = true) : Predicate.allHold a q = true := by
  have := refinementsEquiv_iff.mp h a ha
  rw [slotRead_mergeSlot] at this
  simp only [contributed_shaped, slotRead, Option.map_some, hp, hk, mergeTruth,
    Bool.true_and, ↓reduceIte, Bool.true_or, Option.some.injEq] at this
  exact this.symm

/-- A negative merge its upper operand absorbs: at every assignment the position compares, the
upper operand's refinements entail the lower operand's. -/
theorem reads_of_absorbed_false {ints : Bool} {w1 w2 : Option ChainRank} {p q : List Predicate}
    (h : refinementsEquiv ints (mergeSlot false true w1 (some p) true w2 (some q)) (some q) = true)
    {a : Predicate → Bool} (ha : Compared ints a) (hq : Predicate.allHold a q = true) :
    Predicate.allHold a p = true := by
  have := refinementsEquiv_iff.mp h a ha
  rw [slotRead_mergeSlot] at this
  simp only [contributed_shaped, slotRead, Option.map_some, hq, keptBy_false, mergeTruth,
    Bool.and_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at this
  exact this

/-- A positive merge its upper operand absorbs at a position off the `Int` chain: `𝑝 ∨ 𝑞`
coherently equivalent to `𝑞` makes `𝑝` entail `𝑞` coherently. -/
theorem CoherentEntails_of_absorbed_true {p q : List Predicate}
    (h : refinementsEquiv false (mergeSlot true true none (some p) true none (some q)) (some q)
      = true) :
    CoherentEntails p q :=
  fun _ hc hp => reads_of_absorbed_true h ⟨hc, Or.inl rfl⟩ rfl hp

/-- A negative merge its upper operand absorbs at a position off the `Int` chain: `𝑝 ∧ 𝑞`
coherently equivalent to `𝑞` makes `𝑞` entail `𝑝` coherently. -/
theorem CoherentEntails_of_absorbed_false {p q : List Predicate}
    (h : refinementsEquiv false (mergeSlot false true none (some p) true none (some q)) (some q)
      = true) :
    CoherentEntails q p :=
  fun _ hc hq => reads_of_absorbed_false h ⟨hc, Or.inl rfl⟩ hq

/-! ## Keyed slots

A keyed slot materializes its payloads in the map's order, so the shape's fields are the map's keys
carrying the payloads' types. `KeyedRelation` is that relation, and
the three keyed cases all read their slot through it. -/

/-- Two keyed lists carrying the same keys in the same order, payloads related by
`R`. -/
def KeyedRelation {α β} (R : α → β → Prop) : List (FieldKey × α) → List (FieldKey × β) → Prop
  | [], [] => True
  | (k, v) :: m, (k', t) :: kvs => k = k' ∧ R v t ∧ KeyedRelation R m kvs
  | _, _ => False

/-- A key resolving on the left resolves on the right, to a related payload. -/
theorem KeyedRelation.lookup {α β} {R : α → β → Prop} :
    ∀ {m : List (FieldKey × α)} {kvs : List (FieldKey × β)}, KeyedRelation R m kvs →
      ∀ {k v}, m.lookup k = some v → ∃ t, kvs.lookup k = some t ∧ R v t
  | [], [], _, _, _, hl => by simp at hl
  | [], _ :: _, h, _, _, _ => by simp [KeyedRelation] at h
  | _ :: _, [], h, _, _, _ => by simp [KeyedRelation] at h
  | (k, v) :: m, (k', t) :: kvs, h, k₀, v₀, hl => by
    obtain ⟨hk, hR, hrest⟩ := h
    subst hk
    simp only [List.lookup_cons] at hl ⊢
    by_cases hbeq : (k₀ == k) = true
    · rw [hbeq] at hl ⊢
      simp only at hl ⊢
      cases hl
      exact ⟨t, rfl, hR⟩
    · simp only [Bool.not_eq_true] at hbeq
      rw [hbeq] at hl ⊢
      simp only at hl ⊢
      exact KeyedRelation.lookup hrest hl

/-- A key resolving on the right resolves on the left, to a related payload —
the converse of [`KeyedRelation.lookup`]. -/
theorem KeyedRelation.lookup' {α β} {R : α → β → Prop} :
    ∀ {m : List (FieldKey × α)} {kvs : List (FieldKey × β)}, KeyedRelation R m kvs →
      ∀ {k t}, kvs.lookup k = some t → ∃ v, m.lookup k = some v ∧ R v t
  | [], [], _, _, _, hl => by simp at hl
  | [], _ :: _, h, _, _, _ => by simp [KeyedRelation] at h
  | _ :: _, [], h, _, _, _ => by simp [KeyedRelation] at h
  | (k, v) :: m, (k', t) :: kvs, h, k₀, t₀, hl => by
    obtain ⟨hk, hR, hrest⟩ := h
    subst hk
    simp only [List.lookup_cons] at hl ⊢
    by_cases hbeq : (k₀ == k) = true
    · rw [hbeq] at hl ⊢
      simp only at hl ⊢
      cases hl
      exact ⟨v, rfl, hR⟩
    · simp only [Bool.not_eq_true] at hbeq
      rw [hbeq] at hl ⊢
      simp only at hl ⊢
      exact KeyedRelation.lookup' hrest hl

/-- The keys of a related pair agree, so a key missing on the left is missing on
the right. -/
theorem KeyedRelation.keys {α β} {R : α → β → Prop} :
    ∀ {m : List (FieldKey × α)} {kvs : List (FieldKey × β)}, KeyedRelation R m kvs →
      kvs.map Prod.fst = m.map Prod.fst
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [KeyedRelation] at h
  | _ :: _, [], h => by simp [KeyedRelation] at h
  | (k, v) :: m, (k', t) :: kvs, h => by
    obtain ⟨hk, -, hrest⟩ := h
    subst hk
    simpa using KeyedRelation.keys hrest

/-- `coalesce` materializes a keyed slot pointwise: the two `mapM`s it runs give
exactly `KeyedRelation`. -/
theorem coalesce_keyed_rel (pol : Bool) :
    ∀ (m : List (FieldKey × CompactTy)) (payloads : List (Option Ty)) (ts : List Ty),
      m.mapM (fun kv => coalesce pol kv.2) = .ok payloads → payloads.mapM id = some ts →
      KeyedRelation (fun v t => coalesce pol v = .ok (some t)) m ((m.map Prod.fst).zip ts)
  | [], payloads, ts, hm, hp => by
    cases mapM_ok_nil hm
    cases mapM_some_nil hp
    trivial
  | (k, v) :: m, payloads, ts, hm, hp => by
    obtain ⟨o, ps, hov, hps, rfl⟩ := mapM_ok_cons hm
    obtain ⟨t, ts', hot, hpts, rfl⟩ := mapM_some_cons hp
    have ho : o = some t := hot
    subst ho
    refine ⟨rfl, hov, ?_⟩
    exact coalesce_keyed_rel pol m ps ts' hps hpts

/-- `coalesce` on a position whose only content is a variant slot and refinements. -/
theorem coalesce_variant_ok (pol : Bool) {m : List (FieldKey × CompactTy)}
    {c : Option (List Predicate)} {ty : Ty}
    (h : coalesce pol (.mk [] none (some m) none c wd) = .ok (some ty)) :
    ∃ kvs, ty = attachRefinements (.variant kvs) c ∧
      KeyedRelation (fun v t => coalesce pol v = .ok (some t)) m kvs := by
  have hattach : m.attach.mapM (fun vp => coalesce pol vp.val.snd)
      = m.mapM (fun kv => coalesce pol kv.2) := by
    have hgen : ∀ (f : FieldKey × CompactTy → Except CoalesceError (Option Ty)),
        m.attach.mapM (fun x => f x.1) = m.mapM f := by
      intro f
      simp
    exact hgen (fun kv => coalesce pol kv.2)
  -- Case on the slot's contribution first: that reduces the outer bind, so the
  -- contribution's own shape is read off `hv` rather than through it.
  rcases hv : variantShapes pol (.mk [] none (some m) none c wd) with e | x <;>
    rw [coalesce_variant_only, hv] at h
  · cases h
  rcases x with _ | base
  · cases h
  cases h
  rw [variantShapes, hattach] at hv
  rcases hpay : m.mapM (fun kv => coalesce pol kv.2) with e | payloads <;> rw [hpay] at hv
  · cases hv
  · -- The remaining bind reduces definitionally, which a type ascription is
    -- enough to say.
    replace hv : (Except.ok ((payloads.mapM id).map
        (fun ts => Ty.variant ((m.map Prod.fst).zip ts))) : Except CoalesceError (Option Ty))
        = .ok (some base) := hv
    rcases hts : payloads.mapM id with _ | ts <;> rw [hts] at hv
    · cases hv
    · cases hv
      exact ⟨(m.map Prod.fst).zip ts, rfl, coalesce_keyed_rel pol m payloads ts hpay hts⟩

/-- `coalesce` on a position whose only content is a record slot and refinements: the
payloads materialize pointwise, and the shape is the tuple the width names when the keys are
indices and a record when they are names. The refusals — an empty field set, mixed keys, a
conflicted width, and an index map that is not its width's positions — do not materialize. -/
theorem coalesce_record_ok (pol : Bool) {m : List (FieldKey × CompactTy)}
    {c : Option (List Predicate)} {wd : Option TupleWidth} {ty : Ty}
    (h : coalesce pol (.mk [] (some m) none none c wd) = .ok (some ty)) :
    m ≠ [] ∧ ∃ (ts : List Ty) (base : Ty), ty = attachRefinements base c ∧
      KeyedRelation (fun v t => coalesce pol v = .ok (some t)) m ((m.map Prod.fst).zip ts) ∧
      ((∃ idxs us, indexKeys m = some idxs ∧ byIndex m.length (idxs.zip ts) = some us ∧
          TupleOf wd m.length us base) ∨
       (∃ names, nameKeys m = some names ∧ base = .record (names.zip ts))) := by
  have hattach : m.attach.mapM (fun rp => coalesce pol rp.val.snd)
      = m.mapM (fun kv => coalesce pol kv.2) := by
    have hgen : ∀ (f : FieldKey × CompactTy → Except CoalesceError (Option Ty)),
        m.attach.mapM (fun x => f x.1) = m.mapM f := by
      intro f
      simp
    exact hgen (fun kv => coalesce pol kv.2)
  rcases hr : recordShapes pol (.mk [] (some m) none none c wd) with e | x <;>
    rw [coalesce_record_only, hr] at h
  · cases h
  rcases x with _ | base
  · cases h
  cases h
  rw [recordShapes, hattach] at hr
  by_cases hm : m.isEmpty = true
  · rw [if_pos hm] at hr
    cases hr
  rw [if_neg hm] at hr
  refine ⟨fun hnil => hm (by simp [hnil]), ?_⟩
  rcases hidx : indexKeys m with _ | idxs <;> rw [hidx] at hr <;> try simp only at hr
  · rcases hnm : nameKeys m with _ | names <;> rw [hnm] at hr <;> try simp only at hr
    · cases hr
    · rcases hpay : m.mapM (fun kv => coalesce pol kv.2) with e | payloads <;> rw [hpay] at hr
      · cases hr
      · replace hr : (Except.ok ((payloads.mapM id).map (fun ts => Ty.record (names.zip ts)))
            : Except CoalesceError (Option Ty)) = .ok (some base) := hr
        rcases hts : payloads.mapM id with _ | ts <;> rw [hts] at hr
        · cases hr
        · cases hr
          exact ⟨ts, _, rfl, coalesce_keyed_rel pol m payloads ts hpay hts,
            Or.inr ⟨names, rfl, rfl⟩⟩
  · rcases hpay : m.mapM (fun kv => coalesce pol kv.2) with e | payloads <;> rw [hpay] at hr
    · cases hr
    · replace hr : tupleShape wd idxs payloads = .ok (some base) := hr
      obtain ⟨ts, us, hts, hus, hof⟩ := tupleShape_ok hr
      have hilen : idxs.length = m.length := by
        have := congrArg List.length (indexKeys_keys hidx)
        simpa using this.symm
      rw [hilen] at hus hof
      exact ⟨ts, base, rfl, coalesce_keyed_rel pol m payloads ts hpay hts,
        Or.inl ⟨idxs, us, rfl, hus, hof⟩⟩

/-- Dedup keeps a non-empty list non-empty, so a position with atoms contributes
a shape. -/
theorem eraseDups_ne_nil {α} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l ≠ [] → l.eraseDups ≠ []
  | [], h => absurd rfl h
  | x :: xs, _ => by
    intro hz
    have hmem : x ∈ (x :: xs).eraseDups := List.mem_eraseDups.mpr (by simp)
    rw [hz] at hmem
    simp at hmem

theorem subtypeCheck_of_intChainLe {x y : Ty} (h : intChainLe x y = true) :
    subtypeCheck freeAsk x y = true := by
  unfold intChainLe at h
  split at h <;> simp_all [subtypeCheck]

theorem intChainToward_refl (pol : Bool) {x : Ty} (h : inIntChain x = true) :
    intChainToward pol x x = true := by
  unfold inIntChain at h
  split at h <;> cases pol <;> simp_all [intChainToward, intChainLe]

theorem intChainToward_total (pol : Bool) {x y : Ty} (hx : inIntChain x = true)
    (hy : inIntChain y = true) : intChainToward pol x y = true ∨ intChainToward pol y x = true := by
  unfold inIntChain at hx hy
  split at hx <;> split at hy <;> cases pol <;> simp_all [intChainToward, intChainLe] <;> omega

theorem intChainToward_trans (pol : Bool) {x y z : Ty} (h1 : intChainToward pol x y = true)
    (h2 : intChainToward pol y z = true) : intChainToward pol x z = true := by
  cases pol <;> simp only [intChainToward, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
    unfold intChainLe at h1 h2 <;> split at h1 <;> split at h2 <;>
    simp_all [intChainLe] <;> omega

/-- A list holding a chain atom holds an extreme one: every chain atom there is toward it. -/
theorem exists_intChain_extreme (pol : Bool) :
    ∀ {L : List Ty} {x : Ty}, x ∈ L → inIntChain x = true →
      ∃ m ∈ L, inIntChain m = true ∧ ∀ u ∈ L, inIntChain u = true → intChainToward pol u m = true
  | [], _, hx, _ => absurd hx (by simp)
  | y :: ys, x, hx, hxc => by
    by_cases hrest : ∃ z ∈ ys, inIntChain z = true
    · obtain ⟨z, hz, hzc⟩ := hrest
      obtain ⟨m, hm, hmc, hmax⟩ := exists_intChain_extreme pol hz hzc
      by_cases hyc : inIntChain y = true
      · rcases intChainToward_total pol hyc hmc with hym | hmy
        · refine ⟨m, List.mem_cons_of_mem _ hm, hmc, fun u hu huc => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hym
          · exact hmax u hu huc
        · refine ⟨y, List.mem_cons_self .., hyc, fun u hu huc => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu
          · exact intChainToward_refl pol hyc
          · exact intChainToward_trans pol (hmax u hu huc) hmy
      · refine ⟨m, List.mem_cons_of_mem _ hm, hmc, fun u hu huc => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · exact absurd huc hyc
        · exact hmax u hu huc
    · have hy : x = y := by
        rcases List.mem_cons.mp hx with h | h
        · exact h
        · exact absurd ⟨x, h, hxc⟩ hrest
      subst hy
      refine ⟨x, List.mem_cons_self .., hxc, fun u hu huc => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact intChainToward_refl pol hxc
      · exact absurd ⟨u, hu, huc⟩ hrest

/-- The extreme chain atom survives `absorbUIntRanges`. -/
theorem mem_absorbUIntRanges_of_extreme {pol : Bool} {L : List Ty} {m : Ty} (hm : m ∈ L)
    (hmax : ∀ u ∈ L, inIntChain u = true → intChainToward pol u m = true) :
    m ∈ absorbUIntRanges pol L := by
  refine List.mem_filter.mpr ⟨hm, ?_⟩
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_true]
  refine Or.inr fun u hu => ?_
  cases huc : inIntChain u
  · simp
  · simp [hmax u hu huc]

/-- `absorbUIntRanges` keeps a subset of its input. -/
theorem mem_of_mem_absorbUIntRanges {pol : Bool} {L : List Ty} {t : Ty}
    (h : t ∈ absorbUIntRanges pol L) : t ∈ L :=
  (List.mem_filter.mp h).1

/-- `absorbUIntRanges` keeps every atom off the chain and the chain's extreme, so it keeps a
non-empty list non-empty. -/
theorem absorbUIntRanges_ne_nil (pol : Bool) {L : List Ty} (h : L ≠ []) :
    absorbUIntRanges pol L ≠ [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L h
  intro he
  cases hxc : inIntChain x
  · have : x ∈ absorbUIntRanges pol L := List.mem_filter.mpr ⟨hx, by simp [hxc]⟩
    simp [he] at this
  · obtain ⟨m, hm, -, hmax⟩ := exists_intChain_extreme pol hx hxc
    have := mem_absorbUIntRanges_of_extreme hm hmax
    simp [he] at this

theorem atomShapes_nil (pol : Bool) : atomShapes pol [] = [] := by
  simp [atomShapes, absorbUIntRanges]

theorem atomShapes_ne_nil (pol : Bool) {as : List Atom} (h : as ≠ []) : atomShapes pol as ≠ [] :=
  absorbUIntRanges_ne_nil pol (eraseDups_ne_nil (by simpa using h))

/-- **Materializing means exactly one slot carries the position.** The four
contributions concatenate and `combine` accepts only a singleton, so a position with two populated
slots has no type — which is what lets every case of the
monotonicity lemma be about a single slot. -/
theorem coalesce_shape (pol : Bool) {as : List Atom}
    {r v : Option (List (FieldKey × CompactTy))}
      {f : Option (KindMerge × CompactTy × CompactTy)}
    {c : Option (List Predicate)} {ty : Ty}
    (h : coalesce pol (.mk as r v f c wd) = .ok (some ty)) :
    (as ≠ [] ∧ r = none ∧ v = none ∧ f = none) ∨
    (as = [] ∧ (∃ m, r = some m) ∧ v = none ∧ f = none) ∨
    (as = [] ∧ r = none ∧ (∃ m, v = some m) ∧ f = none) ∨
    (as = [] ∧ r = none ∧ v = none ∧ ∃ g, f = some g) := by
  rw [coalesce] at h
  rcases hr : recordShapes pol (.mk as r v f c wd) with e | rx <;> rw [hr] at h
  · cases h
  rcases hv : variantShapes pol (.mk as r v f c wd) with e | vx <;> rw [hv] at h
  · cases h
  rcases hf : funShapes pol (.mk as r v f c wd) with e | fx <;> rw [hf] at h
  · cases h
  obtain ⟨t, hlen, -⟩ := combine_ok h
  -- One shape survives, so the four contributions' lengths sum to one. The atom
  -- contribution is non-empty exactly when the atom list is.
  have hcount := congrArg List.length hlen
  have hzero : (atomShapes pol as).length = 0 → as = [] := by
    intro hz
    rcases as with _ | ⟨a, as'⟩
    · rfl
    · exact absurd (List.eq_nil_of_length_eq_zero hz) (atomShapes_ne_nil pol (by simp))
  have hpos : as ≠ [] → 0 < (atomShapes pol as).length := by
    intro hne
    rcases hd : atomShapes pol as with _ | ⟨x, xs⟩
    · exact absurd hd (atomShapes_ne_nil pol hne)
    · simp
  rcases r with _ | mr <;> rcases v with _ | mv <;> rcases f with _ | g <;>
    simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true,
      List.length_append, List.length_map, List.length_nil, List.length_cons,
      Nat.add_zero, Nat.zero_add] at hcount
  · exact Or.inl ⟨fun hnil => by rw [hnil, atomShapes_nil] at hcount; simp at hcount, rfl, rfl, rfl⟩
  · refine Or.inr (Or.inr (Or.inr ⟨?_, rfl, rfl, ⟨g, rfl⟩⟩))
    exact hzero (by omega)
  · refine Or.inr (Or.inr (Or.inl ⟨?_, rfl, ⟨mv, rfl⟩, rfl⟩))
    exact hzero (by omega)
  · exact absurd hcount (by omega)
  · refine Or.inr (Or.inl ⟨?_, ⟨mr, rfl⟩, rfl, rfl⟩)
    exact hzero (by omega)
  · exact absurd hcount (by omega)
  · exact absurd hcount (by omega)
  · exact absurd hcount (by omega)

/-! ## Where the merge had to move a data domain

`DataAgree` requires equivalent domains when the left function is data, at either polarity.
It recurses into shared keyed payloads, both directions of domain pairs, and codomains.
This is a proof hypothesis, not a characterization of arbitrary bound existence.
See `formal/design.md`, "Bound and leastness hypotheses".
-/

mutual

def DataAgree (pol : Bool) : CompactTy → CompactTy → Bool
  | .mk _ r₁ v₁ f₁ _ _, .mk _ r₂ v₂ f₂ _ _ =>
    (match r₁, r₂ with
     | some m₁, some m₂ => DataAgreeKeys pol m₁ m₂ (m₁.map Prod.fst)
     | _, _ => true)
      && (match v₁, v₂ with
          | some m₁, some m₂ => DataAgreeKeys pol m₁ m₂ (m₁.map Prod.fst)
          | _, _ => true)
      && (match f₁, f₂ with
          | some (k₁, d₁, cod₁), some (_, d₂, cod₂) =>
            -- **At both polarities**, because the domain merges contravariantly at both:
            -- a positive merge meets the domains too, so the evidence that two `data`
            -- domains disagreed is erased either way.
            (if k₁ == KindMerge.data then equiv d₁ d₂ else true)
              -- Both orders, because the function case reads its hypothesis in
              -- both: a `data` slot needs the domain edge each way.
              && DataAgree (!pol) d₁ d₂ && DataAgree (!pol) d₂ d₁
              && DataAgree pol cod₁ cod₂
          | _, _ => true)
termination_by a b => (sizeOf a + sizeOf b, 0)

/-- The condition on the payloads a pair of keyed slots share (worklist form, as
`wellFormedKeys`). A key only one side carries imposes nothing: the merge cannot move a
domain it did not combine. -/
def DataAgreeKeys (pol : Bool) (m₁ m₂ : List (FieldKey × CompactTy)) : List FieldKey → Bool
  | [] => true
  | k :: ks =>
    (match h₁ : m₁.lookup k, h₂ : m₂.lookup k with
     | some x, some y => DataAgree pol x y
     | _, _ => true)
      && DataAgreeKeys pol m₁ m₂ ks
termination_by ks => (sizeOf m₁ + sizeOf m₂, ks.length)
decreasing_by
  · have h1 := lookup_sizeOf h₁
    have h2 := lookup_sizeOf h₂
    apply Prod.Lex.left
    omega
  · apply Prod.Lex.right
    simp

end

/-- Pointwise reading of `DataAgreeKeys`, as `wfKeys_iff`. -/
theorem DataAgreeKeys_iff {pol : Bool} {m₁ m₂ : List (FieldKey × CompactTy)} {ks : List FieldKey} :
    DataAgreeKeys pol m₁ m₂ ks = true ↔
      ∀ k ∈ ks, ∀ x y, m₁.lookup k = some x → m₂.lookup k = some y →
        DataAgree pol x y = true := by
  induction ks with
  | nil => simp [DataAgreeKeys]
  | cons k ks ih =>
    rw [DataAgreeKeys, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hhead, htail⟩ k' hk'
      rcases List.mem_cons.mp hk' with h | h
      · subst h
        intro x y hx hy
        rw [hx, hy] at hhead
        exact hhead
      · exact htail k' h
    · intro h
      refine ⟨?_, fun k' hk' => h k' (by simp [hk'])⟩
      rcases hx : m₁.lookup k with _ | x
      · rfl
      · rcases hy : m₂.lookup k with _ | y
        · rfl
        · exact h k (by simp) x y hx hy

/-! ## The shapes of two related positions agree

`equiv` requires the same slot *presence* on both sides, and a merge leaves a slot absent only when
both operands do, so a slot the lower operand carries and the upper one lacks refutes `absorbedBy`
outright. The atom lists are the one slot that
compares by containment rather than presence. -/

theorem absorbedBy_atoms_sub {pol : Bool} {as bs : List Atom} {r v f c r' v' f' c'}
    (hle : absorbedBy pol (.mk as r v f c wd) (.mk bs r' v' f' c' wd')) : ∀ x ∈ as, x ∈ bs := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨hat, -⟩, -⟩, -⟩, -⟩, -⟩ := hle
  intro x hx
  have := (List.all_eq_true.mp hat) x (by simp [hx])
  simpa using this

theorem absorbedBy_record_absurd {pol : Bool} {as bs : List Atom} {mr : List (FieldKey × CompactTy)}
    {v f c v' f' c'} (hle : absorbedBy pol (.mk as (some mr) v f c wd) (.mk bs none v' f' c' wd')) : False
      := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨-, hrec⟩, -⟩, -⟩, -⟩ := hle
  simp at hrec

theorem absorbedBy_variant_absurd {pol : Bool} {as bs : List Atom}
    {mv : List (FieldKey × CompactTy)}
    {r f c r' f' c'} (hle : absorbedBy pol (.mk as r (some mv) f c wd) (.mk bs r' none f' c' wd')) : False
      := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hvar⟩, -⟩, -⟩ := hle
  simp at hvar

theorem absorbedBy_fun_absurd {pol : Bool} {as bs : List Atom}
    {g : KindMerge × CompactTy × CompactTy}
    {r v c r' v' c'} (hle : absorbedBy pol (.mk as r v (some g) c wd) (.mk bs r' v' none c' wd')) : False
      := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hfn⟩, -⟩ := hle
  simp at hfn

/-! ## Inverting `absorbedBy` on a keyed slot

A slot's merge is one of two keyed operations, and which one it is depends on the slot and the
polarity together: records intersect at a positive position and unite at a negative one, variants
the other way. The two inversions below are stated on the map operation rather than the slot, so
each slot's four cases are two
applications apiece. -/

/-- A united map is `equiv` to the upper operand only if the lower operand's keys
are all the upper's, with the shared payloads related. A key held by the lower
operand alone survives the union, and the upper operand has nothing to match it. -/
theorem le_of_unionMap {pol : Bool} {m₁ m₂ : List (FieldKey × CompactTy)}
    (h₁ : subtypeKeys (unionMap pol m₁ m₂) m₂ ((unionMap pol m₁ m₂).map Prod.fst) = true) :
    ∀ k v, m₁.lookup k = some v → ∃ w, m₂.lookup k = some w ∧ absorbedBy pol v w := by
  intro k v hv
  rcases hw : m₂.lookup k with _ | w
  · have hM : (unionMap pol m₁ m₂).lookup k = some v := by
      rw [unionMap_lookup, hv, hw]
    obtain ⟨x, y, -, hy, -⟩ := subtypeKeys_iff.mp h₁ k (mem_keys_of_lookup hM)
    rw [hw] at hy
    cases hy
  · have hM : (unionMap pol m₁ m₂).lookup k = some (merge pol v w) := by
      rw [unionMap_lookup, hv, hw]
    refine ⟨w, rfl, ?_⟩
    obtain ⟨x, y, hx, hy, heq⟩ := subtypeKeys_iff.mp h₁ k (mem_keys_of_lookup hM)
    rw [hM] at hx
    rw [hw] at hy
    cases hx
    cases hy
    exact heq

/-- An intersected map is `equiv` to the upper operand only if the upper operand's
keys are all the lower's, with the payloads related. The intersection drops a key
the lower operand lacks, and then the upper operand has a key it cannot match. -/
theorem le_of_intersectMap {pol : Bool} {m₁ m₂ : List (FieldKey × CompactTy)}
    (h₁ : subtypeKeys (intersectMap pol m₁ m₂) m₂ ((intersectMap pol m₁ m₂).map Prod.fst) = true)
    (h₂ : subtypeKeys m₂ (intersectMap pol m₁ m₂) (m₂.map Prod.fst) = true) :
    ∀ k w, m₂.lookup k = some w → ∃ v, m₁.lookup k = some v ∧ absorbedBy pol v w := by
  intro k w hw
  obtain ⟨x, y, -, hy, -⟩ := subtypeKeys_iff.mp h₂ k (mem_keys_of_lookup hw)
  rcases hv : m₁.lookup k with _ | v
  · rw [intersectMap_lookup, hv, hw] at hy
    simp at hy
  · refine ⟨v, rfl, ?_⟩
    have hM : (intersectMap pol m₁ m₂).lookup k = some (merge pol v w) := by
      rw [intersectMap_lookup, hv, hw]
    obtain ⟨x', y', hx', hy', heq⟩ := subtypeKeys_iff.mp h₁ k (mem_keys_of_lookup hM)
    rw [hM] at hx'
    rw [hw] at hy'
    cases hx'
    cases hy'
    exact heq

/-- The record slot's two `subtypeKeys` facts, with the merge's shape reduced. Records
intersect at a positive position and unite at a negative one — the opposite of the
variant slot, which is what makes their variance opposite. -/
theorem equiv_record_slot {pol : Bool} {m₁ m₂ : List (FieldKey × CompactTy)}
    {ca cb : Option (List Predicate)}
    (hle : absorbedBy pol (.mk [] (some m₁) none none ca wda) (.mk [] (some m₂) none none cb wdb)) :
    (if pol then
      subtypeKeys (intersectMap pol m₁ m₂) m₂ ((intersectMap pol m₁ m₂).map Prod.fst) = true ∧
        subtypeKeys m₂ (intersectMap pol m₁ m₂) (m₂.map Prod.fst) = true
    else
      subtypeKeys (unionMap pol m₁ m₂) m₂ ((unionMap pol m₁ m₂).map Prod.fst) = true ∧
        subtypeKeys m₂ (unionMap pol m₁ m₂) (m₂.map Prod.fst) = true) := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨-, -⟩, ⟨hrec, -⟩⟩, -⟩, -⟩, -⟩ := hle
  cases pol
  · simp only [Bool.false_eq_true, if_false] at hrec
    rw [← unionMap] at hrec
    simpa using hrec
  · simpa only [if_true] using hrec

/-- The width the record slot carries, read off `absorbedBy`: merging the lower operand's width
into the upper one's leaves the upper one's. -/
theorem absorbedBy_width {pol : Bool} {as bs : List Atom} {r v f c r' v' f' c'}
    {wda wdb : Option TupleWidth}
    (hle : absorbedBy pol (.mk as r v f c wda) (.mk bs r' v' f' c' wdb)) :
    mergeWidth pol wda wdb = wdb := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨-, -⟩, ⟨-, hw⟩⟩, -⟩, -⟩, -⟩ := hle
  simpa using hw

/-- Two widths whose tuples relate by subtyping, lower first: the widths are equal when both are
closed, and the upper one is not closed when the lower one is open. The positions are the record
slot's question. -/
def WidthBelow : Option TupleWidth → Option TupleWidth → Prop
  | some (.exactly m), some (.exactly n) => m = n
  | some (.atLeast _ _), some (.exactly _) => False
  | _, _ => True

/-- A width absorbed into another sits below it at a positive position and above it at a negative
one: a positive merge joins two closed widths only when they are equal and never answers a closed
width for an open one, and a negative merge meets an open width with a closed one at the closed
one. -/
theorem widthBelow_of_absorbed (pol : Bool) {wda wdb : Option TupleWidth}
    (h : mergeWidth pol wda wdb = wdb) :
    if pol then WidthBelow wda wdb else WidthBelow wdb wda := by
  rcases wda with _ | (m | ⟨p, _ | c⟩ | _) <;> rcases wdb with _ | (n | ⟨q, _ | d⟩ | _) <;>
    cases pol <;>
    simp only [mergeWidth, TupleWidth.merge, Option.some.injEq, Bool.false_eq_true, if_true,
      if_false, WidthBelow] at h ⊢ <;>
    (repeat' split at h) <;> simp_all

/-- The variant slot's two `subtypeKeys` facts, with the merge's shape reduced. -/
theorem equiv_variant_slot {pol : Bool} {m₁ m₂ : List (FieldKey × CompactTy)}
    {ca cb : Option (List Predicate)}
    (hle : absorbedBy pol (.mk [] none (some m₁) none ca wda) (.mk [] none (some m₂) none cb wdb)) :
    (if pol then
      subtypeKeys (unionMap pol m₁ m₂) m₂ ((unionMap pol m₁ m₂).map Prod.fst) = true ∧
        subtypeKeys m₂ (unionMap pol m₁ m₂) (m₂.map Prod.fst) = true
    else
      subtypeKeys (intersectMap pol m₁ m₂) m₂ ((intersectMap pol m₁ m₂).map Prod.fst) = true ∧
        subtypeKeys m₂ (intersectMap pol m₁ m₂) (m₂.map Prod.fst) = true) := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hvar⟩, -⟩, -⟩ := hle
  cases pol
  · simpa only [Bool.false_eq_true, if_false] using hvar
  · simp only [if_true] at hvar
    rw [← unionMap] at hvar
    simpa using hvar

/-- Every entry of a related pair's right side resolves on the left, given
duplicate-free keys — which `wellFormed` supplies. -/
theorem KeyedRelation.mem {α β} {R : α → β → Prop} :
    ∀ {m : List (FieldKey × α)} {kvs : List (FieldKey × β)}, KeyedRelation R m kvs →
      nodupKeys (m.map Prod.fst) = true →
      ∀ e ∈ kvs, ∃ v, m.lookup e.1 = some v ∧ R v e.2
  | [], [], _, _, _, he => by simp at he
  | [], _ :: _, h, _, _, _ => by simp [KeyedRelation] at h
  | _ :: _, [], h, _, _, _ => by simp [KeyedRelation] at h
  | (k, v) :: m, (k', t) :: kvs, h, hnd, e, he => by
    obtain ⟨hk, hR, hrest⟩ := h
    subst hk
    simp only [List.map_cons, nodupKeys, Bool.and_eq_true] at hnd
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨v, by simp, hR⟩
    · obtain ⟨v', hv', hR'⟩ := KeyedRelation.mem hrest hnd.2 e he'
      have hne : e.1 ≠ k := by
        intro heq
        have hmem : k ∈ m.map Prod.fst := by
          rw [← heq, ← KeyedRelation.keys hrest]
          exact List.mem_map_of_mem he'
        simp [hmem] at hnd
      refine ⟨v', ?_, hR'⟩
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
      exact hv'

/-- `subtypeTags` from a per-entry statement: it walks the left type's tags in order,
so an entry-wise fact is exactly what it consumes. -/
theorem subtypeTags_of_mem : ∀ {a b : List (FieldKey × Ty)},
    (∀ e ∈ a, ∃ u, List.lookup e.1 b = some u ∧ subtypeCheck freeAsk e.2 u = true) → subtypeTags freeAsk b a = true
  | [], b, _ => by rw [subtypeTags]
  | (k, t) :: rest, b, h => by
    obtain ⟨u, hu, hsub⟩ := h (k, t) (by simp)
    rw [subtypeTags, Bool.and_eq_true]
    refine ⟨?_, subtypeTags_of_mem fun e he => h e (List.mem_cons_of_mem _ he)⟩
    split
    · rename_i t0 hlk
      rw [lookupBy_eq_lookup] at hlk
      simp only [hu, Option.some.injEq] at hlk
      subst hlk
      exact hsub
    · rename_i hlk
      rw [lookupBy_eq_lookup] at hlk
      rw [hu] at hlk
      cases hlk

/-- Looking a key up through an injective re-tagging of the key list. -/
theorem lookup_zip_map_key {α β γ} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (g : α → β) (hg : ∀ x y, g x = g y → x = y) :
    ∀ (ks : List α) (vs : List γ) (k : α),
      List.lookup (g k) ((ks.map g).zip vs) = List.lookup k (ks.zip vs)
  | [], vs, k => by simp
  | k' :: ks, [], k => by simp
  | k' :: ks, v :: vs, k => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases hk : k = k'
    · subst hk
      simp
    · rw [beq_eq_false_iff_ne.mpr hk, beq_eq_false_iff_ne.mpr (fun h => hk (hg _ _ h))]
      exact lookup_zip_map_key g hg ks vs k

/-- A dense index map's positions, read back: its payloads are the map's, by index. -/
theorem byIndex_get {n : Nat} {kvs : List (Nat × Ty)} {us : List Ty}
    (h : byIndex n kvs = some us) :
    us.length = n ∧ ∀ (i : Nat) (y : Ty), i < n → us[i]? = some y → List.lookup i kvs = some y := by
  rw [byIndex] at h
  obtain ⟨hlen, hget⟩ := mapM_some_get h
  refine ⟨by simpa using hlen, fun i y hi hy => ?_⟩
  exact hget i i y (by simp [hi]) hy

/-- `subtypeSeq` from a positional statement: it pairs the tuples off from the front
and stops at the shorter right-hand side, which is the rule for a tuple below an open one. -/
theorem subtypeSeq_of_get : ∀ {a b : List Ty}, b.length ≤ a.length →
    (∀ (i : Nat) (x y : Ty), a[i]? = some x → b[i]? = some y → subtypeCheck freeAsk x y = true) →
    subtypeSeq freeAsk a b = true
  | _, [], _, _ => by rw [subtypeSeq]
  | [], _ :: _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, h => by
    rw [subtypeSeq, Bool.and_eq_true]
    refine ⟨h 0 x y (by simp) (by simp), subtypeSeq_of_get (by simpa using hlen) fun i u v hu hv =>
      ?_⟩
    exact h (i + 1) u v (by simpa using hu) (by simpa using hv)

/-- Two tuples, each closed or open, related position by position: `subtypeCheck` accepts the
pair when the widths relate (`WidthBelow`) and the lower one lists every position the upper one
does. -/
theorem subtypeCheck_tuples {wm ws : Option TupleWidth} {nm ns : Nat} {um us : List Ty}
    {tm tsub : Ty} (hm : TupleOf wm nm um tm) (hs : TupleOf ws ns us tsub)
    (hlm : um.length = nm) (hls : us.length = ns) (hwidth : WidthBelow wm ws)
    (hlen : us.length ≤ um.length)
    (hpos : ∀ (i : Nat) (x y : Ty), um[i]? = some x → us[i]? = some y → subtypeCheck freeAsk x y = true) :
    subtypeCheck freeAsk tm tsub = true ∧ tm.isRefined = false ∧ tsub.isRefined = false := by
  have hseq := subtypeSeq_of_get hlen hpos
  rcases hm with ⟨rfl, rfl⟩ | ⟨c, rfl, rfl⟩ <;> rcases hs with ⟨rfl, rfl⟩ | ⟨d, rfl, rfl⟩
  · refine ⟨?_, rfl, rfl⟩
    simp only [WidthBelow] at hwidth
    simp only [subtypeCheck, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by omega, hseq⟩
  · exact ⟨by simpa [subtypeCheck] using hseq, rfl, rfl⟩
  · simp [WidthBelow] at hwidth
  · exact ⟨by simpa [subtypeCheck] using hseq, rfl, rfl⟩

/-- `subtypeFields` from a per-field statement: it walks the right type's fields and
demands each on the left, which is record width subtyping. -/
theorem subtypeFields_of_mem : ∀ {a b : List (String × Ty)},
    (∀ e ∈ b, ∃ u, List.lookup e.1 a = some u ∧ subtypeCheck freeAsk u e.2 = true) → subtypeFields freeAsk a b =
      true
  | _, [], _ => by rw [subtypeFields]
  | a, (n, t) :: rest, h => by
    obtain ⟨u, hu, hsub⟩ := h (n, t) (by simp)
    rw [subtypeFields, Bool.and_eq_true]
    refine ⟨?_, subtypeFields_of_mem fun e he => h e (List.mem_cons_of_mem _ he)⟩
    split
    · rename_i t0 hlk
      rw [lookupBy_eq_lookup] at hlk
      simp only [hu, Option.some.injEq] at hlk
      subst hlk
      exact hsub
    · rename_i hlk
      rw [lookupBy_eq_lookup] at hlk
      rw [hu] at hlk
      cases hlk

/-- A list of duplicate-free keys is no longer than one containing all of them. -/
theorem nodupKeys_length_le : ∀ {a b : List FieldKey}, nodupKeys a = true →
    (∀ x ∈ a, x ∈ b) → a.length ≤ b.length
  | [], _, _, _ => by simp
  | x :: as, b, hnd, hsub => by
    simp only [nodupKeys, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hnd
    have hxb : x ∈ b := hsub x (by simp)
    have hsub' : ∀ y ∈ as, y ∈ b.erase x := by
      intro y hy
      have hne : y ≠ x := by
        intro heq
        subst heq
        simp [hy] at hnd
      exact (List.mem_erase_of_ne hne).mpr (hsub y (by simp [hy]))
    have hle := nodupKeys_length_le hnd.2 hsub'
    rw [List.length_erase_of_mem hxb] at hle
    have hpos : 0 < b.length := List.length_pos_of_mem hxb
    simp only [List.length_cons]
    omega

/-- Re-tagging a key list distributes over the zip. -/
theorem zip_map_left {α β γ} (g : α → β) :
    ∀ (ks : List α) (vs : List γ),
      (ks.map g).zip vs = (ks.zip vs).map (fun kv => (g kv.1, kv.2))
  | [], vs => by simp
  | k :: ks, [] => by simp
  | k :: ks, v :: vs => by simpa using zip_map_left g ks vs

/-- An index key is not a name key. -/
theorem idx_ne_name {k : FieldKey} {idxs : List Nat} {names : List String}
    (hi : k ∈ idxs.map FieldKey.idx) (hn : k ∈ names.map FieldKey.name) : False := by
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hi
  obtain ⟨s, -, hs⟩ := List.mem_map.mp hn
  cases hs

/-- A non-empty contained map shares a key, so key lists that cannot share one
refute the containment. Two record slots related by `absorbedBy` therefore materialize at
the same shape: a map of names shares no key with a map of indices. -/
theorem keys_disjoint_absurd {ms ss : List (FieldKey × CompactTy)}
    (hsub : ∀ k ∈ ss.map Prod.fst, k ∈ ms.map Prod.fst) (hne : ss ≠ [])
    (hdisj : ∀ k, k ∈ ms.map Prod.fst → k ∈ ss.map Prod.fst → False) : False := by
  rcases ss with _ | ⟨⟨k, w⟩, rest⟩
  · exact hne rfl
  · have hk : k ∈ ((k, w) :: rest).map Prod.fst := by simp
    exact hdisj k (hsub k hk) hk

/-- The record slot's comparison, stated once for both polarities: the contained
map's materialization is the right-hand side, because a record with more fields is the subtype and a
merge narrows the field set toward whichever operand `absorbedBy` puts
above. `R` is materialization and `Q` is the payload relation. -/
theorem subtypeCheck_record_shapes {R : CompactTy → Ty → Prop} {Q : CompactTy → CompactTy → Prop}
    {ms ss : List (FieldKey × CompactTy)} {wm ws : Option TupleWidth} {tsm tss : List Ty}
    {tm tsub : Ty}
    (hnds : nodupKeys (ss.map Prod.fst) = true)
    (hrelm : KeyedRelation R ms ((ms.map Prod.fst).zip tsm))
    (hrels : KeyedRelation R ss ((ss.map Prod.fst).zip tss))
    (hnes : ss ≠ [])
    (hsub : ∀ k w, ss.lookup k = some w → ∃ v, ms.lookup k = some v ∧ Q v w)
    (hstep : ∀ k v w tv tw, ms.lookup k = some v → ss.lookup k = some w → Q v w →
      R v tv → R w tw → subtypeCheck freeAsk tv tw = true)
    (hwidth : WidthBelow wm ws)
    (hm : (∃ idxs us, indexKeys ms = some idxs ∧ byIndex ms.length (idxs.zip tsm) = some us ∧
            TupleOf wm ms.length us tm) ∨
          (∃ names, nameKeys ms = some names ∧ tm = .record (names.zip tsm)))
    (hs : (∃ idxs us, indexKeys ss = some idxs ∧ byIndex ss.length (idxs.zip tss) = some us ∧
            TupleOf ws ss.length us tsub) ∨
          (∃ names, nameKeys ss = some names ∧ tsub = .record (names.zip tss))) :
    subtypeCheck freeAsk tm tsub = true ∧ tm.isRefined = false ∧ tsub.isRefined = false := by
  have hkeys : ∀ k ∈ ss.map Prod.fst, k ∈ ms.map Prod.fst := by
    intro k hk
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (lookup_of_mem_keys hk)
    obtain ⟨v, hv, -⟩ := hsub k w hw
    exact mem_keys_of_lookup hv
  rcases hm with ⟨idxs₁, u₁, hi₁, hb₁, hof₁⟩ | ⟨names₁, hn₁, rfl⟩ <;>
    rcases hs with ⟨idxs₂, u₂, hi₂, hb₂, hof₂⟩ | ⟨names₂, hn₂, rfl⟩
  · -- Both index-keyed: tuples, compared width and position by position.
    obtain ⟨hlen₁, hget₁⟩ := byIndex_get hb₁
    obtain ⟨hlen₂, hget₂⟩ := byIndex_get hb₂
    have hlen : u₂.length ≤ u₁.length := by
      have hkl := nodupKeys_length_le hnds hkeys
      simp only [List.length_map] at hkl
      omega
    refine subtypeCheck_tuples hof₁ hof₂ hlen₁ hlen₂ hwidth hlen fun i x y hx hy => ?_
    have hinj : ∀ a b : Nat, FieldKey.idx a = FieldKey.idx b → a = b := by
      intro a b h
      cases h
      rfl
    have hix : i < u₁.length := by
      rcases Nat.lt_or_ge i u₁.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hx
        cases hx
    have hiy : i < u₂.length := by
      rcases Nat.lt_or_ge i u₂.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hy
        cases hy
    have hkss : ((ss.map Prod.fst).zip tss).lookup (FieldKey.idx i) = some y := by
      rw [indexKeys_keys hi₂, lookup_zip_map_key FieldKey.idx hinj]
      exact hget₂ i y (by omega) hy
    have hkms : ((ms.map Prod.fst).zip tsm).lookup (FieldKey.idx i) = some x := by
      rw [indexKeys_keys hi₁, lookup_zip_map_key FieldKey.idx hinj]
      exact hget₁ i x (by omega) hx
    obtain ⟨w, hw, hRw⟩ := hrels.lookup' hkss
    obtain ⟨v, hv, hQ⟩ := hsub _ w hw
    obtain ⟨u, hu, hRv⟩ := hrelm.lookup hv
    rw [hkms] at hu
    simp only [Option.some.injEq] at hu
    subst hu
    exact hstep _ v w x y hv hw hQ hRv hRw
  · exact absurd (keys_disjoint_absurd hkeys hnes fun k hk₁ hk₂ =>
      idx_ne_name (indexKeys_keys hi₁ ▸ hk₁) (nameKeys_keys hn₂ ▸ hk₂)) not_false
  · exact absurd (keys_disjoint_absurd hkeys hnes fun k hk₁ hk₂ =>
      idx_ne_name (indexKeys_keys hi₂ ▸ hk₂) (nameKeys_keys hn₁ ▸ hk₁)) not_false
  · -- Both name-keyed: records, compared field by field.
    refine ⟨?_, by simp [Ty.isRefined], by simp [Ty.isRefined]⟩
    rw [subtypeCheck]
    refine subtypeFields_of_mem fun e he => ?_
    have hmem : (FieldKey.name e.1, e.2) ∈ (ss.map Prod.fst).zip tss := by
      rw [nameKeys_keys hn₂, zip_map_left]
      exact List.mem_map_of_mem he
    obtain ⟨w, hw, hRw⟩ := hrels.mem hnds _ hmem
    obtain ⟨v, hv, hQ⟩ := hsub _ w hw
    obtain ⟨u, hu, hRv⟩ := hrelm.lookup hv
    refine ⟨u, ?_, hstep _ v w u e.2 hv hw hQ hRv hRw⟩
    rw [nameKeys_keys hn₁] at hu
    rw [lookup_zip_map_key FieldKey.name (fun _ _ h => by cases h; rfl)] at hu
    exact hu

/-- The record case of `CoalesceMonotoneAt`. A record's fields are covariant and its field set
contravariant, and the merge intersects the set at a positive position and unites it at a negative
one, so in both the contained map's materialization is the
right-hand side. -/
theorem coalesce_monotone_record (pol : Bool) {m₁ m₂ : List (FieldKey × CompactTy)}
    {ca cb : Option (List Predicate)} {ta tb : Ty}
    (hwa : wellFormed (.mk [] (some m₁) none none ca wda) = true)
    (hwb : wellFormed (.mk [] (some m₂) none none cb wdb) = true)
    (ih : ∀ k v w tv tw, m₁.lookup k = some v → m₂.lookup k = some w → absorbedBy pol v w →
      coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) →
      (if pol then subtypeCheck freeAsk tv tw else subtypeCheck freeAsk tw tv) = true)
    (hle : absorbedBy pol (.mk [] (some m₁) none none ca wda) (.mk [] (some m₂) none none cb wdb))
    (ha : coalesce pol (.mk [] (some m₁) none none ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] (some m₂) none none cb wdb) = .ok (some tb)) :
    (if pol then subtypeCheck freeAsk ta tb else subtypeCheck freeAsk tb ta) = true := by
  obtain ⟨hne₁, ts₁, base₁, rfl, hrel₁, hshape₁⟩ := coalesce_record_ok pol ha
  obtain ⟨hne₂, ts₂, base₂, rfl, hrel₂, hshape₂⟩ := coalesce_record_ok pol hb
  rw [wellFormed.eq_def] at hwa hwb
  simp only [Bool.and_eq_true] at hwa hwb
  have hnd₁ : nodupKeys (m₁.map Prod.fst) = true := hwa.1.1.1.2
  have hnd₂ : nodupKeys (m₂.map Prod.fst) = true := hwb.1.1.1.2
  -- A position with no atoms is off the `Int` chain, so `equiv` compares its slots
  -- propositionally, and the merge widens neither side.
  have hrefinements : refinementsEquiv false (mergeSlot pol true none ca true none cb) cb = true := by
    rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
    simp only [Bool.and_eq_true] at hle
    simpa [chainBesideOther, chainRank, widestRank, namesShape] using hle.2
  have hwidth := widthBelow_of_absorbed pol (absorbedBy_width hle)
  rcases ca with _ | p
  · exact absurd hwa.2 (by simp)
  rcases cb with _ | q
  · exact absurd hwb.2 (by simp)
  cases pol
  · obtain ⟨hsc, hnr₂, hnr₁⟩ :=
      subtypeCheck_record_shapes (R := fun v t => coalesce false v = .ok (some t))
        (Q := fun a b => absorbedBy false b a) hnd₁ hrel₂ hrel₁ hne₁
        (fun k w hw => le_of_unionMap (equiv_record_slot hle).1 k w hw)
        (fun k v w tv tw hv hw hQ hRv hRw => by
          simpa using ih k w v tw tv hw hv hQ hRw hRv)
        (by simpa using hwidth) hshape₂ hshape₁
    exact subtypeCheck_attachRefinements hnr₂ hnr₁ hsc
      (freeAsk_of_coherentEntails (CoherentEntails_of_absorbed_false hrefinements))
  · obtain ⟨hsc, hnr₁, hnr₂⟩ :=
      subtypeCheck_record_shapes (R := fun v t => coalesce true v = .ok (some t))
        (Q := absorbedBy true) hnd₂ hrel₁ hrel₂ hne₂
        (fun k w hw =>
          le_of_intersectMap (equiv_record_slot hle).1 (equiv_record_slot hle).2 k w hw)
        (fun k v w tv tw hv hw hQ hRv hRw => by
          simpa using ih k v w tv tw hv hw hQ hRv hRw)
        (by simpa using hwidth) hshape₁ hshape₂
    exact subtypeCheck_attachRefinements hnr₁ hnr₂ hsc
      (freeAsk_of_coherentEntails (CoherentEntails_of_absorbed_true hrefinements))

/-- The variant case of `CoalesceMonotoneAt`, taking the payloads' monotonicity as `ih`. A
variant's tags run with the subtyping edge — a subtype may produce fewer of them — and the merge
unites them at a positive position and intersects them at a negative one, so in both the smaller tag
set is the subtype and the comparison is read with
one orientation twice. -/
theorem coalesce_monotone_variant (pol : Bool) {m₁ m₂ : List (FieldKey × CompactTy)}
    {ca cb : Option (List Predicate)} {ta tb : Ty}
    (hwa : wellFormed (.mk [] none (some m₁) none ca wda) = true)
    (hwb : wellFormed (.mk [] none (some m₂) none cb wdb) = true)
    (ih : ∀ k v w tv tw, m₁.lookup k = some v → m₂.lookup k = some w → absorbedBy pol v w →
      coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) →
      (if pol then subtypeCheck freeAsk tv tw else subtypeCheck freeAsk tw tv) = true)
    (hle : absorbedBy pol (.mk [] none (some m₁) none ca wda) (.mk [] none (some m₂) none cb wdb))
    (ha : coalesce pol (.mk [] none (some m₁) none ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] none (some m₂) none cb wdb) = .ok (some tb)) :
    (if pol then subtypeCheck freeAsk ta tb else subtypeCheck freeAsk tb ta) = true := by
  obtain ⟨kvs₁, rfl, hrel₁⟩ := coalesce_variant_ok pol ha
  obtain ⟨kvs₂, rfl, hrel₂⟩ := coalesce_variant_ok pol hb
  rw [wellFormed.eq_def] at hwa hwb
  simp only [Bool.and_eq_true] at hwa hwb
  have hnd₁ : nodupKeys (m₁.map Prod.fst) = true := hwa.1.1.2.2
  have hnd₂ : nodupKeys (m₂.map Prod.fst) = true := hwb.1.1.2.2
  -- A position with no atoms is off the `Int` chain, so `equiv` compares its slots
  -- propositionally, and the merge widens neither side.
  have hrefinements : refinementsEquiv false (mergeSlot pol true none ca true none cb) cb = true := by
    rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
    simp only [Bool.and_eq_true] at hle
    simpa [chainBesideOther, chainRank, widestRank, namesShape] using hle.2
  have hnr : ∀ kvs : List (FieldKey × Ty), (Ty.variant kvs).isRefined = false := by
    intro kvs
    simp [Ty.isRefined]
  rcases ca with _ | p
  · exact absurd hwa.2 (by simp)
  rcases cb with _ | q
  · exact absurd hwb.2 (by simp)
  cases pol
  · -- Negative: the tags intersect, so `m₂`'s entries drive the comparison.
    refine subtypeCheck_attachRefinements (hnr _) (hnr _) ?_
      (freeAsk_of_coherentEntails (CoherentEntails_of_absorbed_false hrefinements))
    rw [subtypeCheck]
    refine subtypeTags_of_mem fun e he => ?_
    obtain ⟨w, hw, hcw⟩ := hrel₂.mem hnd₂ e he
    obtain ⟨v, hv, hlevw⟩ := le_of_intersectMap (equiv_variant_slot hle).1
      (equiv_variant_slot hle).2 e.1 w hw
    obtain ⟨u, hu, hcv⟩ := hrel₁.lookup hv
    exact ⟨u, hu, ih e.1 v w u e.2 hv hw hlevw hcv hcw⟩
  · -- Positive: the tags union, so `m₁`'s entries drive it.
    refine subtypeCheck_attachRefinements (hnr _) (hnr _) ?_
      (freeAsk_of_coherentEntails (CoherentEntails_of_absorbed_true hrefinements))
    rw [subtypeCheck]
    refine subtypeTags_of_mem fun e he => ?_
    obtain ⟨v, hv, hcv⟩ := hrel₁.mem hnd₁ e he
    obtain ⟨w, hw, hlevw⟩ := le_of_unionMap (equiv_variant_slot hle).1 e.1 v hv
    obtain ⟨u, hu, hcw⟩ := hrel₂.lookup hw
    exact ⟨u, hu, ih e.1 v w e.2 u hv hw hlevw hcv hcw⟩

/-- An atom materializes to a leaf: never a refinement, and a subtype of itself. -/
theorem atomTy_leaf (α : Atom) :
    (atomTy α).isRefined = false ∧ subtypeCheck freeAsk (atomTy α) (atomTy α) = true := by
  cases α <;> simp [atomTy, Ty.isRefined, subtypeCheck]

/-- A singleton `atomShapes` names one of the position's atoms, and every atom there is related to
it in the polarity's direction: equal, or a chain atom that `absorbUIntRanges` dropped beside the
chain's extreme. -/
theorem atomShapes_singleton {pol : Bool} {as : List Atom} {t : Ty}
    (h : atomShapes pol as = [t]) :
    (∃ α ∈ as, atomTy α = t) ∧ ∀ α ∈ as,
      (if pol then subtypeCheck freeAsk (atomTy α) t else subtypeCheck freeAsk t (atomTy α)) = true := by
  unfold atomShapes at h
  have ht : t ∈ (as.map atomTy).eraseDups :=
    mem_of_mem_absorbUIntRanges (pol := pol) (by rw [h]; simp)
  refine ⟨List.mem_map.mp (List.mem_eraseDups.mp ht), fun α hα => ?_⟩
  have hx : atomTy α ∈ (as.map atomTy).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_map_of_mem hα)
  obtain ⟨-, hrefl⟩ := atomTy_leaf α
  generalize (as.map atomTy).eraseDups = L at h hx ht
  generalize atomTy α = x at hx hrefl
  have hkept : ∀ y ∈ absorbUIntRanges pol L, y = t := fun y hy => by
    rw [h] at hy
    simpa using hy
  cases hxc : inIntChain x
  · obtain rfl := hkept x (List.mem_filter.mpr ⟨hx, by simp [hxc]⟩)
    split <;> exact hrefl
  · obtain ⟨m, hm, -, hmax⟩ := exists_intChain_extreme pol hx hxc
    obtain rfl := hkept m (mem_absorbUIntRanges_of_extreme hm hmax)
    have hrel := hmax x hx hxc
    cases pol <;> simp only [intChainToward, Bool.false_eq_true, ↓reduceIte] at hrel ⊢ <;>
      exact subtypeCheck_of_intChainLe hrel

/-- Two atoms related both ways are one atom: the only edges between distinct atoms are a range
below a wider range and a range below `Int`, and neither has a converse. -/
theorem atomTy_antisymm (α β : Atom)
    (h1 : subtypeCheck freeAsk (atomTy α) (atomTy β) = true)
    (h2 : subtypeCheck freeAsk (atomTy β) (atomTy α) = true) : atomTy α = atomTy β := by
  cases α <;> cases β <;> simp_all [atomTy, subtypeCheck, Ty.peel] <;> omega

/-- An atom is on the `Int` chain exactly when its type is `Int` or a range. -/
theorem inIntChain_atomTy (α : Atom) : inIntChain (atomTy α) = α.chainRank.isSome := by
  rcases α with (b | n | s | _) <;> (try cases b) <;> rfl

/-- Two related atoms are both on the `Int` chain or both off it. -/
theorem chainRank_isSome_of_rel {x y : Atom}
    (h : subtypeCheck freeAsk (atomTy x) (atomTy y) = true) :
    x.chainRank.isSome = y.chainRank.isSome := by
  rcases x with (b | n | s | _) <;> rcases y with (b' | n' | s' | _) <;> (try cases b) <;>
    (try cases b') <;> simp_all [atomTy, subtypeCheck, Atom.chainRank, Ty.peel]

/-- An atom below another ranks no wider on the `Int` chain. -/
theorem omax_chainRank_of_rel {x y : Atom}
    (h : subtypeCheck freeAsk (atomTy x) (atomTy y) = true) :
    ChainRank.omax x.chainRank y.chainRank = y.chainRank := by
  rcases x with (b | n | s | _) <;> rcases y with (b' | n' | s' | _) <;> (try cases b) <;>
    (try cases b') <;>
    simp_all [atomTy, subtypeCheck, Atom.chainRank, Ty.peel, ChainRank.omax, ChainRank.max]

/-- A member of a list above every other member holds the list's widest rank. -/
theorem widestRank_of_top {l : List Atom} {a : Atom} (ha : a ∈ l)
    (htop : ∀ x ∈ l, subtypeCheck freeAsk (atomTy x) (atomTy a) = true) :
    widestRank l = a.chainRank := by
  have h1 := omax_widestRank_of_mem ha
  have h2 := omax_widestRank_le (r := a.chainRank) fun x hx => omax_chainRank_of_rel (htop x hx)
  rw [ChainRank.omax_comm] at h2
  exact h1.symm.trans h2

/-- An assignment satisfying an atom's base bound satisfies the bound of its rank. -/
theorem rankBound_of_baseBound {α : Atom} {r : ChainRank} {a : Predicate → Bool}
    (hr : α.chainRank = some r) (h : Predicate.allHold a (baseBound (atomTy α)) = true) :
    rankBound a r = true := by
  rcases α with (b | n | s | _) <;> (try cases b) <;>
    simp only [Atom.chainRank, reduceCtorEq, Option.some.injEq] at hr
  · subst hr
    rfl
  · subst hr
    exact h

/-- The atoms case of `CoalesceMonotoneAt`: a position whose only content is atoms and
refinements. Both operands materialize to the same atom, because the merge unions the atom lists and
`absorbedBy` says the union is the upper operand's, and the refinement slots
then compare by containment in the polarity's direction. -/
theorem coalesce_monotone_atoms (pol : Bool) {as bs : List Atom} {ca cb : Option (List Predicate)}
    {ta tb : Ty}
    (hwa : wellFormed (.mk as none none none ca wda) = true)
    (hwb : wellFormed (.mk bs none none none cb wdb) = true)
    (hle : absorbedBy pol (.mk as none none none ca wda) (.mk bs none none none cb wdb))
    (ha : coalesce pol (.mk as none none none ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk bs none none none cb wdb) = .ok (some tb)) :
    (if pol then subtypeCheck freeAsk ta tb else subtypeCheck freeAsk tb ta) = true := by
  rw [coalesce_atoms] at ha hb
  -- Exactly one shape survives on each side, or the position did not materialize.
  rcases hda : atomShapes pol as with _ | ⟨α, αs⟩ <;> rw [hda] at ha
  · exact absurd ha (by simp)
  rcases αs with _ | ⟨_, _⟩
  case cons.cons => exact absurd ha (by simp)
  rcases hdb : atomShapes pol bs with _ | ⟨β, βs⟩ <;> rw [hdb] at hb
  · exact absurd hb (by simp)
  rcases βs with _ | ⟨_, _⟩
  case cons.cons => exact absurd hb (by simp)
  simp only [Except.ok.injEq, Option.some.injEq] at ha hb
  subst ha hb
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨hat, -⟩, -⟩, -⟩, -⟩, hcl⟩ := hle
  -- The atom lists union, so `absorbedBy` forces `as ⊆ bs`, and the atom `as` settles to is
  -- then one of `bs`'s, related to the one `bs` settles to in the polarity's direction.
  obtain ⟨⟨a, hain, rfl⟩, htopa⟩ := atomShapes_singleton hda
  obtain ⟨⟨b, hbin, rfl⟩, hbrel⟩ := atomShapes_singleton hdb
  have hsub : ∀ x ∈ as, x ∈ bs := fun x hx => by
    simpa using (List.all_eq_true.mp hat) x (by simp [hx])
  have hrel := hbrel a (hsub a hain)
  -- Every atom of `bs` is related to `b`, so the merged atoms all sit on the `Int` chain or all off
  -- it, as `b` does.
  have hside : ∀ x ∈ as ++ bs, x.chainRank.isSome = b.chainRank.isSome := by
    intro x hx
    have hxb : x ∈ bs := by
      rcases List.mem_append.mp hx with hx | hx
      · exact hsub x hx
      · exact hx
    have := hbrel x hxb
    cases pol
    · exact (chainRank_isSome_of_rel (by simpa using this)).symm
    · exact chainRank_isSome_of_rel (by simpa using this)
  have hany : ∀ (f : Atom → Bool) (c : Bool), (∀ x ∈ as ++ bs, f x = c) → (as ++ bs).any f = c := by
    intro f c hf
    cases c
    · exact List.any_eq_false.mpr fun x hx => by simp [hf x hx]
    · exact List.any_eq_true.mpr ⟨b, by simp [hbin], hf b (by simp [hbin])⟩
  have hon : (as ++ bs).any (·.chainRank.isSome) = b.chainRank.isSome := hany _ _ hside
  have hoff : (as ++ bs).any (·.chainRank.isNone) = !b.chainRank.isSome :=
    hany _ _ fun x hx => by rw [← hside x hx]; cases x.chainRank <;> rfl
  -- A position with atoms has a refinement slot (`wellFormed`), so both sides are `some`.
  have hasne : ¬ as.isEmpty = true := by
    intro h
    rw [List.isEmpty_iff.mp h] at hain
    simp at hain
  have hbsne : ¬ bs.isEmpty = true := by
    intro h
    rw [List.isEmpty_iff.mp h] at hbin
    simp at hbin
  rw [wellFormed.eq_def] at hwa hwb
  simp only [Bool.and_eq_true] at hwa hwb
  rcases ca with _ | p
  · exact absurd hwa.2 (by simp [hasne])
  rcases cb with _ | q
  · exact absurd hwb.2 (by simp [hbsne])
  obtain ⟨hnra, -⟩ := atomTy_leaf a
  obtain ⟨hnrb, -⟩ := atomTy_leaf b
  -- Both sides name a shape, so each contributes its refinements. The merged position holds no
  -- atom of the chain beside one off it, so `equiv` compares the slots, as integers where `b` is on
  -- the chain.
  have hsa : (CompactTy.mk as none none none (some p) wda).namesShape = true := by
    cases h : as.isEmpty
    · simp [namesShape, h]
    · exact absurd h hasne
  have hsb : (CompactTy.mk bs none none none (some q) wdb).namesShape = true := by
    cases h : bs.isEmpty
    · simp [namesShape, h]
    · exact absurd h hbsne
  rw [hsa, hsb] at hcl
  simp only [chainBesideOther, chainRank, offChain, widestRank_isSome, hon, hoff,
    Option.isSome_none, Bool.or_false, Bool.and_not_self, Bool.false_or] at hcl
  have hab : inIntChain (atomTy a) = b.chainRank.isSome := by
    rw [inIntChain_atomTy]
    exact hside a (List.mem_append_left _ hain)
  cases pol
  · -- Negative: `b`'s refinements entail `a`'s over `b`'s base.
    simp only [Bool.false_eq_true, ↓reduceIte] at hrel
    refine subtypeCheck_attachRefinements hnrb hnra hrel (freeAsk_of_reads fun α hα _ hq => ?_)
    rw [inIntChain_atomTy] at hα
    exact reads_of_absorbed_false hcl hα hq
  · -- Positive: `a`'s refinements, within `a`'s own bound, entail `b`'s. The merge widens `a`'s
    -- side by the bound of `as`'s widest rank, which is `a`'s, and `a`'s base bound keeps it.
    simp only [↓reduceIte] at hrel htopa
    refine subtypeCheck_attachRefinements hnra hnrb hrel (freeAsk_of_reads fun α hα hbase hp => ?_)
    rw [hab] at hα
    refine reads_of_absorbed_true hcl hα ?_ hp
    rw [widestRank_of_top hain htopa]
    rcases hra : a.chainRank with _ | r
    · rfl
    rcases widestRank bs with _ | w
    · rfl
    simp [keptBy, ChainRank.keepsBy, rankBound_of_baseBound hra hbase]

/-- The atoms case, as an instance of the gate the sample measures. -/
theorem coalesce_monotone_at_atoms (pol : Bool) {as bs : List Atom}
    {ca cb : Option (List Predicate)}
    (hwa : wellFormed (.mk as none none none ca wda) = true)
    (hwb : wellFormed (.mk bs none none none cb wdb) = true) :
    CoalesceMonotoneAt pol (.mk as none none none ca wda) (.mk bs none none none cb wdb) = true := by
  rw [CoalesceMonotoneAt]
  split
  · rename_i hle
    split
    · rename_i ta tb ha hb
      exact coalesce_monotone_atoms pol hwa hwb hle ha hb
    · rfl
  · rfl

/-! ## The function case

Under `wellFormed` a function slot carries one domain, so both readings coincide: a `data` slot's
single alternative survives dedup, and a `compute` slot's meet-fold over an
empty tail is that alternative. -/

/-- `coalesce` on a position whose only content is a `data` function slot. -/
theorem coalesce_fun_data_ok (pol : Bool) {d cod : CompactTy} {c : Option (List Predicate)}
    {ty : Ty} (h : coalesce pol (.mk [] none none (some (.data, d, cod)) c wd) = .ok (some ty)) :
    ∃ dt ct, coalesce (!pol) d = .ok (some dt) ∧ coalesce pol cod = .ok (some ct) ∧
      ty = attachRefinements (.fn none .data dt ct) c := by
  rcases hf : funShapes pol (.mk [] none none (some (KindMerge.data, d, cod)) c wd) with e | x <;>
    rw [coalesce_fun_only, hf] at h
  · cases h
  rcases x with _ | base
  · cases h
  cases h
  rw [funShapes] at hf
  -- A `data` domain denoting several alternatives is the domain join, so it did not
  -- materialize; the surviving branch is the single-domain one.
  by_cases hs : denotesSeveralDomains d = true
  · exfalso
    revert hf
    rcases hc : coalesce pol cod with e | oc <;> simp [hs, hc, Bind.bind, Except.bind]
  simp [hs] at hf
  rcases hc : coalesce pol cod with e | oc
  · simp [hc] at hf
    cases hf
  rcases hd : coalesce (!pol) d with e | od
  · simp [hc, hd] at hf
    cases hf
  rcases od with _ | dt
  · simp [hc, hd, funTy, Functor.map, Except.map, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop] at hf
    cases hf
  rcases oc with _ | ct
  · simp [hc, hd, funTy, Functor.map, Except.map, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop] at hf
    cases hf
  refine ⟨dt, ct, rfl, rfl, ?_⟩
  rw [hc, hd] at hf
  replace hf : (Except.ok (some (Ty.fn none FunKind.data dt ct)) : Except CoalesceError (Option Ty))
      = .ok (some base) := hf
  cases hf
  rfl

/-- `coalesce` on a position whose only content is a `compute` function slot. -/
theorem coalesce_fun_compute_ok (pol : Bool) {d cod : CompactTy} {c : Option (List Predicate)}
    {ty : Ty}
    (h : coalesce pol (.mk [] none none (some (.compute, d, cod)) c wd) = .ok (some ty)) :
    ∃ dt ct, coalesce (!pol) d = .ok (some dt) ∧ coalesce pol cod = .ok (some ct) ∧
      ty = attachRefinements (.fn none .compute dt ct) c := by
  rcases hf : funShapes pol (.mk [] none none (some (KindMerge.compute, d, cod)) c wd) with e | x <;>
    rw [coalesce_fun_only, hf] at h
  · cases h
  rcases x with _ | base
  · cases h
  cases h
  rw [funShapes] at hf
  -- A `compute` slot's guard is off whatever the domain denotes: only a `data` reading
  -- takes several atoms for alternatives.
  simp at hf
  rcases hc : coalesce pol cod with e | oc
  · simp [hc] at hf
    cases hf
  rcases hd : coalesce (!pol) d with e | od
  · simp [hc, hd] at hf
    cases hf
  rcases od with _ | dt
  · simp [hc, hd, funTy, Functor.map, Except.map] at hf
    cases hf
  rcases oc with _ | ct
  · simp [hc, hd, funTy, Functor.map, Except.map] at hf
    cases hf
  refine ⟨dt, ct, rfl, rfl, ?_⟩
  rw [hc, hd] at hf
  replace hf :
    (Except.ok (some (Ty.fn none FunKind.compute dt ct)) : Except CoalesceError (Option Ty))
      = .ok (some base) := hf
  cases hf
  rfl

/-- Equivalent positions are below each other, at either polarity. -/
theorem absorbedBy_of_equiv (p : Bool) {x y : CompactTy} (h : equiv x y = true)
    (hwy : wellFormed y = true) :
    absorbedBy p x y :=
  equiv_trans _ _ _ (merge_congr_left p x y y h) (merge_idem p y hwy)

/-- `absorbedBy` on a function-slot position, read off slot by slot. The kinds must agree,
because a mixed join is `conflict` and `wellFormed` excludes that; the codomains are related at the
outer polarity; and the domains are equivalent at a positive position, where they accumulate, and
related at the flipped polarity at a negative
one, where they meet. -/
theorem equiv_fun_slot {pol : Bool} {k₁ k₂ : KindMerge} {d₁ d₂ cod₁ cod₂ : CompactTy}
    {ca cb : Option (List Predicate)}
    (hk₁ : k₁ ≠ .conflict) (hk₂ : k₂ ≠ .conflict) (hu₁ : k₁ ≠ .unknown)
    (hle : absorbedBy pol (.mk [] none none (some (k₁, d₁, cod₁)) ca wda)
                  (.mk [] none none (some (k₂, d₂, cod₂)) cb wdb)) :
    k₁ = k₂ ∧ absorbedBy pol cod₁ cod₂ ∧ absorbedBy (!pol) d₁ d₂ := by
  rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, ⟨⟨hkind, hsd⟩, hcod⟩⟩, -⟩ := hle
  have hkk : k₁ = k₂ := by
    rcases k₁ <;> rcases k₂ <;> simp_all [joinKind, mergeFun]
  subst hkk
  simp only [mergeFun] at hsd hcod
  exact ⟨rfl, by simpa [absorbedBy] using hcod, by simpa [absorbedBy] using hsd⟩

/-- A function edge from its parts: the domain is contravariant, and invariant when
both sides are `data`, because a collection's domain is its data. -/
theorem subtypeCheck_fn (kf : FunKind) {dt₁ dt₂ ct₁ ct₂ : Ty}
    (hdom : subtypeCheck freeAsk dt₂ dt₁ = true)
    (hinv : kf = .data → subtypeCheck freeAsk dt₁ dt₂ = true)
    (hcod : subtypeCheck freeAsk ct₁ ct₂ = true) :
    subtypeCheck freeAsk (.fn none kf dt₁ ct₁) (.fn none kf dt₂ ct₂) = true := by
  cases kf
  · simpa [subtypeCheck, kindOkBool] using ⟨hdom, hcod⟩
  · simpa [subtypeCheck, kindOkBool] using ⟨⟨hdom, hinv rfl⟩, hcod⟩

/-- The function case of `CoalesceMonotoneAt`. The domains merge at the flipped polarity, so
the domain edge runs the other way — contravariance — and a `data` slot needs it in both directions,
because `subtypeCheck` reads a data domain invariantly. A positive merge accumulates the
alternatives and `absorbedBy` collapses them to one, which supplies that agreement; a negative merge
takes their meet and supplies only one direction, so it is assumed (`hagree`), and the shape it
excludes is the one `Ty` gives no
bound for. -/
theorem coalesce_monotone_fun (pol : Bool) {k₁ k₂ : KindMerge} {d₁ d₂ cod₁ cod₂ : CompactTy}
    {ca cb : Option (List Predicate)} {ta tb : Ty}
    (hwa : wellFormed (.mk [] none none (some (k₁, d₁, cod₁)) ca wda) = true)
    (hwb : wellFormed (.mk [] none none (some (k₂, d₂, cod₂)) cb wdb) = true)
    (hk₁ : k₁ = .data ∨ k₁ = .compute) (hk₂ : k₂ = .data ∨ k₂ = .compute)
    (hagree : k₁ = .data → equiv d₁ d₂ = true)
    (ihd : ∀ (x y : CompactTy) (tx ty' : Ty), ((x = d₁ ∧ y = d₂) ∨ (x = d₂ ∧ y = d₁)) →
      absorbedBy (!pol) x y → coalesce (!pol) x = .ok (some tx) →
      coalesce (!pol) y = .ok (some ty') →
      (if !pol then subtypeCheck freeAsk tx ty' else subtypeCheck freeAsk ty' tx) = true)
    (ihc : ∀ (tx ty' : Ty), absorbedBy pol cod₁ cod₂ →
      coalesce pol cod₁ = .ok (some tx) → coalesce pol cod₂ = .ok (some ty') →
      (if pol then subtypeCheck freeAsk tx ty' else subtypeCheck freeAsk ty' tx) = true)
    (hle : absorbedBy pol (.mk [] none none (some (k₁, d₁, cod₁)) ca wda)
                  (.mk [] none none (some (k₂, d₂, cod₂)) cb wdb))
    (ha : coalesce pol (.mk [] none none (some (k₁, d₁, cod₁)) ca wda) = .ok (some ta))
    (hb : coalesce pol (.mk [] none none (some (k₂, d₂, cod₂)) cb wdb) = .ok (some tb)) :
    (if pol then subtypeCheck freeAsk ta tb else subtypeCheck freeAsk tb ta) = true := by
  rw [wellFormed.eq_def] at hwa hwb
  simp only [Bool.and_eq_true] at hwa hwb
  have hwd₁ : wellFormed d₁ = true := hwa.1.2.1.2
  have hwd₂ : wellFormed d₂ = true := hwb.1.2.1.2
  obtain ⟨rfl, hlec, hdom⟩ :=
    equiv_fun_slot (by rcases hk₁ with rfl | rfl <;> simp) (by rcases hk₂ with rfl | rfl <;> simp)
      (by rcases hk₁ with rfl | rfl <;> simp) hle
  -- A position with no atoms is off the `Int` chain, so `equiv` compares its slots
  -- propositionally, and the merge widens neither side.
  have hrefinements : refinementsEquiv false (mergeSlot pol true none ca true none cb) cb = true := by
    rw [absorbedBy, merge.eq_def, equiv.eq_def] at hle
    simp only [Bool.and_eq_true] at hle
    simpa [chainBesideOther, chainRank, widestRank, namesShape] using hle.2
  -- The two domains agree whenever the kind demands invariance.
  have heqd : k₁ = .data → equiv d₁ d₂ = true := hagree
  rcases ca with _ | p
  · exact absurd hwa.2 (by simp)
  rcases cb with _ | q
  · exact absurd hwb.2 (by simp)
  have hnr : ∀ (kf : FunKind) (x y : Ty), (Ty.fn none kf x y).isRefined = false := by
    intro kf x y
    simp [Ty.isRefined]
  rcases hk₁ with rfl | rfl
  · obtain ⟨dt₁, ct₁, hd₁, hc₁, rfl⟩ := coalesce_fun_data_ok pol ha
    obtain ⟨dt₂, ct₂, hd₂, hc₂, rfl⟩ := coalesce_fun_data_ok pol hb
    have hfwd := ihd d₁ d₂ dt₁ dt₂ (Or.inl ⟨rfl, rfl⟩)
      (absorbedBy_of_equiv _ (heqd rfl) hwd₂) hd₁ hd₂
    have hbwd := ihd d₂ d₁ dt₂ dt₁ (Or.inr ⟨rfl, rfl⟩)
      (absorbedBy_of_equiv _ (equiv_symm _ _ (heqd rfl)) hwd₁) hd₂ hd₁
    have hcc := ihc ct₁ ct₂ hlec hc₁ hc₂
    cases pol
    · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true] at hfwd hbwd hcc ⊢
      exact subtypeCheck_attachRefinements (hnr _ _ _) (hnr _ _ _)
        (subtypeCheck_fn .data hfwd (fun _ => hbwd) hcc)
        (freeAsk_of_coherentEntails (CoherentEntails_of_absorbed_false hrefinements))
    · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false] at hfwd hbwd hcc ⊢
      exact subtypeCheck_attachRefinements (hnr _ _ _) (hnr _ _ _)
        (subtypeCheck_fn .data hfwd (fun _ => hbwd) hcc)
        (freeAsk_of_coherentEntails (CoherentEntails_of_absorbed_true hrefinements))
  · obtain ⟨dt₁, ct₁, hd₁, hc₁, rfl⟩ := coalesce_fun_compute_ok pol ha
    obtain ⟨dt₂, ct₂, hd₂, hc₂, rfl⟩ := coalesce_fun_compute_ok pol hb
    have hcc := ihc ct₁ ct₂ hlec hc₁ hc₂
    cases pol
    · have hd := ihd d₁ d₂ dt₁ dt₂ (Or.inl ⟨rfl, rfl⟩) (by simpa using hdom) hd₁ hd₂
      simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true] at hd hcc ⊢
      exact subtypeCheck_attachRefinements (hnr _ _ _) (hnr _ _ _)
        (subtypeCheck_fn .compute hd (fun h => absurd h (by simp)) hcc)
        (freeAsk_of_coherentEntails (CoherentEntails_of_absorbed_false hrefinements))
    · have hd := ihd d₁ d₂ dt₁ dt₂ (Or.inl ⟨rfl, rfl⟩) hdom hd₁ hd₂
      simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false] at hd hcc ⊢
      exact subtypeCheck_attachRefinements (hnr _ _ _) (hnr _ _ _)
        (subtypeCheck_fn .compute hd (fun h => absurd h (by simp)) hcc)
        (freeAsk_of_coherentEntails (CoherentEntails_of_absorbed_true hrefinements))

/-- `concrete`, projected onto a record slot's key walk. -/
theorem concrete_record_keys {as : List Atom} {ma : List (FieldKey × CompactTy)} {v f c}
    (h : concrete (.mk as (some ma) v f c wd) = true) :
    wellFormedKeys ma (ma.map Prod.fst) = true ∧ kindResolvedKeys ma (ma.map Prod.fst) = true := by
  simp only [concrete, Bool.and_eq_true] at h
  obtain ⟨hw, hk⟩ := h
  rw [wellFormed.eq_def] at hw
  rw [kindResolved.eq_def] at hk
  simp only [Bool.and_eq_true] at hw hk
  exact ⟨hw.1.1.1.1, hk.1.1⟩

/-- `concrete`, projected onto a variant slot's key walk. -/
theorem concrete_variant_keys {as : List Atom} {ma : List (FieldKey × CompactTy)} {r f c}
    (h : concrete (.mk as r (some ma) f c wd) = true) :
    wellFormedKeys ma (ma.map Prod.fst) = true ∧ kindResolvedKeys ma (ma.map Prod.fst) = true := by
  simp only [concrete, Bool.and_eq_true] at h
  obtain ⟨hw, hk⟩ := h
  rw [wellFormed.eq_def] at hw
  rw [kindResolved.eq_def] at hk
  simp only [Bool.and_eq_true] at hw hk
  exact ⟨hw.1.1.2.1, hk.1.2⟩

/-- `concrete`, projected onto a function slot. One domain is the slot's type now, so this only
splits the two invariants: `wellFormed` rules out `conflict`, `kindResolved` rules out `unknown`. -/
theorem concrete_fun {as : List Atom} {k : KindMerge} {d cod : CompactTy} {c}
    (h : concrete (.mk as none none (some (k, d, cod)) c wd) = true) :
    concrete d = true ∧ concrete cod = true ∧ (k = .data ∨ k = .compute) := by
  simp only [concrete, Bool.and_eq_true] at h
  obtain ⟨hw, hk⟩ := h
  rw [wellFormed.eq_def] at hw
  rw [kindResolved.eq_def] at hk
  simp only [Bool.and_eq_true] at hw hk
  obtain ⟨⟨-, hwf⟩, -⟩ := hw
  obtain ⟨-, hkf⟩ := hk
  simp only [bne_iff_ne, ne_eq] at hwf
  simp only [Bool.or_eq_true, beq_iff_eq] at hkf
  refine ⟨?_, ?_, hkf.1.1⟩
  · simp only [concrete, Bool.and_eq_true]
    exact ⟨hwf.1.2, hkf.1.2⟩
  · simp only [concrete, Bool.and_eq_true]
    exact ⟨hwf.2, hkf.2⟩

/-! ## The lemma, assembled

Fuel on the summed size, symmetric because the function case applies the hypothesis to its domains
in both directions. Materializing pins each position to one of four shapes (`coalesce_shape`), and
`absorbedBy` refutes every pairing of different
ones, so each surviving case is the matching slot's. -/

theorem coalesce_monotone : ∀ (n : Nat) (pol : Bool) (a b : CompactTy), sizeOf a + sizeOf b < n →
    concrete a = true → concrete b = true → DataAgree pol a b = true → absorbedBy pol a b →
    ∀ (ta tb : Ty), coalesce pol a = .ok (some ta) → coalesce pol b = .ok (some tb) →
    (if pol then subtypeCheck freeAsk ta tb else subtypeCheck freeAsk tb ta) = true := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ hfuel
    exact absurd hfuel (by omega)
  | succ n ih =>
    intro pol a b hfuel hga hgb hagree hle ta tb ha hb
    obtain ⟨as, ra, va, fa, ca, wda⟩ := a
    obtain ⟨bs, rb, vb, fb, cb, wdb⟩ := b
    -- `concrete` and the pair condition, projected onto a shared keyed payload.
    have hkeyed : ∀ (ma mb : List (FieldKey × CompactTy)),
        wellFormedKeys ma (ma.map Prod.fst) = true → wellFormedKeys mb (mb.map Prod.fst) = true →
        kindResolvedKeys ma (ma.map Prod.fst) = true →
        kindResolvedKeys mb (mb.map Prod.fst) = true →
        DataAgreeKeys pol ma mb (ma.map Prod.fst) = true →
        sizeOf ma + sizeOf mb < n →
        ∀ k v w tv tw, ma.lookup k = some v → mb.lookup k = some w → absorbedBy pol v w →
          coalesce pol v = .ok (some tv) → coalesce pol w = .ok (some tw) →
          (if pol then subtypeCheck freeAsk tv tw else subtypeCheck freeAsk tw tv) = true := by
      intro ma mb hwa hwb hka hkb hda hsz k v w tv tw hv hw hlevw hcv hcw
      have hsv := lookup_sizeOf hv
      have hsw := lookup_sizeOf hw
      refine ih pol v w (by omega) ?_ ?_ ?_ hlevw tv tw hcv hcw
      · simp only [concrete, Bool.and_eq_true]
        exact ⟨wfKeys_iff.mp hwa k (mem_keys_of_lookup hv) v hv,
          kindResolvedKeys_iff.mp hka k (mem_keys_of_lookup hv) v hv⟩
      · simp only [concrete, Bool.and_eq_true]
        exact ⟨wfKeys_iff.mp hwb k (mem_keys_of_lookup hw) w hw,
          kindResolvedKeys_iff.mp hkb k (mem_keys_of_lookup hw) w hw⟩
      · exact DataAgreeKeys_iff.mp hda k (mem_keys_of_lookup hv) v w hv hw
    rcases coalesce_shape pol ha with
        ⟨hane, rfl, rfl, rfl⟩ | ⟨rfl, ⟨ma, rfl⟩, rfl, rfl⟩ | ⟨rfl, rfl, ⟨ma, rfl⟩, rfl⟩
      | ⟨rfl, rfl, rfl, ⟨ga, rfl⟩⟩ <;>
      rcases coalesce_shape pol hb with
          ⟨hbne, rfl, rfl, rfl⟩ | ⟨rfl, ⟨mb, rfl⟩, rfl, rfl⟩ | ⟨rfl, rfl, ⟨mb, rfl⟩, rfl⟩
        | ⟨rfl, rfl, rfl, ⟨gb, rfl⟩⟩
    · simp only [concrete, Bool.and_eq_true] at hga hgb
      exact coalesce_monotone_atoms pol hga.1 hgb.1 hle ha hb
    · exact absurd (List.eq_nil_iff_forall_not_mem.mpr
        (fun x hx => by simpa using absorbedBy_atoms_sub hle x hx)) hane
    · exact absurd (List.eq_nil_iff_forall_not_mem.mpr
        (fun x hx => by simpa using absorbedBy_atoms_sub hle x hx)) hane
    · exact absurd (List.eq_nil_iff_forall_not_mem.mpr
        (fun x hx => by simpa using absorbedBy_atoms_sub hle x hx)) hane
    · exact absurd hle (fun h => absorbedBy_record_absurd h)
    · obtain ⟨hwka, hkka⟩ := concrete_record_keys hga
      obtain ⟨hwkb, hkkb⟩ := concrete_record_keys hgb
      have hda : DataAgreeKeys pol ma mb (ma.map Prod.fst) = true := by
        simp only [DataAgree, Bool.and_eq_true] at hagree
        exact hagree.1.1
      have hsz : sizeOf ma + sizeOf mb < n := by
        simp at hfuel
        omega
      simp only [concrete, Bool.and_eq_true] at hga hgb
      exact coalesce_monotone_record pol hga.1 hgb.1
        (hkeyed ma mb hwka hwkb hkka hkkb hda hsz) hle ha hb
    · exact absurd hle (fun h => absorbedBy_record_absurd h)
    · exact absurd hle (fun h => absorbedBy_record_absurd h)
    · exact absurd hle (fun h => absorbedBy_variant_absurd h)
    · exact absurd hle (fun h => absorbedBy_variant_absurd h)
    · obtain ⟨hwka, hkka⟩ := concrete_variant_keys hga
      obtain ⟨hwkb, hkkb⟩ := concrete_variant_keys hgb
      have hda : DataAgreeKeys pol ma mb (ma.map Prod.fst) = true := by
        simp only [DataAgree, Bool.and_eq_true] at hagree
        exact hagree.1.2
      have hsz : sizeOf ma + sizeOf mb < n := by
        simp at hfuel
        omega
      simp only [concrete, Bool.and_eq_true] at hga hgb
      exact coalesce_monotone_variant pol hga.1 hgb.1
        (hkeyed ma mb hwka hwkb hkka hkkb hda hsz) hle ha hb
    · exact absurd hle (fun h => absorbedBy_variant_absurd h)
    · exact absurd hle (fun h => absorbedBy_fun_absurd h)
    · exact absurd hle (fun h => absorbedBy_fun_absurd h)
    · exact absurd hle (fun h => absorbedBy_fun_absurd h)
    · obtain ⟨k₁, d₁, cod₁⟩ := ga
      obtain ⟨k₂, d₂, cod₂⟩ := gb
      obtain ⟨hgd₁, hgc₁, hk₁⟩ := concrete_fun hga
      obtain ⟨hgd₂, hgc₂, hk₂⟩ := concrete_fun hgb
      simp only [DataAgree, Bool.and_eq_true] at hagree
      obtain ⟨-, ⟨⟨hkind, hdd⟩, hddrev⟩, hdc⟩ := hagree
      have ihd : ∀ (x y : CompactTy) (tx ty' : Ty), ((x = d₁ ∧ y = d₂) ∨ (x = d₂ ∧ y = d₁)) →
          absorbedBy (!pol) x y → coalesce (!pol) x = .ok (some tx) →
          coalesce (!pol) y = .ok (some ty') →
          (if !pol then subtypeCheck freeAsk tx ty' else subtypeCheck freeAsk ty' tx) = true := by
        intro x y tx ty' hxy hlexy hcx hcy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ih (!pol) x y (by simp at hfuel; omega) hgd₁ hgd₂ hdd hlexy tx ty' hcx hcy
        · exact ih (!pol) x y (by simp at hfuel; omega) hgd₂ hgd₁ hddrev hlexy tx ty' hcx hcy
      have ihc : ∀ (tx ty' : Ty), absorbedBy pol cod₁ cod₂ →
          coalesce pol cod₁ = .ok (some tx) → coalesce pol cod₂ = .ok (some ty') →
          (if pol then subtypeCheck freeAsk tx ty' else subtypeCheck freeAsk ty' tx) = true := by
        intro tx ty' hlec hcx hcy
        exact ih pol cod₁ cod₂ (by simp at hfuel; omega) hgc₁ hgc₂ hdc hlec tx ty' hcx hcy
      -- `DataAgree` states the domain edge at both polarities now, so the hypothesis is
      -- read straight off it.
      have hagr : k₁ = KindMerge.data → equiv d₁ d₂ = true := by
        intro hkd
        subst hkd
        simpa using hkind
      simp only [concrete, Bool.and_eq_true] at hga hgb
      exact coalesce_monotone_fun pol hga.1 hgb.1 hk₁ hk₂ hagr ihd ihc hle ha hb

/-! ## Transport: soundness is monotonicity, twice

`absorbedBy_merge_left` and `absorbedBy_merge_right` put both operands below the merge in the order
the merge induces, and monotonicity carries that order to `Subtyping`. So the
soundness half is not a separate argument — it is two instances of `CoalesceMonotoneAt`. -/

theorem merge_is_a_bound_of_monotone (pol : Bool) (a b : CompactTy) (hwa : wellFormed a = true)
    (hwb : wellFormed b = true)
    (hma : CoalesceMonotoneAt pol a (merge pol a b) = true)
    (hmb : CoalesceMonotoneAt pol b (merge pol a b) = true) :
    MergeIsBoundAt pol a b = true := by
  rw [MergeIsBoundAt]
  rcases ha : coalesce pol a with ea | oa
  · rfl
  rcases oa with _ | ta
  · rfl
  rcases hb : coalesce pol b with eb | ob
  · rfl
  rcases ob with _ | tb
  · rfl
  rcases hm : coalesce pol (merge pol a b) with em | om
  · rfl
  rcases om with _ | tm
  · rfl
  -- Both operands are below the merge, so both `CoalesceMonotoneAt` guards discharge.
  have hla : equiv (merge pol a (merge pol a b)) (merge pol a b) = true :=
    absorbedBy_merge_left pol a b hwa
  have hlb : equiv (merge pol b (merge pol a b)) (merge pol a b) = true :=
    absorbedBy_merge_right pol a b hwb
  rw [CoalesceMonotoneAt, if_pos hla, ha, hm] at hma
  rw [CoalesceMonotoneAt, if_pos hlb, hb, hm] at hmb
  cases pol
  · simp only [Bool.false_eq_true, if_false] at hma hmb ⊢
    simp [hma, hmb]
  · simp only [if_true] at hma hmb ⊢
    simp [hma, hmb]

/-- `CoalesceMonotoneAt`, discharged by `coalesce_monotone`. -/
theorem coalesce_monotone_at_of_monotone (pol : Bool) (a b : CompactTy) (hga : concrete a = true)
    (hgb : concrete b = true) (hda : DataAgree pol a b = true) : CoalesceMonotoneAt pol a b = true
      := by
  rw [CoalesceMonotoneAt]
  split
  · rename_i hle
    split
    · rename_i ta tb hca hcb
      exact coalesce_monotone (sizeOf a + sizeOf b + 1) pol a b (by omega) hga hgb hda hle ta tb hca
        hcb
    · rfl
  · rfl

/-- **Soundness: the merge is a bound.** Where all three positions materialize, a
positive merge lands above both operands under `Subtyping` and a negative one below
both, on concrete positions whose merge did not have to move a data domain.

The statement is the same with tuple widths in the model. A tuple join exists only where the widths
have one: two closed tuples of different widths conflict at either polarity and the merge does not
materialize, so the statement says nothing of them. Where it materializes, absorption fixes how the
widths relate (`widthBelow_of_absorbed`): equal when both are closed, and never an open tuple below a
closed one. -/
theorem merge_is_a_bound (pol : Bool) (a b : CompactTy) (hga : concrete a = true)
    (hgb : concrete b = true)
    (hgm : concrete (merge pol a b) = true)
    (hda : DataAgree pol a (merge pol a b) = true)
    (hdb : DataAgree pol b (merge pol a b) = true) :
    MergeIsBoundAt pol a b = true := by
  have hwa : wellFormed a = true := by
    simp only [concrete, Bool.and_eq_true] at hga
    exact hga.1
  have hwb : wellFormed b = true := by
    simp only [concrete, Bool.and_eq_true] at hgb
    exact hgb.1
  exact merge_is_a_bound_of_monotone pol a b hwa hwb
    (coalesce_monotone_at_of_monotone pol a (merge pol a b) hga hgm hda)
    (coalesce_monotone_at_of_monotone pol b (merge pol a b) hgb hgm hdb)

/-- **The merge is a bound in every theory.** `merge_is_a_bound` decides each edge with the free
theory's answers (`freeAsk_decides`), and a derivation in the free theory is one in every theory
(`Subtyping.of_free`). -/
theorem merge_is_a_bound_in (T : Theory) (pol : Bool) (a b : CompactTy)
    (hga : concrete a = true) (hgb : concrete b = true) (hgm : concrete (merge pol a b) = true)
    (hda : DataAgree pol a (merge pol a b) = true) (hdb : DataAgree pol b (merge pol a b) = true)
    {ta tb tm : Ty} (ha : coalesce pol a = .ok (some ta)) (hb : coalesce pol b = .ok (some tb))
    (hm : coalesce pol (merge pol a b) = .ok (some tm)) :
    if pol then Subtyping T ta tm ∧ Subtyping T tb tm
    else Subtyping T tm ta ∧ Subtyping T tm tb := by
  have h := merge_is_a_bound pol a b hga hgb hgm hda hdb
  simp only [MergeIsBoundAt, ha, hb, hm] at h
  have lift : ∀ x y, subtypeCheck freeAsk x y = true → Subtyping T x y := fun x y hxy =>
    Subtyping.of_free ((subtypeCheck_iff_subtyping freeAsk_decides x y).mp hxy)
  cases pol <;> simp only [Bool.and_eq_true, if_true, Bool.false_eq_true, if_false] at h ⊢ <;>
    exact ⟨lift _ _ h.1, lift _ _ h.2⟩

/-- **Leastness, among positions.** A position above both operands materializes to
a type above the merge's materialization, so the merge is the least of the bounds the representation
can express.

Stated over positions, and proved by transporting the merge's own order. The statement over every
well-formed `Ty` is `merge_is_least_type` (`MaterializedMergeIsTheLeastBound.lean`), which reaches it by a different route:
reflecting `Subtyping` into `absorbedBy` is false, so that proof never mentions the order and
inducts on the materializations
directly. -/
theorem merge_is_least_position (pol : Bool) (a b u : CompactTy) (hgu : concrete u = true)
    (hgm : concrete (merge pol a b) = true)
    (hdm : DataAgree pol (merge pol a b) u = true)
    (hau : absorbedBy pol a u) (hbu : absorbedBy pol b u)
    {tm tu : Ty} (hm : coalesce pol (merge pol a b) = .ok (some tm))
    (hu : coalesce pol u = .ok (some tu)) :
    (if pol then subtypeCheck freeAsk tm tu else subtypeCheck freeAsk tu tm) = true :=
  coalesce_monotone (sizeOf (merge pol a b) + sizeOf u + 1) pol (merge pol a b) u (by omega) hgm hgu
    hdm
    (merge_absorbedBy pol hau hbu) tm tu hm hu

/-! ## A bounded sample

Small enough to evaluate and wide enough to reach every arm of `merge`: each slot at its identity
(`none`), at its absorbing empty shape (`some []`), and populated; the refinement slot at both of
its `none` readings; a tuple at each width, closed and open; and a function slot at
each kind over domains that agree and domains that do not. -/

private def intPosition : CompactTy := .mk [.prim .int] none none none (some []) none
private def boolPosition : CompactTy := .mk [.prim .bool] none none none (some []) none

private def leaves : List CompactTy :=
  [ emptyPosition
  , .mk [] none none none (some []) none
  , intPosition
  , boolPosition
  , .mk [.uintRange 3] none none none (some []) none
  , .mk [.uintRange 4] none none none (some []) none
  , .mk [.source "s"] none none none (some []) none
  , .mk [.txn] none none none (some []) none
  , .mk [.prim .int] none none none (some [.elem]) none
  , .mk [] (some []) none none (some []) none
  , .mk [] (some [(.name "a", intPosition)]) none none (some []) none
  , .mk [] (some [(.name "a", intPosition), (.name "b", boolPosition)]) none none (some []) none
  , .mk [] (some [(.idx 0, intPosition)]) none none (some []) (some (.exactly 1))
  , .mk [] (some [(.idx 0, intPosition)]) none none (some []) (some (.atLeast 1 none))
  , .mk [] (some [(.idx 0, intPosition), (.idx 1, boolPosition)]) none none (some [])
      (some (.exactly 2))
  , .mk [] (some [(.idx 0, intPosition), (.idx 1, boolPosition)]) none none (some [])
      (some (.atLeast 2 none))
  , .mk [] (some [(.idx 1, boolPosition), (.idx 0, intPosition)]) none none (some [])
      (some (.exactly 2))
  , .mk [] (some [(.name "b", boolPosition), (.name "a", intPosition)]) none none (some []) none
  , .mk [] none (some [(.name "t1", boolPosition), (.name "t0", intPosition)]) none (some []) none
  , .mk [] none (some [(.name "t0", intPosition), (.name "t0", boolPosition)]) none (some []) none
  , .mk [] (some [(.name "a", intPosition), (.name "a", boolPosition)]) none none (some []) none
  , .mk [] (some [(.idx 0, intPosition), (.idx 0, boolPosition)]) none none (some [])
      (some (.exactly 1))
  , .mk [] none (some []) none (some []) none
  , .mk [] none (some [(.name "t0", intPosition)]) none (some []) none
  , .mk [] none (some [(.name "t0", intPosition), (.name "t1", boolPosition)]) none (some []) none
  ]

private def funs : List CompactTy :=
  let kinds : List KindMerge := [.data, .compute, .unknown]
  let doms : List CompactTy :=
    [ intPosition
    , .mk [.prim .int] none none none (some [.elem]) none
    , .mk [.uintRange 3] none none none (some []) none
    , .mk [.uintRange 4] none none none (some []) none
    , .mk [] (some [(.name "a", intPosition)]) none none (some []) none
    , .mk [] (some [(.name "a", intPosition), (.name "b", boolPosition)]) none none (some []) none
    ]
  kinds.flatMap fun k => doms.map fun d => .mk [] none none (some (k, d, intPosition)) (some []) none

private def sample : List CompactTy := leaves ++ funs

/-- Every gated pair of the sample, at both polarities. -/
def cases (gate : CompactTy → Bool) : List (Bool × CompactTy × CompactTy) :=
  [true, false].flatMap fun pol =>
    sample.flatMap fun a =>
      sample.filterMap fun b =>
        if gate a && gate b then some (pol, a, b) else none

/-- A pair the walk produces passes the gate, by construction. -/
theorem mem_cases {gate : CompactTy → Bool} {pol : Bool} {a b : CompactTy}
    (h : (pol, a, b) ∈ cases gate) : gate a = true ∧ gate b = true := by
  simp only [cases, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨p, hp, x, hx, y, hy, hxy⟩ := h
  by_cases hg : (gate x && gate y) = true
  · rw [if_pos hg] at hxy
    cases hxy
    exact ⟨(Bool.and_eq_true _ _).mp hg |>.1, (Bool.and_eq_true _ _).mp hg |>.2⟩
  · rw [if_neg hg] at hxy
    cases hxy

private def failures (gate : CompactTy → Bool) : List (Bool × CompactTy × CompactTy) :=
  (cases gate).filter fun (pol, a, b) => !MergeIsBoundAt pol a b

/-! ## The pool of candidate bounds

`Ty` is a partial order, not a lattice: a negative merge of two data functions over distinct domains
has *no* lower bound, because a data function's domain is invariant, so a type below both would need
one domain equal to two. Demanding soundness there demands the impossible, and the lossless answer
is the Σ over both domains that the Σ work adds. So the soundness half is guarded by the existence
of a bound, and leastness is stated against every candidate.

The pool is what the sample materializes to, which is finite and so decides the
guard only for the shapes it contains — enough to measure, not to prove. -/

def pool : List Ty :=
  ([true, false].flatMap fun pol =>
    sample.filterMap fun t =>
      if wellFormed t = true then
        match coalesce pol t with
        | .ok (some ty) => some ty
        | _ => none
      else none).eraseDups

/-- A candidate is some `wellFormed` position's materialization, which is what makes it a
well-formed type (`coalesce_wellFormed`, proved in `MaterializedMergeIsTheLeastBound.lean` over the same fact). -/
theorem mem_pool {u : Ty} (h : u ∈ pool) :
    ∃ pol t, wellFormed t = true ∧ coalesce pol t = .ok (some u) := by
  rw [pool, List.mem_eraseDups] at h
  obtain ⟨pol, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨t, -, h⟩ := List.mem_filterMap.mp h
  by_cases hwt : wellFormed t = true
  · rw [if_pos hwt] at h
    rcases hct : coalesce pol t with e | o <;> rw [hct] at h
    · cases h
    rcases o with _ | ty
    · cases h
    · cases h
      exact ⟨pol, t, hwt, hct⟩
  · rw [if_neg hwt] at h
    cases h

/-- Some candidate bounds both operands: above both at a positive position,
below both at a negative one. -/
private def hasBound (pol : Bool) (ta tb : Ty) : Bool :=
  pool.any fun t => if pol then subtypeCheck freeAsk ta t && subtypeCheck freeAsk tb t
                    else subtypeCheck freeAsk t ta && subtypeCheck freeAsk t tb

/-- The guarded soundness half: where a bound exists, the merge is one. -/
def MergeIsBoundGuarded (pol : Bool) (a b : CompactTy) : Bool :=
  match coalesce pol a, coalesce pol b, coalesce pol (merge pol a b) with
  | .ok (some ta), .ok (some tb), .ok (some tm) =>
      !hasBound pol ta tb ||
        (if pol then subtypeCheck freeAsk ta tm && subtypeCheck freeAsk tb tm
         else subtypeCheck freeAsk tm ta && subtypeCheck freeAsk tm tb)
  | _, _, _ => true

/-- Leastness against every candidate: a bound of both operands bounds the
merge. Unconditional — no existence guard, since the quantifier is over candidates that already
bound both. Proved for every concrete pair by `merge_is_least_at_of_concrete` (`MaterializedMergeIsTheLeastBound.lean`),
which is what `leastness_failures_eq_nil`
discharges over this sample. -/
def MergeIsLeastAt (pol : Bool) (a b : CompactTy) : Bool :=
  match coalesce pol a, coalesce pol b, coalesce pol (merge pol a b) with
  | .ok (some ta), .ok (some tb), .ok (some tm) =>
      pool.all fun t =>
        if pol then !(subtypeCheck freeAsk ta t && subtypeCheck freeAsk tb t) || subtypeCheck freeAsk tm t
        else !(subtypeCheck freeAsk t ta && subtypeCheck freeAsk t tb) || subtypeCheck freeAsk t tm
  | _, _, _ => true

private def guardedFailures : List (Bool × CompactTy × CompactTy) :=
  (cases concrete).filter fun (pol, a, b) => !MergeIsBoundGuarded pol a b

private def monotoneFailures (gate : CompactTy → Bool) : List (Bool × CompactTy × CompactTy) :=
  (cases gate).filter fun (pol, a, b) => !CoalesceMonotoneAt pol a b

/-! ## What the sample measures

Three statements, each `#guard`ed over the sample, and the two hypotheses each
pinned by the counterexample that forces it. -/

-- Coverage: a change that shrinks the sample shows up here rather than as a
-- silently easier check.
private def provedCovered : List (Bool × CompactTy × CompactTy) :=
  (cases concrete).filter fun (pol, a, b) =>
    concrete (merge pol a b) && DataAgree pol a (merge pol a b)
      && DataAgree pol b (merge pol a b)

-- These cases satisfy the theorem's concrete-merge and operand-to-merge
-- domain-agreement hypotheses. The remaining cases are outside that theorem.
#guard (provedCovered).length == 2108
#guard (provedCovered.filter fun (pol, a, b) => !MergeIsBoundAt pol a b).isEmpty

#guard (cases wellFormed).length == 3200
#guard (cases concrete).length == 2312

-- Finite-pool guarded soundness, not an unrestricted existence theorem.
-- The sample's leastness assertion is proved separately by `leastness_failures_eq_nil`.
#guard guardedFailures.isEmpty

-- Unguarded data-domain disagreement fails at both polarities.
-- The guards below pin the sample's counts; they do not measure Rust reachability.
#guard (failures concrete).length == 8
#guard (monotoneFailures concrete).length == 4
#guard !MergeIsBoundAt false
  (.mk [] none none (some (.data, .mk [.prim .int] none none none (some []) none, intPosition))
    (some []) none)
  (.mk [] none none
    (some (.data, .mk [.prim .int] none none none (some [.elem]) none, intPosition)) (some []) none)
#guard MergeIsBoundGuarded false
  (.mk [] none none (some (.data, .mk [.prim .int] none none none (some []) none, intPosition))
    (some []) none)
  (.mk [] none none
    (some (.data, .mk [.prim .int] none none none (some [.elem]) none, intPosition)) (some []) none)

-- `Int` and ranges settle by `0..𝑚 <: 0..𝑛 <: Int`: a join keeps the greatest, a meet the
-- least, and the merge bounds both operands at either polarity.
private def rangePosition : CompactTy := .mk [.uintRange 3] none none none (some []) none
#guard match coalesce true (merge true intPosition rangePosition) with
  | .ok (some (.base .int)) => true
  | _ => false
#guard match coalesce false (merge false intPosition rangePosition) with
  | .ok (some (.uintRange 3)) => true
  | _ => false
private def widePosition : CompactTy := .mk [.uintRange 4] none none none (some []) none
#guard match coalesce true (merge true widePosition rangePosition) with
  | .ok (some (.uintRange 4)) => true
  | _ => false
#guard match coalesce false (merge false widePosition rangePosition) with
  | .ok (some (.uintRange 3)) => true
  | _ => false
#guard match coalesce false (.mk [.uintRange 4, .prim .int, .uintRange 3] none none none (some [])
    none) with
  | .ok (some (.uintRange 3)) => true
  | _ => false
#guard MergeIsBoundAt true intPosition rangePosition
#guard MergeIsBoundAt false intPosition rangePosition
#guard MergeIsBoundAt true widePosition rangePosition
#guard MergeIsBoundAt false widePosition rangePosition

-- Neither a duplicate key nor a content-bearing position without a refinement slot is
-- `wellFormed`, and each breaks soundness. A duplicate is invisible to `equiv`, which
-- compares by `lookup`, and visible in the type, which carries every entry.
#guard !wellFormed
  (.mk [] none (some [(.name "t0", intPosition), (.name "t0", boolPosition)]) none (some []) none)

-- A position with content and no refinement slot is not `wellFormed`, and this is the pair
-- that forces the invariant: at a positive position the merge keeps `__elem`,
-- because the `none` slot is the merge identity rather than a value that
-- guarantees nothing, so the join of `{Int | __elem}` and `Int` is not `Int`.
#guard !wellFormed (.mk [.prim .int] none none none none none)
#guard !MergeIsBoundAt true (.mk [.prim .int] none none none (some [.elem]) none)
  (.mk [.prim .int] none none none none none)

-- `kindResolved` is what excludes the artifact: an `unknown` slot materializes by
-- the compute-function default, and the merge that pins it to `data` contradicts that
-- default, so the operand's own type is not what the merge combined.
#guard !MergeIsBoundAt true
  (.mk [] none none (some (.data, intPosition, intPosition)) (some []) none)
  (.mk [] none none (some (.unknown, intPosition, intPosition)) (some []) none)

-- These invariant data domains have no shared lower bound in the candidate pool.
-- The model does not introduce a dependent sum to reconcile them.
#guard !MergeIsBoundAt false
  (.mk [] none none
    (some (.data, .mk [] (some [(.name "a", intPosition)]) none none (some []) none, intPosition))
    (some []) none)
  (.mk [] none none
    (some (.data,
      .mk [] (some [(.name "a", intPosition), (.name "b", boolPosition)]) none none (some []) none,
        intPosition))
    (some []) none)
#guard MergeIsBoundGuarded false
  (.mk [] none none
    (some (.data, .mk [] (some [(.name "a", intPosition)]) none none (some []) none, intPosition))
    (some []) none)
  (.mk [] none none
    (some (.data,
      .mk [] (some [(.name "a", intPosition), (.name "b", boolPosition)]) none none (some []) none,
        intPosition))
    (some []) none)

end CompactTy
end CclFormal
