import CclFormal.Theory

/-!
# The declarative concrete subtype relation

`Subtyping lhs rhs` is the Lean statement of the relation `src/ccl/infer/solver/constrain.rs ::
constrain_go` *implements* on concrete types (no `Infer` on either side) — stated declaratively; the
Rust operationalizes subsumption inside `constrain` and never writes the relation down.

Concrete types are **closed** (`src/ccl/design/type-inference.md`, "A binder reference is stored in
one of two forms"): a constructed function never carries a free name for its own binder —
construction converts the reference to a de Bruijn index (`Predicate.piBound`, mirroring
`Name::PiBound`), so two α-variant function types are structurally identical and refinements compare
structurally with no transport. The relation therefore carries **no rename environments**: the `Ren`
machinery that mirrored `Subst::extended_rename` modeled the solver's name-spelled mid-solve form,
which closure keeps out of concrete types. The `fn` binder slot survives in the grammar as the
opening address (the solver's descent and application open at it), but the relation never reads it.

The relation is read in a theory `T` (`Theory.lean`): a refinement demand holds where `T` entails
it at the lhs base, the question `constrain_refined` puts to the solver. Every theory entails what
holds propositionally, so the free theory's relation is contained in every theory's
(`Subtyping.of_free`).

## Deliberate departures from `constrain_go` (each is a tracked decision)

- **No trivial-equality short-circuit.** `constrain_go` starts with
  `lhs == rhs → Ok` (under identity morphisms). Here reflexivity is a *theorem* (`Subtyping.refl`),
  not a rule — provable only for well-formed (uniquely-keyed) types, which surfaces that the
  short-circuit and the find-first record/variant arms disagree on duplicate-keyed products. See
  `Ty.WellFormed`.

- **No binder-correspondence edge.** `constrain_go`'s Fun/Fun codomain edge
  opens each closed codomain at its own binder and carries the correspondence onward for the
  solver's name-spelled fragments; on closed concrete inputs the open-then-rename round trip is the
  identity on the indices, so the model compares codomains directly. A verdict divergence here is a
  finding about the opening sites, which is what the differential oracle is pointed at.

- **No partition-collapse arm.** A value-`Case` fan-out is a
  `DisjointJoin` over the arms' one shared domain, so no comparison ever meets a `Variant` of
  refined legs in domain position against a plain-domain demand (`src/ccl/design/ir.md`, "`Copair`
  and `DisjointJoin` — two collection-combining operations, not one"). The relation therefore
  relates a `Variant` domain only to a `Variant` domain.
-/

namespace CclFormal

/-- Peel all outer refinement layers: mirror of
`constrain.rs :: peel_refinements` (outermost predicate first). -/
def Ty.peel : Ty → Ty × List Predicate
  | .refined b ps => (b.peel.1, ps ++ b.peel.2)
  | t => (t, [])

/-- Peeling an unrefined type is the identity. -/
theorem Ty.peel_of_not_refined {t : Ty} (h : t.isRefined = false) :
    t.peel = (t, []) := by
  cases t <;> simp_all [Ty.peel, Ty.isRefined]

/-- Peeling never grows a type. -/
theorem Ty.peel_fst_sizeOf_le : (t : Ty) → sizeOf t.peel.1 ≤ sizeOf t
  | .base _ | .uintRange _ | .dataSource _ | .txn
  | .fn .. | .tuple _ | .openTuple _ | .record _ | .variant _ => by simp [Ty.peel]
  | .refined b p => by
      have ih := peel_fst_sizeOf_le b
      simp [Ty.peel]
      omega

/-- Peeling a genuinely refined type strictly shrinks it. -/
theorem Ty.peel_fst_sizeOf_lt : (t : Ty) → t.peel.2 ≠ [] → sizeOf t.peel.1 < sizeOf t
  | .base _, h | .uintRange _, h | .dataSource _, h | .txn, h
  | .fn .., h | .tuple _, h | .openTuple _, h | .record _, h | .variant _, h => by
      simp [Ty.peel] at h
  | .refined b p, _ => by
      have ih := Ty.peel_fst_sizeOf_le b
      simp [Ty.peel]
      omega

/-- Combined form of the two peel lemmas: if either side is genuinely
refined, peeling both shrinks the pair — the decrease of the checker's
refinement arm. -/
theorem Ty.peel_sum_lt (lhs rhs : Ty)
    (h : ¬(lhs.peel.2 = [] ∧ rhs.peel.2 = [])) :
    sizeOf lhs.peel.1 + sizeOf rhs.peel.1 < sizeOf lhs + sizeOf rhs := by
  cases hl : lhs.peel.2 with
  | nil =>
      cases hr : rhs.peel.2 with
      | nil => exact absurd ⟨hl, hr⟩ h
      | cons _ _ =>
          have h1 := Ty.peel_fst_sizeOf_le lhs
          have h2 := Ty.peel_fst_sizeOf_lt rhs (by simp [hr])
          omega
  | cons _ _ =>
      have h1 := Ty.peel_fst_sizeOf_lt lhs (by simp [hl])
      have h2 := Ty.peel_fst_sizeOf_le rhs
      omega

/-- Peeling preserves well-formedness. -/
theorem Ty.WellFormed.peel_fst : {t : Ty} → t.WellFormed → t.peel.1.WellFormed
  | .base _, h | .uintRange _, h | .dataSource _, h | .txn, h
  | .fn .., h | .tuple _, h | .openTuple _, h | .record _, h | .variant _, h => by
      simpa [Ty.peel] using h
  | .refined _ _, .refined _ _ hb => by
      simpa [Ty.peel] using hb.peel_fst

/-- A type with no top-level refinement layer is its own peel — for
well-formed types, whose refinement sets are non-empty (`Type::refined` never builds a `refined b
[]`, which would peel to its base while remaining a
distinct term). -/
theorem Ty.peel_nil_self : {t : Ty} → t.WellFormed → t.peel.2 = [] → t.peel.1 = t
  | .base _, _, _ | .uintRange _, _, _ | .dataSource _, _, _ | .txn, _, _
  | .fn .., _, _ | .tuple _, _, _ | .openTuple _, _, _ | .record _, _, _ | .variant _, _, _ => rfl
  | .refined _ _, .refined hne _ _, h => by
      simp [Ty.peel] at h
      exact absurd h.1 hne

/-- A peel is complete: the base it returns carries no refinement layer, so
peeling is idempotent. -/
theorem Ty.peel_fst_not_refined : (t : Ty) → t.peel.1.isRefined = false
  | .base _ | .uintRange _ | .dataSource _ | .txn
  | .fn .. | .tuple _ | .openTuple _ | .record _ | .variant _ => by simp [Ty.peel, Ty.isRefined]
  | .refined b _ => by simpa [Ty.peel] using Ty.peel_fst_not_refined b

theorem Ty.peel_fst_peel (t : Ty) : t.peel.1.peel = (t.peel.1, []) :=
  Ty.peel_of_not_refined (Ty.peel_fst_not_refined t)

/-- The refined case's termination shape: peeling the base stays under the
refined node's size, whatever the predicate contributes. -/
theorem Ty.peel_fst_lt_one_add (b : Ty) (n : Nat) :
    sizeOf b.peel.1 < 1 + sizeOf b + n := by
  have := Ty.peel_fst_sizeOf_le b
  omega

/-- Find-first keyed lookup, shared by the record and variant arms (the
Rust arms use `iter().find(..)`). -/
def lookupBy [BEq α] (l : List (α × Ty)) (k : α) : Option Ty :=
  (l.find? (fun e => e.1 == k)).map (·.2)

/-- A found value is smaller than the list it was found in. (The `SizeOf α`
binder matters: without it the statement elaborates with the default
trivial instance and stops matching use sites' real one.) -/
theorem lookupBy_sizeOf [BEq α] [SizeOf α] {l : List (α × Ty)} {k : α} {t : Ty}
    (h : lookupBy l k = some t) : sizeOf t < sizeOf l := by
  unfold lookupBy at h
  cases hf : l.find? (fun e => e.1 == k) with
  | none => simp [hf] at h
  | some e =>
      have hm := List.sizeOf_lt_of_mem (List.mem_of_find?_eq_some hf)
      obtain ⟨a, u⟩ := e
      simp [hf] at h
      subst h
      simp at hm
      omega

/-- A successful lookup found a real binding. -/
theorem lookupBy_mem [BEq α] [LawfulBEq α] {l : List (α × Ty)} {k : α} {t : Ty}
    (h : lookupBy l k = some t) : (k, t) ∈ l := by
  unfold lookupBy at h
  cases hf : l.find? (fun e => e.1 == k) with
  | none => simp [hf] at h
  | some e =>
      have hm := List.mem_of_find?_eq_some hf
      have hk := List.find?_some hf
      obtain ⟨a, b⟩ := e
      simp [hf] at h
      simp at hk
      subst hk h
      exact hm

/-- The converse under unique keys: lookup returns the member itself. -/
theorem lookupBy_of_mem_nodup [BEq α] [LawfulBEq α] {l : List (α × Ty)}
    {k : α} {t : Ty} (hnd : (l.map (·.1)).Nodup) (hm : (k, t) ∈ l) :
    lookupBy l k = some t := by
  induction l with
  | nil => cases hm
  | cons e rest ih =>
      obtain ⟨a, u⟩ := e
      have hnd' : (∀ (x : Ty), (a, x) ∉ rest) ∧
          (List.map (fun x => x.fst) rest).Nodup := by simpa using hnd
      rcases List.mem_cons.mp hm with heq | hmem
      · injection heq with h1 h2
        subst h1; subst h2
        simp [lookupBy]
      · have hak : (a == k) = false := by
          cases hab : a == k with
          | false => rfl
          | true =>
              have ha : a = k := eq_of_beq hab
              subst ha
              exact absurd hmem (hnd'.1 t)
        have hfind : ((a, u) :: rest).find? (fun e => e.1 == k) =
            rest.find? (fun e => e.1 == k) := by
          rw [List.find?_cons_of_neg]
          simpa using hak
        have := ih hnd'.2 hmem
        unfold lookupBy at this ⊢
        rw [hfind]
        exact this

/-- `lookupBy` is `List.lookup`. The typing rules use one and the relation's
arms use the other, both find-first by key, and the proofs cross between them. -/
theorem lookupBy_eq_lookup {α} [BEq α] [LawfulBEq α]
    (l : List (α × Ty)) (k : α) : lookupBy l k = l.lookup k := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      obtain ⟨x, y⟩ := a
      by_cases hx : x = k
      · subst hx; simp [lookupBy, List.lookup, List.find?]
      · have h1 : (x == k) = false := by simpa using hx
        have h2 : (k == x) = false := by simpa using (Ne.symm hx)
        simp [lookupBy, List.lookup, List.find?, h1, h2] at ih ⊢
        exact ih

/-- The kind edge (`constrain.rs :: constrain_kind`): the two kinds relate by
**equality**, so either mismatch is a rejection — a compute function supplied where a collection
is demanded, and a collection supplied where a compute function is. The kinds denote different
things (a collection carries data, a compute function carries
none), so neither direction is a safe weakening. -/
def kindOk : FunKind → FunKind → Prop
  | .compute, .compute => True
  | .data, .data => True
  | _, _ => False

/-- Equality of kinds is transitive, so a chain fixes one kind throughout. -/
theorem kindOk_trans {k0 km k1 : FunKind}
    (h1 : kindOk k0 km) (h2 : kindOk km k1) : kindOk k0 k1 := by
  cases k0 <;> cases km <;> cases k1 <;> simp_all [kindOk]

/-- The declarative concrete subtype relation, in the theory `T` of the refinement predicates. One
constructor per `constrain_go` arm (concrete fragment); rule order in the Rust `match` is irrelevant
here because the conclusions are syntactically disjoint — every constructor pins both sides' head
constructors, `refined` and `refinedRange` require a refinement layer on at least one side, and
`refinedRange` requires a range demand, which no base edge `refined` needs has. -/
inductive Subtyping (T : Theory) : Ty → Ty → Prop where
  /-- Leaves match by equality — `(Base(a), Base(b)) if a == b`. -/
  | base (b : BaseTy) : Subtyping T (.base b) (.base b)
  /-- A range is below every range that includes it: `0..𝑚` is the `Int`s from 0 below `𝑚` —
  `(Type::UIntRange(a), Type::UIntRange(b)) if a <= b`. -/
  | uintRange {m n : Nat} (h : m ≤ n) : Subtyping T (.uintRange m) (.uintRange n)
  /-- Every range is below `Int`: `0..𝑛` is the `Int`s from 0 below `𝑛` —
  `(Type::UIntRange(_), Type::Base(BaseType::Int))`. -/
  | uintRangeInt (n : Nat) : Subtyping T (.uintRange n) (.base .int)
  | dataSource (s : String) : Subtyping T (.dataSource s) (.dataSource s)
  | txn : Subtyping T .txn .txn
  /-- Function edge, non-`data`-`data` kinds: the two kinds are equal (so both
  are `compute`), the domain is contravariant, and the codomains compare directly — a refinement's
  binding is its index, so the edge needs no binder
  correspondence. -/
  | fnCompute {n0 n1 k0 k1 d0 c0 d1 c1} :
      kindOk k0 k1 →
      ¬(k0 = .data ∧ k1 = .data) →
      Subtyping T d1 d0 →
      Subtyping T c0 c1 →
      Subtyping T (.fn n0 k0 d0 c0) (.fn n1 k1 d1 c1)
  /-- Function edge, `data`-`data`: the domain *is* the data, so it is
  **invariant** — both directions, spelled the only order-independent way
  (`constrain_go`: "Data domains are invariant"). -/
  | fnData {n0 n1 d0 c0 d1 c1} :
      Subtyping T d1 d0 →
      Subtyping T d0 d1 →
      Subtyping T c0 c1 →
      Subtyping T (.fn n0 .data d0 c0) (.fn n1 .data d1 c1)
  /-- Closed tuples: the width is part of the type, so the two widths are equal and each lhs
  position is covariantly below the rhs one. -/
  | tuple {a b} :
      a.length = b.length →
      (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 → Subtyping T t0 t1) →
      Subtyping T (.tuple a) (.tuple b)
  /-- A closed tuple below an open one: every position the open tuple lists exists in the closed
  one and is covariantly below it. -/
  | tupleOpen {a b} :
      b.length ≤ a.length →
      (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 → Subtyping T t0 t1) →
      Subtyping T (.tuple a) (.openTuple b)
  /-- Two open tuples: the lower lists at least the upper's positions, each covariantly below.
  No rule puts an open tuple below a closed one, since an open tuple fixes no width. -/
  | openTuple {a b} :
      b.length ≤ a.length →
      (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 → Subtyping T t0 t1) →
      Subtyping T (.openTuple a) (.openTuple b)
  /-- Named width: every field the rhs demands is present (find-first) in
  the lhs and covariantly below it. -/
  | record {a b} :
      (∀ n t1, (n, t1) ∈ b → (lookupBy a n).isSome) →
      (∀ n t0 t1, (n, t1) ∈ b → lookupBy a n = some t0 → Subtyping T t0 t1) →
      Subtyping T (.record a) (.record b)
  /-- Variant width is the dual: every tag the lhs may produce is accepted
  (find-first) by the rhs, payloads covariant. -/
  | variant {a b} :
      (∀ k t0, (k, t0) ∈ a → (lookupBy b k).isSome) →
      (∀ k t0 t1, (k, t0) ∈ a → lookupBy b k = some t1 → Subtyping T t0 t1) →
      Subtyping T (.variant a) (.variant b)
  /-- Refinement arm: peel both sides fully; the lhs refinements entail the rhs refinements at the
  lhs base, and the bases compare directly. `constrain_refined` decides the entailment by the
  deficit first (`deficit`), and asks the solver (`smt_sub_guarded`) where that leaves a demand
  unsupplied. Covers refinement dropping (`{T | p} <: T`), and makes the base **covariant**
  (`{T | p} <: {U | p}` iff `T <: U`). A refinement is conjured (`T <: {T | p}`) only where the
  theory proves `p` of every value of `T`.

  The guard (a refinement layer on at least one side) keeps the rule disjoint from the
  head-constructor rules, exactly as the Rust arm's position after them does. The concrete fragment
  has no variable-base
  deficit-flow sub-case (that is an `Infer` arm). -/
  | refined {lhs rhs lb lrefs rb rrefs} :
      lhs.peel = (lb, lrefs) →
      rhs.peel = (rb, rrefs) →
      (lrefs ≠ [] ∨ rrefs ≠ []) →
      T.Entails lb lrefs rrefs →
      Subtyping T lb rb →
      Subtyping T lhs rhs
  /-- Refinement arm over a range demand: a refined `Int` or wider range is below a range exactly
  when its refinements put every value in the range and entail the range's own refinements. The
  bases are leaves, so the entailment is the whole edge (`smt_sub_at`). -/
  | refinedRange {lhs rhs lb lrefs rb rrefs} :
      lhs.peel = (lb, lrefs) →
      rhs.peel = (rb, rrefs) →
      (lrefs ≠ [] ∨ rrefs ≠ []) →
      rangeDemand lb rb = true →
      T.EntailsAt lb rb lrefs rrefs →
      Subtyping T lhs rhs

/-! ## Peeling both sides of an edge -/

variable {T : Theory}

/-- Universal peel inversion: **every** rule relates the peeled sides by one of the two refinement
arms' premises. For the head-constructor rules both peels are `(t, [])`, so this is the derivation
itself beside an entailment of nothing; for the refinement rules it is exactly their premises. -/
theorem subtyping_peel_inv {x y : Ty} (h : Subtyping T x y) :
    (T.Entails x.peel.1 x.peel.2 y.peel.2 ∧ Subtyping T x.peel.1 y.peel.1) ∨
      (rangeDemand x.peel.1 y.peel.1 = true ∧
        T.EntailsAt x.peel.1 y.peel.1 x.peel.2 y.peel.2) := by
  cases h with
  | base b => exact .inl ⟨Theory.Entails.nil _ _, .base b⟩
  | uintRange h => exact .inl ⟨Theory.Entails.nil _ _, .uintRange h⟩
  | uintRangeInt n => exact .inl ⟨Theory.Entails.nil _ _, .uintRangeInt n⟩
  | dataSource s => exact .inl ⟨Theory.Entails.nil _ _, .dataSource s⟩
  | txn => exact .inl ⟨Theory.Entails.nil _ _, .txn⟩
  | fnCompute h1 h2 h3 h4 => exact .inl ⟨Theory.Entails.nil _ _, .fnCompute h1 h2 h3 h4⟩
  | fnData h1 h2 h3 => exact .inl ⟨Theory.Entails.nil _ _, .fnData h1 h2 h3⟩
  | tuple h1 h2 => exact .inl ⟨Theory.Entails.nil _ _, .tuple h1 h2⟩
  | tupleOpen h1 h2 => exact .inl ⟨Theory.Entails.nil _ _, .tupleOpen h1 h2⟩
  | openTuple h1 h2 => exact .inl ⟨Theory.Entails.nil _ _, .openTuple h1 h2⟩
  | record h1 h2 => exact .inl ⟨Theory.Entails.nil _ _, .record h1 h2⟩
  | variant h1 h2 => exact .inl ⟨Theory.Entails.nil _ _, .variant h1 h2⟩
  | refined hpl hpr _ hent hbase =>
      rw [hpl, hpr]
      exact .inl ⟨hent, hbase⟩
  | refinedRange hpl hpr _ hrd hent =>
      rw [hpl, hpr]
      exact .inr ⟨hrd, hent⟩

/-- An edge into a type whose base is not a range relates the two peeled bases. -/
theorem subtyping_peel_base {x y : Ty} (h : Subtyping T x y) (hy : ∀ n, y.peel.1 ≠ .uintRange n) :
    Subtyping T x.peel.1 y.peel.1 := by
  rcases subtyping_peel_inv h with ⟨_, hb⟩ | ⟨hrd, _⟩
  · exact hb
  · rw [rangeDemand_of_not_range hy] at hrd
    cases hrd

/-- No range demand relates two bases one is below the other. -/
theorem Subtyping.rangeDemand_eq_false {a b : Ty} (h : Subtyping T a b)
    (ha : a.isRefined = false) (hb : b.isRefined = false) : rangeDemand a b = false := by
  cases h with
  | base b => cases b <;> rfl
  | uintRange hmn => simp [rangeDemand, Nat.not_lt.mpr hmn]
  | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
      rw [Ty.peel_of_not_refined ha] at hpl
      rw [Ty.peel_of_not_refined hb] at hpr
      simp only [Prod.mk.injEq] at hpl hpr
      rcases hg with hg | hg
      · exact absurd hpl.2.symm hg
      · exact absurd hpr.2.symm hg
  | _ => rfl

/-- An edge between two bases carries every point of the lower into the upper: the leaf rules
relate ranges that include one another, and the theory reads nothing of a compound base. -/
theorem Subtyping.inBase_mono {a b : Ty} (h : Subtyping T a b)
    (ha : a.isRefined = false) (hb : b.isRefined = false) {p : T.Point}
    (hp : T.inBase p a) : T.inBase p b := by
  cases h with
  | base _ => exact hp
  | uintRange hmn => exact T.below_mono hp hmn
  | uintRangeInt _ => exact T.below_int hp
  | refined hpl hpr hg _ _ | refinedRange hpl hpr hg _ _ =>
      rw [Ty.peel_of_not_refined ha] at hpl
      rw [Ty.peel_of_not_refined hb] at hpr
      simp only [Prod.mk.injEq] at hpl hpr
      rcases hg with hg | hg
      · exact absurd hpl.2.symm hg
      · exact absurd hpr.2.symm hg
  | _ => trivial

/-- Two peeled sides related by the `refined` premises are related, whether or not either side
carries a layer: with neither, each type is its base. -/
theorem Subtyping.of_peel {x z : Ty} (hx : x.WellFormed) (hz : z.WellFormed)
    (hbase : Subtyping T x.peel.1 z.peel.1) (hent : T.Entails x.peel.1 x.peel.2 z.peel.2) :
    Subtyping T x z := by
  cases hX : x.peel.2 with
  | cons _ _ => exact .refined rfl rfl (.inl (by simp [hX])) hent hbase
  | nil =>
      cases hZ : z.peel.2 with
      | cons _ _ => exact .refined rfl rfl (.inr (by simp [hZ])) hent hbase
      | nil =>
          rw [Ty.peel_nil_self hx hX, Ty.peel_nil_self hz hZ] at hbase
          exact hbase

/-- Two peeled sides related by the `refinedRange` premises are related: a range demand between
two bare bases has a point outside the range, so some side carries a layer. -/
theorem Subtyping.of_peel_at {x z : Ty} (hrd : rangeDemand x.peel.1 z.peel.1 = true)
    (hent : T.EntailsAt x.peel.1 z.peel.1 x.peel.2 z.peel.2) : Subtyping T x z := by
  cases hX : x.peel.2 with
  | cons _ _ => exact .refinedRange rfl rfl (.inl (by simp [hX])) hrd hent
  | nil =>
      cases hZ : z.peel.2 with
      | cons _ _ => exact .refinedRange rfl rfl (.inr (by simp [hZ])) hrd hent
      | nil =>
          obtain ⟨p, hp, hnp⟩ := rangeDemand_escapes T hrd
          rw [hX] at hent
          exact absurd (hent p hp rfl).1 hnp

/-- The free theory entails least: a derivation in it is a derivation in every theory, since every
theory's point reads as a free point (`Theory.Entails.of_free`, `Theory.EntailsAt.of_free`). -/
theorem Subtyping.of_free {x y : Ty} (h : Subtyping Theory.free x y) : Subtyping T x y := by
  induction h with
  | base b => exact .base b
  | uintRange h => exact .uintRange h
  | uintRangeInt n => exact .uintRangeInt n
  | dataSource s => exact .dataSource s
  | txn => exact .txn
  | fnCompute hk hnd _ _ ihd ihc => exact .fnCompute hk hnd ihd ihc
  | fnData _ _ _ ih1 ih2 ih3 => exact .fnData ih1 ih2 ih3
  | tuple hlen _ ih => exact .tuple hlen ih
  | tupleOpen hlen _ ih => exact .tupleOpen hlen ih
  | openTuple hlen _ ih => exact .openTuple hlen ih
  | record hsome _ ih => exact .record hsome ih
  | variant hsome _ ih => exact .variant hsome ih
  | refined hpl hpr hg hent _ ih => exact .refined hpl hpr hg (Theory.Entails.of_free hent) ih
  | refinedRange hpl hpr hg hrd hent =>
      exact .refinedRange hpl hpr hg hrd (Theory.EntailsAt.of_free hrd hent)

end CclFormal
