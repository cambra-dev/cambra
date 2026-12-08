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

The relation is read in a theory `T` (`Theory.lean`). `Subtyping T x y` holds where `x` is
structurally below `y` (`StructurallyBelow`) and every value of `x` is one of `y` in `T`
(`Theory.Within`). The structural part compares shapes: the widths, keys and kinds that no theory
reads, and any two leaves of the `Int` chain. The semantic part reads each type's leaves and
refinements at the root, through the paths of its positions and fields, so a refinement on a product
and the refinements of its positions are read together and one predicate can relate several
positions. A function's domain and codomain and a variant's payloads are not paths: each pair is
related in its own frame, structurally and semantically, by the rule that relates the two
functions or variants. Every theory entails what holds in the free theory, so the free theory's
relation is contained in every theory's (`Subtyping.of_free`).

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

/-- The structural part of the subtype relation, in the theory `T`: the shapes no theory reads.
One constructor per `constrain_go` arm on concrete types, with the refinement arm split into a
layer on either side, which the structural part passes over. Two leaves of the `Int` chain are
structurally related whatever their ranges; the semantic part (`Theory.Within`) reads the ranges. A
function's domain and codomain and a variant's payloads are each related in their own frame,
structurally and semantically. -/
inductive StructurallyBelow (T : Theory) : Ty → Ty → Prop where
  /-- Leaves match by equality — `(Base(a), Base(b)) if a == b`. -/
  | base (b : BaseTy) : StructurallyBelow T (.base b) (.base b)
  /-- Two leaves of the `Int` chain: `Int` and the ranges `0..𝑛`, which are sets of `Int`s. Which
  values the lower holds is the semantic part's question. -/
  | chain {a b : Ty} : inIntChain a = true → inIntChain b = true → StructurallyBelow T a b
  | dataSource (s : String) : StructurallyBelow T (.dataSource s) (.dataSource s)
  | txn : StructurallyBelow T .txn .txn
  /-- Function edge, non-`data`-`data` kinds: the two kinds are equal (so both are `compute`), the
  domain is contravariant, and the codomains compare directly — a refinement's binding is its
  index, so the edge needs no binder correspondence. -/
  | fnCompute {n0 n1 k0 k1 d0 c0 d1 c1} :
      kindOk k0 k1 →
      ¬(k0 = .data ∧ k1 = .data) →
      StructurallyBelow T d1 d0 → T.Within d1 d0 →
      StructurallyBelow T c0 c1 → T.Within c0 c1 →
      StructurallyBelow T (.fn n0 k0 d0 c0) (.fn n1 k1 d1 c1)
  /-- Function edge, `data`-`data`: the domain is the data, so it is **invariant** — both
  directions (`constrain_go`: "Data domains are invariant"). -/
  | fnData {n0 n1 d0 c0 d1 c1} :
      StructurallyBelow T d1 d0 → T.Within d1 d0 →
      StructurallyBelow T d0 d1 → T.Within d0 d1 →
      StructurallyBelow T c0 c1 → T.Within c0 c1 →
      StructurallyBelow T (.fn n0 .data d0 c0) (.fn n1 .data d1 c1)
  /-- Closed tuples: the width is part of the type, so the two widths are equal and each lhs
  position is structurally below the rhs one. -/
  | tuple {a b} :
      a.length = b.length →
      (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 → StructurallyBelow T t0 t1) →
      StructurallyBelow T (.tuple a) (.tuple b)
  /-- A closed tuple below an open one: every position the open tuple lists exists in the closed
  one and is structurally below it. -/
  | tupleOpen {a b} :
      b.length ≤ a.length →
      (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 → StructurallyBelow T t0 t1) →
      StructurallyBelow T (.tuple a) (.openTuple b)
  /-- Two open tuples: the lower lists at least the upper's positions. No rule puts an open tuple
  below a closed one, since an open tuple fixes no width. -/
  | openTuple {a b} :
      b.length ≤ a.length →
      (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 → StructurallyBelow T t0 t1) →
      StructurallyBelow T (.openTuple a) (.openTuple b)
  /-- Named width: every field the rhs demands is present (find-first) in the lhs and structurally
  below it. -/
  | record {a b} :
      (∀ n t1, (n, t1) ∈ b → (lookupBy a n).isSome) →
      (∀ n t0 t1, (n, t1) ∈ b → lookupBy a n = some t0 → StructurallyBelow T t0 t1) →
      StructurallyBelow T (.record a) (.record b)
  /-- Variant width is the dual: every tag the lhs may produce is accepted (find-first) by the rhs,
  and each payload is below the rhs one in its own frame. -/
  | variant {a b} :
      (∀ k t0, (k, t0) ∈ a → (lookupBy b k).isSome) →
      (∀ k t0 t1, (k, t0) ∈ a → lookupBy b k = some t1 → StructurallyBelow T t0 t1) →
      (∀ k t0 t1, (k, t0) ∈ a → lookupBy b k = some t1 → T.Within t0 t1) →
      StructurallyBelow T (.variant a) (.variant b)
  /-- A refinement layer on the lhs: its predicates are the semantic part's. -/
  | refinedL {b ps y} : StructurallyBelow T b y → StructurallyBelow T (.refined b ps) y
  /-- A refinement layer on the rhs. -/
  | refinedR {x b ps} : StructurallyBelow T x b → StructurallyBelow T x (.refined b ps)

/-- The declarative concrete subtype relation, in the theory `T` of the refinement predicates:
structurally below, and every value of the lhs is one of the rhs. -/
def Subtyping (T : Theory) (x y : Ty) : Prop := StructurallyBelow T x y ∧ T.Within x y

variable {T : Theory}

/-- Two function types relate semantically wherever they relate structurally: a function is a
leaf the theory does not read, and it carries no lifted refinement. -/
theorem Theory.within_fn {n0 n1 : Option String} {k0 k1 : FunKind} {d0 c0 d1 c1 : Ty} :
    T.Within (.fn n0 k0 d0 c0) (.fn n1 k1 d1 c1) := by
  intro p _ _
  refine ⟨fun e he => ?_, by simp [Ty.liftedRefinements, Predicate.allHold]⟩
  simp only [Ty.leaves, List.mem_singleton] at he
  subst he
  trivial

/-- Function edge, non-`data`-`data` kinds, from its frames' edges. -/
theorem Subtyping.fnCompute {n0 n1 k0 k1 d0 c0 d1 c1} (hok : kindOk k0 k1)
    (hnd : ¬(k0 = .data ∧ k1 = .data)) (hd : Subtyping T d1 d0) (hc : Subtyping T c0 c1) :
    Subtyping T (.fn n0 k0 d0 c0) (.fn n1 k1 d1 c1) :=
  ⟨.fnCompute hok hnd hd.1 hd.2 hc.1 hc.2, Theory.within_fn⟩

/-- Function edge, `data`-`data`, from its frames' edges. -/
theorem Subtyping.fnData {n0 n1 d0 c0 d1 c1} (hd : Subtyping T d1 d0) (hd' : Subtyping T d0 d1)
    (hc : Subtyping T c0 c1) : Subtyping T (.fn n0 .data d0 c0) (.fn n1 .data d1 c1) :=
  ⟨.fnData hd.1 hd.2 hd'.1 hd'.2 hc.1 hc.2, Theory.within_fn⟩

/-! ## Peeling both sides of a structural edge -/

theorem StructurallyBelow.of_peel_left : {x y : Ty} →
    StructurallyBelow T x.peel.1 y → StructurallyBelow T x y
  | .refined _ _, _, h => .refinedL (StructurallyBelow.of_peel_left h)
  | .base _, _, h | .uintRange _, _, h | .dataSource _, _, h | .txn, _, h | .fn .., _, h
  | .tuple _, _, h | .openTuple _, _, h | .record _, _, h | .variant _, _, h => h

theorem StructurallyBelow.of_peel_right : {x y : Ty} →
    StructurallyBelow T x y.peel.1 → StructurallyBelow T x y
  | _, .refined _ _, h => .refinedR (StructurallyBelow.of_peel_right h)
  | _, .base _, h | _, .uintRange _, h | _, .dataSource _, h | _, .txn, h | _, .fn .., h
  | _, .tuple _, h | _, .openTuple _, h | _, .record _, h | _, .variant _, h => h

/-- A leaf of the `Int` chain carries no refinement layer. -/
theorem Ty.isRefined_of_inIntChain {t : Ty} (h : inIntChain t = true) : t.isRefined = false := by
  match t, h with
  | .base .int, _ | .uintRange _, _ => rfl

/-- Peeling both sides keeps a structural edge: the structural part passes over every layer. -/
theorem StructurallyBelow.peel {x y : Ty} (h : StructurallyBelow T x y) :
    StructurallyBelow T x.peel.1 y.peel.1 := by
  induction h with
  | refinedL _ ih => exact ih
  | refinedR _ ih => exact ih
  | chain ha hb =>
      rw [Ty.peel_of_not_refined (Ty.isRefined_of_inIntChain ha),
        Ty.peel_of_not_refined (Ty.isRefined_of_inIntChain hb)]
      exact .chain ha hb
  | base b => exact .base b
  | dataSource s => exact .dataSource s
  | txn => exact .txn
  | fnCompute h1 h2 h3 h4 h5 h6 => exact .fnCompute h1 h2 h3 h4 h5 h6
  | fnData h1 h2 h3 h4 h5 h6 => exact .fnData h1 h2 h3 h4 h5 h6
  | tuple h1 h2 => exact .tuple h1 h2
  | tupleOpen h1 h2 => exact .tupleOpen h1 h2
  | openTuple h1 h2 => exact .openTuple h1 h2
  | record h1 h2 => exact .record h1 h2
  | variant h1 h2 h3 => exact .variant h1 h2 h3

theorem StructurallyBelow.peel_iff {x y : Ty} :
    StructurallyBelow T x y ↔ StructurallyBelow T x.peel.1 y.peel.1 :=
  ⟨StructurallyBelow.peel, fun h => .of_peel_left (.of_peel_right h)⟩

/-! ## The free theory entails least -/

/-- A free structural edge holds in every theory: its frames' `Within`s do
(`Theory.Within.of_free`). -/
theorem StructurallyBelow.of_free {x y : Ty} (h : StructurallyBelow Theory.free x y) :
    StructurallyBelow T x y := by
  induction h with
  | base b => exact .base b
  | chain ha hb => exact .chain ha hb
  | dataSource s => exact .dataSource s
  | txn => exact .txn
  | fnCompute hk hnd _ hwd _ hwc ihd ihc =>
      exact .fnCompute hk hnd ihd (Theory.Within.of_free hwd) ihc (Theory.Within.of_free hwc)
  | fnData _ h1 _ h2 _ h3 ih1 ih2 ih3 =>
      exact .fnData ih1 (Theory.Within.of_free h1) ih2 (Theory.Within.of_free h2) ih3
        (Theory.Within.of_free h3)
  | tuple hlen _ ih => exact .tuple hlen ih
  | tupleOpen hlen _ ih => exact .tupleOpen hlen ih
  | openTuple hlen _ ih => exact .openTuple hlen ih
  | record hsome _ ih => exact .record hsome ih
  | variant hsome _ hw ih =>
      exact .variant hsome ih fun k t0 t1 hm hl => Theory.Within.of_free (hw k t0 t1 hm hl)
  | refinedL _ ih => exact .refinedL ih
  | refinedR _ ih => exact .refinedR ih

/-- The free theory entails least: a derivation in it is one in every theory. -/
theorem Subtyping.of_free {x y : Ty} (h : Subtyping Theory.free x y) : Subtyping T x y :=
  ⟨StructurallyBelow.of_free h.1, Theory.Within.of_free h.2⟩

end CclFormal
