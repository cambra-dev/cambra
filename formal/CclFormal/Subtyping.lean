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
functions or variants. The relation is judged in a context `Δ` of binders, innermost first
(`Binder`). A codomain is related with its binder's value in the rhs's domain, the arguments both
functions accept, so a codomain's refinement may read the binder as the domain describes it. A
product's parts are related with the product edge's lhs as a root, and a tuple's position with its
earlier positions as aliases of that root, so a position's refinement reads the earlier positions as
the lhs holds them (`positionContext`).
Every theory entails what holds in the free theory, so the free theory's relation is contained in
every theory's (`Subtyping.of_free`).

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

/-- Whether a type is a product: a tuple, an open tuple, or a record. -/
def Ty.isProduct : Ty → Bool
  | .tuple _ | .openTuple _ | .record _ => true
  | _ => false

/-! ## A product's parts

A product edge relates its parts in a context of its own. Where the product is an edge of its own,
mode `none`, the context gains the edge's lhs as its root (`Binder.root`), refinement layers
included. Where the product is a part of an enclosing product's edge, mode `some σ` with `σ` its
path from that edge's root, the parts are judged under that root. Position `𝑖` of a tuple is judged
with its earlier positions as aliases of the root (`positionAliases`): telescope numbering makes
position `𝑖 - 1` its binder `piBound 0`. A function's and a variant's frames are edges of their own.
-/

/-- The context a product's parts are judged in, before a tuple position's aliases: the context
with the lhs as a new root where the product is an edge of its own. -/
def partsContext (Δ : List Binder) (x : Ty) : Option Path → List Binder
  | none => .root x :: Δ
  | some _ => Δ

/-- A product's path from the nearest root. -/
def partPath : Option Path → Path
  | none => []
  | some σ => σ

/-- The earlier positions of position `𝑖` of the tuple at `σ` from the nearest root, nearest first:
`piBound 𝑗` of position `𝑖` is position `𝑖 - 1 - 𝑗`. -/
def positionAliases (σ : Path) : Nat → List Binder
  | 0 => []
  | i + 1 => .alias (σ ++ [.idx i]) :: positionAliases σ i

/-- The context position `𝑖` of a tuple related at mode `m` in `Δ`, with lhs `x`, is judged in. -/
def positionContext (Δ : List Binder) (x : Ty) (m : Option Path) (i : Nat) : List Binder :=
  positionAliases (partPath m) i ++ partsContext Δ x m

/-- The mode a part at `k` of a product related at mode `m` is judged at. -/
def partMode (m : Option Path) (k : FieldKey) : Option Path := some (partPath m ++ [k])

/-- The structural part of the subtype relation, in the theory `T`, in the context `Δ`, at the mode
`m`: the shapes no theory reads. One constructor per `constrain_go` arm on concrete types. A
product's rule takes both sides with their refinement layers and judges the parts in the product's
context (`partsContext`); a refinement layer on any other type passes to its base. Two leaves of the
`Int` chain are structurally related whatever their ranges; the semantic part (`Theory.Within`)
reads the ranges. A function's domain and codomain and a variant's payloads are each related as an
edge of their own, structurally and semantically. A codomain is related with the function's binder
in the rhs's domain: every argument the rhs accepts is one the lhs accepts. -/
inductive StructurallyBelow (T : Theory) : List Binder → Option Path → Ty → Ty → Prop where
  /-- Leaves match by equality — `(Base(a), Base(b)) if a == b`. -/
  | base {Δ m} (b : BaseTy) : StructurallyBelow T Δ m (.base b) (.base b)
  /-- Two leaves of the `Int` chain: `Int` and the ranges `0..𝑛`, which are sets of `Int`s. Which
  values the lower holds is the semantic part's question. -/
  | chain {Δ m} {a b : Ty} : inIntChain a = true → inIntChain b = true →
      StructurallyBelow T Δ m a b
  | dataSource {Δ m} (s : String) : StructurallyBelow T Δ m (.dataSource s) (.dataSource s)
  | txn {Δ m} : StructurallyBelow T Δ m .txn .txn
  /-- Function edge, non-`data`-`data` kinds: the two kinds are equal (so both are `compute`), the
  domain is contravariant, and the codomains compare directly with the binder in the rhs's domain —
  a refinement's binding is its index, so the edge needs no binder correspondence. -/
  | fnCompute {Δ m n0 n1 k0 k1 d0 c0 d1 c1} :
      kindOk k0 k1 →
      ¬(k0 = .data ∧ k1 = .data) →
      StructurallyBelow T Δ none d1 d0 → T.Within Δ d1 d0 →
      StructurallyBelow T (.dom d1 :: Δ) none c0 c1 → T.Within (.dom d1 :: Δ) c0 c1 →
      StructurallyBelow T Δ m (.fn n0 k0 d0 c0) (.fn n1 k1 d1 c1)
  /-- Function edge, `data`-`data`: the domain is the data, so it is **invariant** — both
  directions (`constrain_go`: "Data domains are invariant"). -/
  | fnData {Δ m n0 n1 d0 c0 d1 c1} :
      StructurallyBelow T Δ none d1 d0 → T.Within Δ d1 d0 →
      StructurallyBelow T Δ none d0 d1 → T.Within Δ d0 d1 →
      StructurallyBelow T (.dom d1 :: Δ) none c0 c1 → T.Within (.dom d1 :: Δ) c0 c1 →
      StructurallyBelow T Δ m (.fn n0 .data d0 c0) (.fn n1 .data d1 c1)
  /-- Closed tuples: the width is part of the type, so the two widths are equal and each lhs
  position is structurally below the rhs one. -/
  | tuple {Δ m x y a b} :
      x.peel.1 = .tuple a → y.peel.1 = .tuple b → a.length = b.length →
      (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 →
        StructurallyBelow T (positionContext Δ x m i) (partMode m (.idx i)) t0 t1) →
      StructurallyBelow T Δ m x y
  /-- A closed tuple below an open one: every position the open tuple lists exists in the closed
  one and is structurally below it. -/
  | tupleOpen {Δ m x y a b} :
      x.peel.1 = .tuple a → y.peel.1 = .openTuple b → b.length ≤ a.length →
      (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 →
        StructurallyBelow T (positionContext Δ x m i) (partMode m (.idx i)) t0 t1) →
      StructurallyBelow T Δ m x y
  /-- Two open tuples: the lower lists at least the upper's positions. No rule puts an open tuple
  below a closed one, since an open tuple fixes no width. -/
  | openTuple {Δ m x y a b} :
      x.peel.1 = .openTuple a → y.peel.1 = .openTuple b → b.length ≤ a.length →
      (∀ (i : Nat) t0 t1, a[i]? = some t0 → b[i]? = some t1 →
        StructurallyBelow T (positionContext Δ x m i) (partMode m (.idx i)) t0 t1) →
      StructurallyBelow T Δ m x y
  /-- Named width: every field the rhs demands is present (find-first) in the lhs and structurally
  below it. -/
  | record {Δ m x y a b} :
      x.peel.1 = .record a → y.peel.1 = .record b →
      (∀ n t1, (n, t1) ∈ b → (lookupBy a n).isSome) →
      (∀ n t0 t1, (n, t1) ∈ b → lookupBy a n = some t0 →
        StructurallyBelow T (partsContext Δ x m) (partMode m (.name n)) t0 t1) →
      StructurallyBelow T Δ m x y
  /-- Variant width is the dual: every tag the lhs may produce is accepted (find-first) by the rhs,
  and each payload is below the rhs one as an edge of its own. -/
  | variant {Δ m a b} :
      (∀ k t0, (k, t0) ∈ a → (lookupBy b k).isSome) →
      (∀ k t0 t1, (k, t0) ∈ a → lookupBy b k = some t1 → StructurallyBelow T Δ none t0 t1) →
      (∀ k t0 t1, (k, t0) ∈ a → lookupBy b k = some t1 → T.Within Δ t0 t1) →
      StructurallyBelow T Δ m (.variant a) (.variant b)
  /-- A refinement layer on an lhs other than a product: its predicates are the semantic part's. -/
  | refinedL {Δ m b ps y} : b.peel.1.isProduct = false → StructurallyBelow T Δ m b y →
      StructurallyBelow T Δ m (.refined b ps) y
  /-- A refinement layer on an rhs other than a product. -/
  | refinedR {Δ m x b ps} : b.peel.1.isProduct = false → StructurallyBelow T Δ m x b →
      StructurallyBelow T Δ m x (.refined b ps)

/-- The declarative concrete subtype relation, in the theory `T` of the refinement predicates, in
the context `Δ`: structurally below as an edge of its own, and every value of the lhs is one of the
rhs. -/
def Subtyping (T : Theory) (Δ : List Binder) (x y : Ty) : Prop :=
  StructurallyBelow T Δ none x y ∧ T.Within Δ x y

variable {T : Theory}

/-- Two function types relate semantically wherever they relate structurally: a function is a
leaf the theory does not read, and it carries no lifted refinement. -/
theorem Theory.within_fn {Δ : List Binder} {n0 n1 : Option String} {k0 k1 : FunKind}
    {d0 c0 d1 c1 : Ty} : T.Within Δ (.fn n0 k0 d0 c0) (.fn n1 k1 d1 c1) := by
  intro p _ _ _
  refine ⟨fun e he => ?_, by simp [Ty.refinementsIn, Ty.liftedRefinements, Predicate.allHold]⟩
  simp only [Ty.leaves, List.mem_singleton] at he
  subst he
  trivial

/-- Function edge, non-`data`-`data` kinds, from its frames' edges. -/
theorem Subtyping.fnCompute {Δ n0 n1 k0 k1 d0 c0 d1 c1} (hok : kindOk k0 k1)
    (hnd : ¬(k0 = .data ∧ k1 = .data)) (hd : Subtyping T Δ d1 d0)
    (hc : Subtyping T (.dom d1 :: Δ) c0 c1) : Subtyping T Δ (.fn n0 k0 d0 c0) (.fn n1 k1 d1 c1) :=
  ⟨.fnCompute hok hnd hd.1 hd.2 hc.1 hc.2, Theory.within_fn⟩

/-- Function edge, `data`-`data`, from its frames' edges. -/
theorem Subtyping.fnData {Δ n0 n1 d0 c0 d1 c1} (hd : Subtyping T Δ d1 d0)
    (hd' : Subtyping T Δ d0 d1) (hc : Subtyping T (.dom d1 :: Δ) c0 c1) :
    Subtyping T Δ (.fn n0 .data d0 c0) (.fn n1 .data d1 c1) :=
  ⟨.fnData hd.1 hd.2 hd'.1 hd'.2 hc.1 hc.2, Theory.within_fn⟩

/-! ## Peeling both sides of a structural edge -/

/-- A leaf of the `Int` chain carries no refinement layer. -/
theorem Ty.isRefined_of_inIntChain {t : Ty} (h : inIntChain t = true) : t.isRefined = false := by
  match t, h with
  | .base .int, _ | .uintRange _, _ => rfl

theorem Ty.isProduct_peel_of_inIntChain {t : Ty} (h : inIntChain t = true) :
    t.peel.1.isProduct = false := by
  match t, h with
  | .base .int, _ | .uintRange _, _ => rfl

theorem Ty.peel_peel (t : Ty) : t.peel.1.peel.1 = t.peel.1 := by
  rw [Ty.peel_fst_peel]

theorem StructurallyBelow.of_peel_left {Δ : List Binder} {m : Option Path} : {x y : Ty} →
    x.peel.1.isProduct = false → StructurallyBelow T Δ m x.peel.1 y → StructurallyBelow T Δ m x y
  | .refined _ _, _, hp, h => .refinedL hp (StructurallyBelow.of_peel_left hp h)
  | .base _, _, _, h | .uintRange _, _, _, h | .dataSource _, _, _, h | .txn, _, _, h
  | .fn .., _, _, h | .tuple _, _, _, h | .openTuple _, _, _, h | .record _, _, _, h
  | .variant _, _, _, h => h

theorem StructurallyBelow.of_peel_right {Δ : List Binder} {m : Option Path} : {x y : Ty} →
    y.peel.1.isProduct = false → StructurallyBelow T Δ m x y.peel.1 → StructurallyBelow T Δ m x y
  | _, .refined _ _, hp, h => .refinedR hp (StructurallyBelow.of_peel_right hp h)
  | _, .base _, _, h | _, .uintRange _, _, h | _, .dataSource _, _, h | _, .txn, _, h
  | _, .fn .., _, h | _, .tuple _, _, h | _, .openTuple _, _, h | _, .record _, _, h
  | _, .variant _, _, h => h

/-- An edge whose lhs is no product relates an rhs that is no product: the product rules are the
only ones relating a product. -/
theorem StructurallyBelow.isProduct_peel {Δ : List Binder} {m : Option Path} {x y : Ty}
    (h : StructurallyBelow T Δ m x y) : x.peel.1.isProduct = y.peel.1.isProduct := by
  induction h with
  | refinedL _ _ ih => simpa [Ty.peel] using ih
  | refinedR _ _ ih => simpa [Ty.peel] using ih
  | chain ha hb =>
      rw [Ty.isProduct_peel_of_inIntChain ha, Ty.isProduct_peel_of_inIntChain hb]
  | tuple hx hy => rw [hx, hy]; rfl
  | tupleOpen hx hy => rw [hx, hy]; rfl
  | openTuple hx hy => rw [hx, hy]; rfl
  | record hx hy => rw [hx, hy]; rfl
  | _ => rfl

/-- Peeling both sides keeps a structural edge whose sides are no products: the structural part
passes over every layer of one. -/
theorem StructurallyBelow.peel {Δ : List Binder} {m : Option Path} {x y : Ty}
    (h : StructurallyBelow T Δ m x y) (hx : x.peel.1.isProduct = false) :
    StructurallyBelow T Δ m x.peel.1 y.peel.1 := by
  induction h with
  | refinedL _ _ ih => exact ih (by simpa [Ty.peel] using hx)
  | refinedR _ _ ih => exact ih hx
  | chain ha hb =>
      rw [Ty.peel_of_not_refined (Ty.isRefined_of_inIntChain ha),
        Ty.peel_of_not_refined (Ty.isRefined_of_inIntChain hb)]
      exact .chain ha hb
  | base b => exact .base b
  | dataSource s => exact .dataSource s
  | txn => exact .txn
  | fnCompute h1 h2 h3 h4 h5 h6 => exact .fnCompute h1 h2 h3 h4 h5 h6
  | fnData h1 h2 h3 h4 h5 h6 => exact .fnData h1 h2 h3 h4 h5 h6
  | tuple hx' => rw [hx'] at hx; cases hx
  | tupleOpen hx' => rw [hx'] at hx; cases hx
  | openTuple hx' => rw [hx'] at hx; cases hx
  | record hx' => rw [hx'] at hx; cases hx
  | variant h1 h2 h3 => exact .variant h1 h2 h3

theorem StructurallyBelow.peel_iff {Δ : List Binder} {m : Option Path} {x y : Ty}
    (hx : x.peel.1.isProduct = false) (hy : y.peel.1.isProduct = false) :
    StructurallyBelow T Δ m x y ↔ StructurallyBelow T Δ m x.peel.1 y.peel.1 :=
  ⟨fun h => h.peel hx, fun h => .of_peel_left hx (.of_peel_right hy h)⟩

/-! ## The free theory entails least -/

/-- A free structural edge holds in every theory: its frames' `Within`s do
(`Theory.Within.of_free`). -/
theorem StructurallyBelow.of_free {Δ : List Binder} {m : Option Path} {x y : Ty}
    (h : StructurallyBelow Theory.free Δ m x y) : StructurallyBelow T Δ m x y := by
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
  | tuple hx hy hlen _ ih => exact .tuple hx hy hlen ih
  | tupleOpen hx hy hlen _ ih => exact .tupleOpen hx hy hlen ih
  | openTuple hx hy hlen _ ih => exact .openTuple hx hy hlen ih
  | record hx hy hsome _ ih => exact .record hx hy hsome ih
  | variant hsome _ hw ih =>
      exact .variant hsome ih fun k t0 t1 hm hl => Theory.Within.of_free (hw k t0 t1 hm hl)
  | refinedL hp _ ih => exact .refinedL hp ih
  | refinedR hp _ ih => exact .refinedR hp ih

/-- The free theory entails least: a derivation in it is one in every theory. -/
theorem Subtyping.of_free {Δ : List Binder} {x y : Ty} (h : Subtyping Theory.free Δ x y) :
    Subtyping T Δ x y :=
  ⟨StructurallyBelow.of_free h.1, Theory.Within.of_free h.2⟩

/-! ## A part's context -/

theorem rootRoot_positionAliases (σ : Path) (Δ : List Binder) :
    (i : Nat) → rootRoot (positionAliases σ i ++ Δ) = rootRoot Δ
  | 0 => rfl
  | i + 1 => rootRoot_positionAliases σ Δ i

theorem inBinders_positionAliases {p : T.Point} (σ : Path) (Δ : List Binder) :
    (i : Nat) → (T.inBinders p (positionAliases σ i ++ Δ) ↔ T.inBinders p Δ)
  | 0 => Iff.rfl
  | i + 1 => inBinders_positionAliases σ Δ i

theorem Binder.SameShape.positionAliases {Δ Δ' : List Binder} (h : Binder.SameShape Δ Δ')
    (σ : Path) : (i : Nat) → Binder.SameShape (positionAliases σ i ++ Δ) (positionAliases σ i ++ Δ')
  | 0 => h
  | i + 1 => (Binder.SameShape.positionAliases h σ i).alias _

theorem Binder.SameShape.partsContext {Δ Δ' : List Binder} (h : Binder.SameShape Δ Δ') (x x' : Ty) :
    (m : Option Path) → Binder.SameShape (partsContext Δ x m) (partsContext Δ' x' m)
  | none => h.root x x'
  | some _ => h

theorem Binder.SameShape.positionContext {Δ Δ' : List Binder} (h : Binder.SameShape Δ Δ')
    (x x' : Ty) (m : Option Path) (i : Nat) :
    Binder.SameShape (positionContext Δ x m i) (positionContext Δ' x' m i) :=
  (h.partsContext x x' m).positionAliases _ i

/-! ## Narrowing the context

A relation judged in `Δ` holds in any `Δ'` of the same shape whose every point is in `Δ`: a
codomain's binder narrowed to a smaller domain, or a root narrowed to a smaller lhs. -/

theorem inBinders_partsContext_narrow {Δ Δ' : List Binder} (hs : Binder.SameShape Δ Δ')
    (hΔ : ∀ p, T.inBinders p Δ' → T.inBinders p Δ) (x : Ty) :
    (m : Option Path) → ∀ p, T.inBinders p (partsContext Δ' x m) →
      T.inBinders p (partsContext Δ x m)
  | none => Theory.inBinders_cons_narrow hs hΔ _
  | some _ => hΔ

theorem inBinders_positionContext_narrow {Δ Δ' : List Binder} (hs : Binder.SameShape Δ Δ')
    (hΔ : ∀ p, T.inBinders p Δ' → T.inBinders p Δ) (x : Ty) (m : Option Path) (i : Nat) :
    ∀ p, T.inBinders p (positionContext Δ' x m i) → T.inBinders p (positionContext Δ x m i) :=
  fun p h => (inBinders_positionAliases _ _ i).mpr
    (inBinders_partsContext_narrow hs hΔ x m p ((inBinders_positionAliases _ _ i).mp h))

theorem StructurallyBelow.narrow {Δ Δ' : List Binder} {m : Option Path} {x y : Ty}
    (h : StructurallyBelow T Δ m x y) (hs : Binder.SameShape Δ Δ')
    (hΔ : ∀ p, T.inBinders p Δ' → T.inBinders p Δ) : StructurallyBelow T Δ' m x y := by
  induction h generalizing Δ' with
  | base b => exact .base b
  | chain ha hb => exact .chain ha hb
  | dataSource s => exact .dataSource s
  | txn => exact .txn
  | fnCompute hk hnd _ hwd _ hwc ihd ihc =>
      exact .fnCompute hk hnd (ihd hs hΔ) (hwd.narrow hs hΔ)
        (ihc (hs.dom _ _) (Theory.inBinders_cons_narrow hs hΔ _))
        (hwc.narrow (hs.dom _ _) (Theory.inBinders_cons_narrow hs hΔ _))
  | fnData _ h1 _ h2 _ h3 ih1 ih2 ih3 =>
      exact .fnData (ih1 hs hΔ) (h1.narrow hs hΔ) (ih2 hs hΔ) (h2.narrow hs hΔ)
        (ih3 (hs.dom _ _) (Theory.inBinders_cons_narrow hs hΔ _))
        (h3.narrow (hs.dom _ _) (Theory.inBinders_cons_narrow hs hΔ _))
  | @tuple Δ m x y a b hx hy hlen _ ih =>
      exact .tuple hx hy hlen fun i t0 t1 h0 h1 =>
        ih i t0 t1 h0 h1 (hs.positionContext x x m i)
          (inBinders_positionContext_narrow hs hΔ x m i)
  | @tupleOpen Δ m x y a b hx hy hlen _ ih =>
      exact .tupleOpen hx hy hlen fun i t0 t1 h0 h1 =>
        ih i t0 t1 h0 h1 (hs.positionContext x x m i)
          (inBinders_positionContext_narrow hs hΔ x m i)
  | @openTuple Δ m x y a b hx hy hlen _ ih =>
      exact .openTuple hx hy hlen fun i t0 t1 h0 h1 =>
        ih i t0 t1 h0 h1 (hs.positionContext x x m i)
          (inBinders_positionContext_narrow hs hΔ x m i)
  | @record Δ m x y a b hx hy hsome _ ih =>
      exact .record hx hy hsome fun n t0 t1 hm hl =>
        ih n t0 t1 hm hl (hs.partsContext x x m) (inBinders_partsContext_narrow hs hΔ x m)
  | variant hsome _ hw ih =>
      exact .variant hsome (fun k t0 t1 hm hl => ih k t0 t1 hm hl hs hΔ)
        fun k t0 t1 hm hl => (hw k t0 t1 hm hl).narrow hs hΔ
  | refinedL hp _ ih => exact .refinedL hp (ih hs hΔ)
  | refinedR hp _ ih => exact .refinedR hp (ih hs hΔ)

theorem Subtyping.narrow {Δ Δ' : List Binder} {x y : Ty} (h : Subtyping T Δ x y)
    (hs : Binder.SameShape Δ Δ') (hΔ : ∀ p, T.inBinders p Δ' → T.inBinders p Δ) :
    Subtyping T Δ' x y :=
  ⟨h.1.narrow hs hΔ, h.2.narrow hs hΔ⟩

/-! ## Reading a judgment in another context

A relation judged in `Δ` holds in a context `Δ'` that `Δ` is read in (`Theory.ReadsIn`). Where the
relation is a part of a product's edge, `ρ` also reads `Δ`'s nearest root at `Δ'`'s, which the
parts' aliases read. -/

/-- `ρ` reads `Δ`'s nearest root at `Δ'`'s. -/
def ReadsRoot (ρ : Nat → Loc) (Δ Δ' : List Binder) : Prop :=
  Loc.relocate ρ (rootRoot Δ, []) = (rootRoot Δ', [])

theorem Theory.ReadsIn.positionAliases {ρ : Nat → Loc} {Δ Δ' : List Binder}
    (h : T.ReadsIn ρ Δ Δ') (hroot : ReadsRoot ρ Δ Δ') (σ : Path) :
    (i : Nat) → T.ReadsIn ρ (positionAliases σ i ++ Δ) (positionAliases σ i ++ Δ')
  | 0 => h
  | i + 1 => by
      refine Theory.ReadsIn.alias (Theory.ReadsIn.positionAliases h hroot σ i) ?_ _
      rw [rootRoot_positionAliases, rootRoot_positionAliases]
      exact hroot

/-- Reading a context in another extends to a product's parts. -/
theorem Theory.ReadsIn.partsContext {ρ : Nat → Loc} {Δ Δ' : List Binder} (h : T.ReadsIn ρ Δ Δ')
    (x : Ty) : (m : Option Path) → (m.isSome → ReadsRoot ρ Δ Δ') →
      ∃ ρ', T.ReadsIn ρ' (partsContext Δ x m) (partsContext Δ' x m) ∧
        ReadsRoot ρ' (partsContext Δ x m) (partsContext Δ' x m)
  | none, _ => ⟨Loc.cons ρ, h.root x, Theory.ReadsIn.root_root x x⟩
  | some _, hroot => ⟨ρ, h, hroot rfl⟩

theorem Theory.ReadsIn.positionContext {ρ : Nat → Loc} {Δ Δ' : List Binder}
    (h : T.ReadsIn ρ Δ Δ') (x : Ty) (m : Option Path) (hroot : m.isSome → ReadsRoot ρ Δ Δ')
    (i : Nat) : ∃ ρ', T.ReadsIn ρ' (positionContext Δ x m i) (positionContext Δ' x m i) ∧
      ReadsRoot ρ' (positionContext Δ x m i) (positionContext Δ' x m i) := by
  obtain ⟨ρ', h', hr⟩ := h.partsContext x m hroot
  refine ⟨ρ', h'.positionAliases hr _ i, ?_⟩
  simp only [ReadsRoot, CclFormal.positionContext, rootRoot_positionAliases]
  exact hr

theorem StructurallyBelow.reread {Δ Δ' : List Binder} {m : Option Path} {x y : Ty}
    {ρ : Nat → Loc} (h : StructurallyBelow T Δ m x y) (hρ : T.ReadsIn ρ Δ Δ')
    (hroot : m.isSome → ReadsRoot ρ Δ Δ') : StructurallyBelow T Δ' m x y := by
  induction h generalizing Δ' ρ with
  | base b => exact .base b
  | chain ha hb => exact .chain ha hb
  | dataSource s => exact .dataSource s
  | txn => exact .txn
  | fnCompute hk hnd _ hwd _ hwc ihd ihc =>
      exact .fnCompute hk hnd (ihd hρ nofun) (hwd.reread hρ) (ihc (hρ.dom _) nofun)
        (hwc.reread (hρ.dom _))
  | fnData _ h1 _ h2 _ h3 ih1 ih2 ih3 =>
      exact .fnData (ih1 hρ nofun) (h1.reread hρ) (ih2 hρ nofun) (h2.reread hρ)
        (ih3 (hρ.dom _) nofun) (h3.reread (hρ.dom _))
  | @tuple Δ m x y a b hx hy hlen _ ih =>
      exact .tuple hx hy hlen fun i t0 t1 h0 h1 => by
        obtain ⟨ρ', h', hr⟩ := hρ.positionContext x m hroot i
        exact ih i t0 t1 h0 h1 h' fun _ => hr
  | @tupleOpen Δ m x y a b hx hy hlen _ ih =>
      exact .tupleOpen hx hy hlen fun i t0 t1 h0 h1 => by
        obtain ⟨ρ', h', hr⟩ := hρ.positionContext x m hroot i
        exact ih i t0 t1 h0 h1 h' fun _ => hr
  | @openTuple Δ m x y a b hx hy hlen _ ih =>
      exact .openTuple hx hy hlen fun i t0 t1 h0 h1 => by
        obtain ⟨ρ', h', hr⟩ := hρ.positionContext x m hroot i
        exact ih i t0 t1 h0 h1 h' fun _ => hr
  | @record Δ m x y a b hx hy hsome _ ih =>
      exact .record hx hy hsome fun n t0 t1 hm hl => by
        obtain ⟨ρ', h', hr⟩ := hρ.partsContext x m hroot
        exact ih n t0 t1 hm hl h' fun _ => hr
  | variant hsome _ hw ih =>
      exact .variant hsome (fun k t0 t1 hm hl => ih k t0 t1 hm hl hρ nofun)
        fun k t0 t1 hm hl => (hw k t0 t1 hm hl).reread hρ
  | refinedL hp _ ih => exact .refinedL hp (ih hρ hroot)
  | refinedR hp _ ih => exact .refinedR hp (ih hρ hroot)

theorem Subtyping.reread {Δ Δ' : List Binder} {x y : Ty} {ρ : Nat → Loc}
    (h : Subtyping T Δ x y) (hρ : T.ReadsIn ρ Δ Δ') : Subtyping T Δ' x y :=
  ⟨h.1.reread hρ nofun, h.2.reread hρ⟩

/-- A relation with no context holds in any. -/
theorem StructurallyBelow.of_nil {Δ : List Binder} {x y : Ty}
    (h : StructurallyBelow T [] none x y) : StructurallyBelow T Δ none x y :=
  h.reread (Theory.ReadsIn.nil Δ) nofun

/-- A relation with no context holds in any. -/
theorem Subtyping.of_nil {Δ : List Binder} {x y : Ty} (h : Subtyping T [] x y) :
    Subtyping T Δ x y :=
  h.reread (Theory.ReadsIn.nil Δ)

/-- A relation judged with one function binder holds with that binder in any context. -/
theorem Subtyping.of_dom {Δ : List Binder} {d x y : Ty} (h : Subtyping T [.dom d] x y) :
    Subtyping T (.dom d :: Δ) x y :=
  h.reread ((Theory.ReadsIn.nil Δ).dom d)

end CclFormal
