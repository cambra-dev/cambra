import CclFormal.TypeKind

/-!
# The kind premise is the elementwise reading, and that is what fixes its direction

A Σ over a candidate list denotes the collections whose domain is one of those candidates:
`Σ (σ : [𝐷₀, 𝐷₁]). σ ⤇ 𝑉` is `𝐷₀ ⤇ 𝑉` or `𝐷₁ ⤇ 𝑉`, not knowing which. So one Σ lies below
another exactly when **each** of the lower one's candidates, taken as a domain, gives a data
function below the upper Σ at some candidate of its own — and because a data domain is
invariant, "some candidate of its own" is that same domain, hence membership.

[`sigma_below_iff_elementwise`] proves that equivalence. It is what fixes the premise's
direction: containment is asked `ContainedIn K₀ K₁` — **unswapped**, unlike the domain
premise beside it — because the candidates of the *lower* Σ are the ones that must be
accounted for. [`swapped_premise_is_unsound`] exhibits a pair the swapped premise admits and
the elementwise reading rejects, so the two readings are not interchangeable.

Transitivity does **not** decide this: the reverse of a transitive relation is transitive, so
both directions compose. Only the reading of what a Σ denotes tells them apart.
-/

namespace CclFormal

variable {T : Theory}

/-- One candidate of a Σ, as the data function it stands for: the collection over that
domain. The Pi binder is `none` — a Σ's witness is not a Pi binder, and nothing here reads
one. -/
def collectionOver (d v : Ty) : Ty := .fn none .data d v

/-- The Σ rule's two premises, over a candidate list, in the context `Δ`: the
kind premise (unswapped) and the element premise, which relates the elements under the collection's
key binder at each candidate of the lower Σ. Stated for `candidates` because that is the kind whose
members are named, and the elementwise reading quantifies over members. -/
def SigmaBelow (T : Theory) (Δ : List Binder) (ds : List Ty) (v0 : Ty) (k1 : TypeKind) (v1 : Ty) :
    Prop :=
  ContainedIn T (.candidates ds) k1 ∧ ∀ d ∈ ds, Subtyping T (.dom d :: Δ) v0 v1

/-- **The premise is the elementwise reading.** Each candidate of the lower Σ is admitted by
the upper kind and its collection lies below the upper Σ's collection at that same domain. A data
function relates its elements under its key binder at its domain, so the element premise is the
collections' codomain edge at each candidate. -/
theorem sigma_below_iff_elementwise {Δ : List Binder} {ds : List Ty} {v0 v1 : Ty} {k1 : TypeKind}
    (hds : ∀ d ∈ ds, Ty.WellFormed d) :
    SigmaBelow T Δ ds v0 k1 v1 ↔
      (∀ d ∈ ds, Admits T k1 d) ∧
        ∀ d ∈ ds, Subtyping T Δ (collectionOver d v0) (collectionOver d v1) := by
  constructor
  · intro ⟨hc, hv⟩
    refine ⟨?_, fun d hd => .fnData (Subtyping.refl (Δ := Δ) d (hds d hd))
      (Subtyping.refl (Δ := Δ) d (hds d hd)) (hv d hd)⟩
    cases hc with
    | everyType => exact fun _ _ => .everyType
    | candidates hall => exact hall
  · intro ⟨hadm, hcoll⟩
    refine ⟨.candidates hadm, fun d hd => ?_⟩
    have h := (hcoll d hd).1
    simp only [collectionOver] at h
    cases h with
    | fnData _ _ _ _ hc hwc => exact ⟨hc, hwc⟩
    | fnCompute _ hnd _ _ _ _ => exact absurd ⟨rfl, rfl⟩ hnd
    | chain ha _ => simp [inIntChain] at ha
    | tuple hx => simp [Ty.peel] at hx
    | tupleOpen hx => simp [Ty.peel] at hx
    | openTuple hx => simp [Ty.peel] at hx
    | record hx => simp [Ty.peel] at hx

/-- **The swapped premise is not the same relation.** A Σ over one candidate sits below a Σ
over both, and not the other way round: the wider Σ has a candidate the narrower one cannot
account for. Asking containment of the *upper* kind in the lower would admit that pair, so
the direction is not a convention.

Concretely: `Σ (σ : [[0,1]]). σ ⤇ Int` is below `Σ (σ : [[0,1], [0,2]]). σ ⤇ Int`; the
converse fails because `[0,2]` is no member of `[[0,1]]`. -/
theorem swapped_premise_is_unsound :
    ContainedIn T (.candidates [.uintRange 1]) (.candidates [.uintRange 1, .uintRange 2])
    ∧ ¬ ContainedIn T (.candidates [.uintRange 1, .uintRange 2]) (.candidates [.uintRange 1]) := by
  refine ⟨.candidates fun d hd => ?_, ?_⟩
  · simp only [List.mem_singleton] at hd
    exact .candidates (by simp [hd])
  · intro h
    cases h with
    | candidates hall =>
        have h2 := hall (.uintRange 2) (by simp)
        cases h2 with
        | candidates hmem => simp at hmem

/-- Σ edges compose, which is [`ContainedIn.trans`] on the kind premise and subtyping's own
transitivity on the element premise, at each candidate the lower kind admits. Recorded because a
chain of consumers is the shape every conditional collection reaches: an arm below a join below a
consumer. -/
theorem SigmaBelow.trans {Δ : List Binder} {ds : List Ty} {v0 v1 v2 : Ty} {k1 k2 : TypeKind}
    (h1 : SigmaBelow T Δ ds v0 k1 v1)
    (h2 : ContainedIn T k1 k2 ∧ ∀ d, Admits T k1 d → Subtyping T (.dom d :: Δ) v1 v2) :
    SigmaBelow T Δ ds v0 k2 v2 := by
  refine ⟨ContainedIn.trans h1.1 h2.1, fun d hd => subtyping_trans (h1.2 d hd) (h2.2 d ?_)⟩
  cases h1.1 with
  | everyType => exact .everyType
  | candidates hall => exact hall d hd

end CclFormal
