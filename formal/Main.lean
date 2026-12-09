import CclFormal

/-!
# The differential oracle

Reads JSONL from stdin — one case object per line, tagged by `"op"` — and answers one verdict line
per case, or `error: …` when a line does not decode. An empty line (or EOF) terminates.

- `"sub"`: `true` / `false`, the model's `subtypeCheck` on a concrete type pair.
- `"merge"`: `ok`, or `mismatch: <CompactTy>` carrying the model's own merged bound.
- `"foldMerge"`: the same, for a step of a compaction fold.
- `"mergeKind"`: the same, for a Σ binder's kind.
- `"admits"`: `ok`, or `mismatch: <Bool>` carrying the model's own verdict.
- `"coalesce"`: `ok`, or `mismatch: <outcome>` carrying the model's own.

The Rust half lives in `tests/differential_oracle.rs`, which generates the cases, computes the
solver's answer, and diffs it against this oracle.
-/

open CclFormal

/-- The answers the Rust's `SkipSmtScope` gives: every question a refinement demand puts to the
theory is refused, so a demand the deficit leaves unsupplied, or a range demand, is a mismatch.
The Rust half runs the subtyping and membership differentials under that scope, so the model asks
the same. -/
def skipSmtAsk : Ask := fun _ _ _ _ => false

/-- `{"op":"sub","lhs":<Ty>,"rhs":<Ty>}` — the concrete subtype verdict. -/
def subVerdict (j : Lean.Json) : Except String String := do
  let lhs ← Ty.fromJson? (← j.getObjVal? "lhs")
  let rhs ← Ty.fromJson? (← j.getObjVal? "rhs")
  pure (toString (subtypeCheck skipSmtAsk [] lhs rhs))

/-- Whether two positions' refinement slots agree at every position, as `refinementsEquiv` compares
them. `equiv` leaves the slot uncompared where an atom of the `Int` chain meets other content
(`chainBesideOther`), because coalesce refuses that position whatever the slot holds; the Rust's merge
computes the slot there all the same, so the oracle compares it. The positions are paired as `equiv`
pairs them, which the oracle checks beside this. -/
partial def slotsAgree : CompactTy → CompactTy → Bool
  | t@(.mk _ r1 v1 f1 c1 _), .mk _ r2 v2 f2 c2 _ =>
    let keyed : Option (List (FieldKey × CompactTy)) → Option (List (FieldKey × CompactTy)) → Bool
      | some m1, some m2 => m1.all fun (k, v) =>
          match m2.lookup k with
          | some w => slotsAgree v w
          | none => true
      | _, _ => true
    refinementsEquiv t.chainRank.isSome c1 c2 && keyed (r1.map (·.1)) (r2.map (·.1)) &&
      keyed v1 v2 &&
      match f1, f2 with
      | some (_, t1), some (_, t2) =>
        -- Every two operands `equiv` pairs (`covers`).
        t1.leaves.all fun x => t2.leaves.all fun y =>
          !(CompactTy.equiv x.1 y.1 && CompactTy.equiv x.2 y.2) ||
            (slotsAgree x.1 y.1 && slotsAgree x.2 y.2)
      | _, _ => true

/-- Whether the Rust's merged bound in a `"merge"` or `"foldMerge"` case is the model's, judged by
`agree`. -/
def mergeVerdictBy (agree : CompactTy → CompactTy → Bool) (j : Lean.Json) :
    Except String String := do
  let pol ← Lean.fromJson? (← j.getObjVal? "pol")
  let lhs ← CompactTy.fromJson? (← j.getObjVal? "lhs")
  let rhs ← CompactTy.fromJson? (← j.getObjVal? "rhs")
  let got ← CompactTy.fromJson? (← j.getObjVal? "got")
  let want := CompactTy.merge pol lhs rhs
  pure (if agree want got then "ok" else s!"mismatch: {(CompactTy.toJson want).compress}")

/-- `{"op":"merge","pol":<Bool>,"lhs":<CompactTy>,"rhs":<CompactTy>,"got":<CompactTy>}` —
whether the
Rust's merged bound is the model's, judged by `equiv`, the equality every theorem in
`CclFormal/Merge.lean` is stated up to, and by `slotsAgree` at the positions `equiv` leaves a slot
uncompared. A mismatch answers with the model's own
result so the diff is in the failure message rather than in a second run. -/
def mergeVerdict (j : Lean.Json) : Except String String :=
  mergeVerdictBy (fun want got => CompactTy.equiv want got && slotsAgree want got) j

/-- `{"op":"foldMerge",…}`, with the fields of `"merge"` — one step of a compaction fold, judged
by `equiv` alone. The fold's merges leave their joins pending, and the fold builds each join from
every bound it merged (`PendingJoin::mint`); the Rust sends the step's operands and result with
their joins built. `merge_assoc` states the model's merge associative up to `equiv`, which leaves
the slot uncompared where an atom of the `Int` chain meets other content. There the model's slot
depends on the order of the merges, the position `mergeSlot_assoc` excludes, so `slotsAgree` has
no fold order to compare the fold's slot with. -/
def foldMergeVerdict (j : Lean.Json) : Except String String :=
  mergeVerdictBy CompactTy.equiv j

/-- `{"op":"mergeKind","pol":<Bool>,"lhs":<CompactTypeKind>,"rhs":<CompactTypeKind>,
"got":<CompactTypeKind>}` — whether the Rust's merged kind is the model's, judged by
`equivTypeKind`, the equality every law in `CclFormal/TypeKindMerge.lean` is stated up to.

This is the operation nothing else compares. The polar merge oracle cannot reach it: the
model's `CompactTy` has no Σ binder slot, so `cty_json` refuses a bound carrying binders and
every case that would exercise a kind is filtered out before the wire. -/
def mergeKindVerdict (j : Lean.Json) : Except String String := do
  let pol ← Lean.fromJson? (← j.getObjVal? "pol")
  let lhs ← CompactTypeKind.fromJson? (← j.getObjVal? "lhs")
  let rhs ← CompactTypeKind.fromJson? (← j.getObjVal? "rhs")
  let got ← CompactTypeKind.fromJson? (← j.getObjVal? "got")
  let want := CompactTypeKind.mergeTypeKind pol lhs rhs
  pure (if CompactTypeKind.equivTypeKind want got then "ok"
        else s!"mismatch: {(CompactTypeKind.toJson want).compress}")

/-- `{"op":"admits","kind":<TypeKind>,"ty":<Ty>,"got":<Bool>}` — whether the solver's
membership verdict at materialization is the model's. `admitsCheck_iff_admits` proves the model's
verdict is `Admits`, so a disagreement here is a program refused or an error missed. -/
def admitsVerdict (j : Lean.Json) : Except String String := do
  let kind ← TypeKind.fromJson? (← j.getObjVal? "kind")
  let ty ← Ty.fromJson? (← j.getObjVal? "ty")
  let got : Bool ← Lean.fromJson? (← j.getObjVal? "got")
  let want := admitsCheck skipSmtAsk kind ty
  pure (if want == got then "ok" else s!"mismatch: {want}")

/-- `{"op":"coalesce","pol":<Bool>,"ct":<CompactTy>,"got":<outcome>}` — whether the
solver's materialization of a bound is the model's. The outcome is `{"k":"ok","ty":<Ty>}`,
`{"k":"unresolved"}` for a position that materialized to a fresh inference variable, or
`{"k":"err","kind":<CoalesceError>}`. A mismatch
answers with the model's own outcome. -/
def coalesceVerdict (j : Lean.Json) : Except String String := do
  let pol ← Lean.fromJson? (← j.getObjVal? "pol")
  let ct ← CompactTy.fromJson? (← j.getObjVal? "ct")
  let g ← j.getObjVal? "got"
  let got : CompactTy.CoalesceOutcome ← match ← (← g.getObjVal? "k").getStr? with
    | "ok" => .ok <$> Ty.fromJson? (← g.getObjVal? "ty")
    | "unresolved" => pure .unresolved
    | "err" => .err <$> (← g.getObjVal? "kind").getStr?
    | k => throw s!"unknown coalesce outcome: {k}"
  let want := CompactTy.coalesce pol ct
  if CompactTy.coalesceAgrees want got then
    pure "ok"
  else
    pure <| "mismatch: " ++
      (match want with
       | .ok none => "unresolved"
       | .ok (some t) => (Ty.toJson t).compress
       | .error e => s!"error {repr e}")

def verdict (line : String) : String :=
  match Lean.Json.parse line with
  | .error e => s!"error: parse: {e}"
  | .ok j =>
      let checked : Except String String := do
        match ← (← j.getObjVal? "op").getStr? with
        | "sub" => subVerdict j
        | "merge" => mergeVerdict j
        | "foldMerge" => foldMergeVerdict j
        | "mergeKind" => mergeKindVerdict j
        | "admits" => admitsVerdict j
        | "coalesce" => coalesceVerdict j
        | op => throw s!"unknown op: {op}"
      match checked with
      | .error e => s!"error: decode: {e}"
      | .ok answer => answer

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  while true do
    let raw ← stdin.getLine
    let line := raw.trimAscii.toString
    if line.isEmpty then
      break
    stdout.putStrLn (verdict line)
    stdout.flush
