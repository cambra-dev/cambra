import CclFormal

/-!
# The differential oracle

Reads JSONL from stdin — one case object per line, tagged by `"op"` — and answers one verdict line
per case, or `error: …` when a line does not decode. An empty line (or EOF) terminates.

- `"sub"`: `true` / `false`, the model's `subtypeCheck` on a concrete type pair.
- `"merge"`: `ok`, or `mismatch: <CompactTy>` carrying the model's own merged bound.
- `"mergeKind"`: `ok` or a witness whose membership differs from the union or intersection.
- `"admits"`: `ok`, or `mismatch: <Bool>` carrying the model's own verdict.
- `"coalesce"`: `ok`, or `mismatch: <outcome>` carrying the model's own.

The Rust half lives in `tests/differential_oracle.rs`, which generates the cases, computes the
solver's answer, and diffs it against this oracle.
-/

open CclFormal

/-- `{"op":"sub","lhs":<Ty>,"rhs":<Ty>}` — the concrete subtype verdict. -/
def subVerdict (j : Lean.Json) : Except String String := do
  let lhs ← Ty.fromJson? (← j.getObjVal? "lhs")
  let rhs ← Ty.fromJson? (← j.getObjVal? "rhs")
  pure (toString (subtypeCheck lhs rhs))

/-- `{"op":"merge","pol":<Bool>,"lhs":<CompactTy>,"rhs":<CompactTy>,"got":<CompactTy>}` —
whether the
Rust's merged bound is the model's, judged by `equiv`, the equality every theorem in
`CclFormal/Merge.lean` is stated up to. A mismatch answers with the model's own
result so the diff is in the failure message rather than in a second run. -/
def mergeVerdict (j : Lean.Json) : Except String String := do
  let pol ← Lean.fromJson? (← j.getObjVal? "pol")
  let lhs ← CompactTy.fromJson? (← j.getObjVal? "lhs")
  let rhs ← CompactTy.fromJson? (← j.getObjVal? "rhs")
  let got ← CompactTy.fromJson? (← j.getObjVal? "got")
  let want := CompactTy.merge pol lhs rhs
  pure (if CompactTy.equiv want got then "ok" else s!"mismatch: {(CompactTy.toJson want).compress}")

/-- Check the materialized result at each probe against the semantic union or intersection. -/
def mergeKindVerdict (j : Lean.Json) : Except String String := do
  let pol : Bool ← Lean.fromJson? (← j.getObjVal? "pol")
  let lhs ← TypeKind.fromJson? (← j.getObjVal? "lhs")
  let rhs ← TypeKind.fromJson? (← j.getObjVal? "rhs")
  let got ← TypeKind.fromJson? (← j.getObjVal? "got")
  let probes ← (← (← j.getObjVal? "probes").getArr?).toList.mapM Ty.fromJson?
  let want := if pol then TypeKind.union lhs rhs else TypeKind.intersection lhs rhs
  match probes.find? (fun t => admitsCheck want t != admitsCheck got t) with
  | none => pure "ok"
  | some t => pure s!"mismatch: probe {(Ty.toJson t).compress} expects {admitsCheck want t}"

def finiteKindVerdict (j : Lean.Json) : Except String String := do
  let sub ← TypeKind.fromJson? (← j.getObjVal? "sub")
  let sup ← TypeKind.fromJson? (← j.getObjVal? "sup")
  let some cover := sub.finiteCover | throw "source kind needs a finite cover"
  let contained := sub.finiteContainment sup cover
  let comparison := sub.finiteComparisonType cover
  let gotContained : Bool ← Lean.fromJson? (← j.getObjVal? "contained")
  let gotComparison ← match ← j.getObjVal? "comparisonType" with
    | .null => pure none
    | ty => some <$> Ty.fromJson? ty
  if gotContained == contained && gotComparison == comparison then
    pure "ok"
  else
    pure s!"mismatch: containment {contained}, comparison type {repr comparison}"

def rangeKindVerdict (j : Lean.Json) : Except String String := do
  let source ← TypeKind.fromJson? (← j.getObjVal? "sub")
  let target ← TypeKind.fromJson? (← j.getObjVal? "sup")
  let some a := source.rangeTest | throw "source kind has no range test"
  let some b := target.rangeTest | throw "target kind has no range test"
  let got : Bool ← Lean.fromJson? (← j.getObjVal? "contained")
  let want := a.containedIn b
  pure (if want == got then "ok" else s!"mismatch: containment {want}")

/-- `{"op":"boundKind","sub":<TypeKind>,"sup":<TypeKind>,"probes":[<Ty>]}`: a containment the
solver accepted for a source with no finite cover and no range test. Every probe the source admits,
the target admits. -/
def boundKindVerdict (j : Lean.Json) : Except String String := do
  let sub ← TypeKind.fromJson? (← j.getObjVal? "sub")
  let sup ← TypeKind.fromJson? (← j.getObjVal? "sup")
  let probes ← (← (← j.getObjVal? "probes").getArr?).toList.mapM Ty.fromJson?
  match probes.find? (fun t => admitsCheck sub t && !admitsCheck sup t) with
  | none => pure "ok"
  | some t => pure s!"mismatch: the source admits probe {(Ty.toJson t).compress} and the target does not"

def witnessComparisonVerdict (j : Lean.Json) : Except String String := do
  let lhs ← WitnessType.fromJson? (← j.getObjVal? "lhs")
  let rhs ← WitnessType.fromJson? (← j.getObjVal? "rhs")
  let got : Bool ← Lean.fromJson? (← j.getObjVal? "equal")
  let want := witnessComparison [] [] lhs rhs
  pure (if want == got then "ok" else s!"mismatch: equality {want}")

/-- `{"op":"admits","kind":<TypeKind>,"ty":<Ty>,"got":<Bool>}` — whether the solver's
membership verdict at materialization is the model's. `admitsCheck_iff_admits` proves the model's
verdict is `Admits`, so a disagreement here is a program refused or an error missed. -/
def admitsVerdict (j : Lean.Json) : Except String String := do
  let json ← j.getObjVal? "kind"
  let ty ← Ty.fromJson? (← j.getObjVal? "ty")
  let got : Bool ← Lean.fromJson? (← j.getObjVal? "got")
  let kind ← TypeKind.fromJson? json
  let want := admitsCheck kind ty
  pure (if want == got then "ok" else s!"mismatch: {want}")

def scopedAdmitsVerdict (j : Lean.Json) : Except String String := do
  let ⟨depth, scope⟩ ← ClassifierScope.fromJson? (← j.getObjVal? "scope")
  let ty ← ScopedTy.fromJson? depth (← j.getObjVal? "ty")
  let kind ← TypeKind.decodeWith (ScopedTy.fromJson? depth) (← j.getObjVal? "kind")
  let got : Bool ← Lean.fromJson? (← j.getObjVal? "got")
  let some want := scope.finiteAdmission ty kind | throw "scope needs a finite cover"
  pure (if want == got then "ok" else s!"mismatch: {want}")

private def sameDeclarations : ClassifierScope depth → ClassifierScope depth → Bool
  | .empty, .empty => true
  | .extend a k, .extend b l => decide (k = l) && sameDeclarations a b

def scopedSchemeVerdict (j : Lean.Json) : Except String String := do
  let ⟨depth, original⟩ ← ClassifierScope.fromJson? (← j.getObjVal? "scope")
  let body ← ScopedTy.fromJson? depth (← j.getObjVal? "body")
  let ⟨count, expectedScope, expectedBody⟩ ←
    match ← j.getObjVal? "arguments" with
    | .null => do
        let ⟨count, selection⟩ := original.selectDependencies body.references
        let some kept := selection.projectScope original | throw "cannot project classifiers"
        let some projected := selection.projectTy body | throw "cannot project body"
        pure (⟨count, kept, projected⟩ : (n : Nat) × ClassifierScope n × ScopedTy n)
    | json => do
        let ⟨count, args⟩ ← SchemeArguments.fromReversedJson original (← json.getArr?).toList.reverse
        pure ⟨count, args.remaining original, body.substitute args.substitution⟩
  let ⟨gotCount, gotScope⟩ ← ClassifierScope.fromJson? (← j.getObjVal? "remaining")
  let gotBody ← ScopedTy.fromJson? gotCount (← j.getObjVal? "result")
  if h : gotCount = count then
    if sameDeclarations (h ▸ gotScope) expectedScope && decide ((h ▸ gotBody) = expectedBody) then
      pure "ok"
    else
      pure s!"mismatch: expected body {repr expectedBody} and its dependent classifiers"
  else
    pure s!"mismatch: expected {count} remaining classifiers, got {gotCount}"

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
        | "mergeKind" => mergeKindVerdict j
        | "admits" => admitsVerdict j
        | "scopedAdmits" => scopedAdmitsVerdict j
        | "scopedScheme" => scopedSchemeVerdict j
        | "finiteKind" => finiteKindVerdict j
        | "rangeKind" => rangeKindVerdict j
        | "boundKind" => boundKindVerdict j
        | "witnessEq" => witnessComparisonVerdict j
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
