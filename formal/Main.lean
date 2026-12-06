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

A `"sub"` or `"admits"` case carries the entailment questions the Rust's run asked the SMT
solver, each with the context it was asked in and the answer (`"asked"`), and the model's checker
asks its theory through them (`recordedAsk`). A verdict that turns on a question the solver was not asked answers
`error: unasked: …`.

Every case's answers join one table for the whole run (`RunTable`), since one solver gave them all.
Before its verdict, a case's answers are checked against what every theory's answers share
(`RunTable.check`):

- `error: refused-entailment: …`: the solver refused an entailment the free theory proves in the
  context the solver declares, which every theory entails there (`Theory.entails_of_freeAsk`). The
  solver declares the binders a question reads, and those their types read, each with its type's
  facts (`Asked.declaredContext`).
- `error: incoherent: …`: the solver proved one question and refused another that asks at most as
  much (`Asked.within`): in the same context, its type of the first's shape (`Ty.shape`) with
  every point one of the first's (`baseWithin`), its held set at least as strong and its demanded
  set at most as strong (`Theory.Entails.mono`).
- `error: refuted: …`: a point of the theory of evaluation in the question's context refutes an
  entailment the solver proved (`searchRefutation`, `refutes_entails`).

The Rust half lives in `tests/differential_oracle.rs`, which generates the cases, computes the
solver's answer, and diffs it against this oracle.
-/

open CclFormal

/-- Context entries compared by their parts. -/
def CclFormal.Binder.beq : Binder → Binder → Bool
  | .dom a, .dom b => a == b
  | .root a, .root b => a == b
  | .alias σ, .alias τ => σ == τ
  | _, _ => false

instance : BEq Binder := ⟨Binder.beq⟩

/-- One entailment question the Rust's run put to the SMT solver, and its answer
(`EntailmentAsked`): whether `held` entails `demanded` at every value of `base` in the context
`ctx`, the binders the edge is judged under, innermost first. -/
structure Asked where
  ctx : List Binder
  base : Ty
  held : List Predicate
  demanded : List Predicate
  proven : Bool
deriving BEq

/-- `{"ctx":[<Binder>],"base":<Ty>,"held":[<Predicate>],"demanded":[<Predicate>],"proven":<Bool>}`.
-/
def Asked.fromJson? (j : Lean.Json) : Except String Asked := do
  let preds (key : String) : Except String (List Predicate) := do
    (← (← j.getObjVal? key).getArr?).toList.mapM Predicate.fromJson?
  pure {
    ctx := ← (← (← j.getObjVal? "ctx").getArr?).toList.mapM Binder.fromJson?
    base := ← Ty.fromJson? (← j.getObjVal? "base")
    held := ← preds "held"
    demanded := ← preds "demanded"
    proven := ← Lean.fromJson? (← j.getObjVal? "proven") }

def Asked.toJson (e : Asked) : Lean.Json :=
  let preds (ps : List Predicate) := Lean.Json.arr (ps.map Predicate.toJson).toArray
  Lean.Json.mkObj [("ctx", Lean.Json.arr (e.ctx.map Binder.toJson).toArray),
    ("base", Ty.toJson e.base), ("held", preds e.held),
    ("demanded", preds e.demanded), ("proven", Lean.toJson e.proven)]

/-- A case's `"asked"` table. -/
def askedTable (j : Lean.Json) : Except String (List Asked) := do
  (← (← j.getObjVal? "asked").getArr?).toList.mapM Asked.fromJson?

/-- Two refinement lists holding the same predicates. -/
def sameSet (a b : List Predicate) : Bool :=
  a.all (b.contains ·) && b.all (a.contains ·)

mutual

/-- `t` with every refinement layer removed, its components' included. An entailment question
reads its type only through the leaves (`Theory.Entails`), which no refinement layer changes, so a
question is matched by its type erased. -/
def CclFormal.Ty.erase : Ty → Ty
  | .refined b _ => Ty.erase b
  | .tuple ts => .tuple (Ty.eraseSeq ts)
  | .openTuple ts => .openTuple (Ty.eraseSeq ts)
  | .record fs => .record (Ty.eraseFields fs)
  | .variant ts => .variant (Ty.eraseTags ts)
  | .fn n k d c => .fn n k (Ty.erase d) (Ty.erase c)
  | .base b => .base b
  | .uintRange n => .uintRange n
  | .dataSource s => .dataSource s
  | .txn => .txn

def CclFormal.Ty.eraseSeq : List Ty → List Ty
  | [] => []
  | t :: ts => Ty.erase t :: Ty.eraseSeq ts

def CclFormal.Ty.eraseFields : List (String × Ty) → List (String × Ty)
  | [] => []
  | (n, t) :: fs => (n, Ty.erase t) :: Ty.eraseFields fs

def CclFormal.Ty.eraseTags : List (FieldKey × Ty) → List (FieldKey × Ty)
  | [] => []
  | (k, t) :: ts => (k, Ty.erase t) :: Ty.eraseTags ts

end

mutual

/-- `t` erased (`Ty.erase`), with each range read as `Int`: what of a type the solver's reading of
its values depends on beyond the leaves a theory reads. -/
def CclFormal.Ty.shape : Ty → Ty
  | .refined b _ => Ty.shape b
  | .uintRange _ => .base .int
  | .tuple ts => .tuple (Ty.shapeSeq ts)
  | .openTuple ts => .openTuple (Ty.shapeSeq ts)
  | .record fs => .record (Ty.shapeFields fs)
  | .variant ts => .variant (Ty.shapeTags ts)
  | .fn n k d c => .fn n k (Ty.shape d) (Ty.shape c)
  | .base b => .base b
  | .dataSource s => .dataSource s
  | .txn => .txn

def CclFormal.Ty.shapeSeq : List Ty → List Ty
  | [] => []
  | t :: ts => Ty.shape t :: Ty.shapeSeq ts

def CclFormal.Ty.shapeFields : List (String × Ty) → List (String × Ty)
  | [] => []
  | (n, t) :: fs => (n, Ty.shape t) :: Ty.shapeFields fs

def CclFormal.Ty.shapeTags : List (FieldKey × Ty) → List (FieldKey × Ty)
  | [] => []
  | (k, t) :: ts => (k, Ty.shape t) :: Ty.shapeTags ts

end

/-- The theory the two runs share: a question the Rust asked takes the solver's answer, read in its
context, by its type erased and its two sets as sets, and any other question takes `unasked`. -/
def recordedAsk (table : List Asked) (unasked : Bool) : Ask := fun Δ t H D =>
  match table.find? (fun e => e.ctx == Δ && e.base.erase == t.erase && sameSet e.held H &&
      sameSet e.demanded D) with
  | some e => e.proven
  | none => unasked

/-- A verdict under the recorded answers. A question the Rust did not ask has no answer to take,
so the verdict is computed with each answer for it, and `none` where it turns on that answer: the
model has asked its theory something the solver was never asked. -/
def underRecorded {α : Type} [BEq α] (table : List Asked) (verdict : Ask → α) : Option α :=
  let refused := verdict (recordedAsk table false)
  if refused == verdict (recordedAsk table true) then some refused else none

/-- The answer for a verdict that turns on a question the solver was not asked. -/
def unasked : String :=
  "error: unasked: the verdict turns on an entailment question the solver was not asked"

/-! ## The run's table -/

/-- Whether the question `q` asks at most what `p` asks: in the same context, every point of `q`'s
type is one of `p`'s in every theory (`baseWithin`), its held set is at least as strong and its
demanded set at most as strong. Every theory that entails `p` entails `q` (`Theory.Entails.mono`).

The two types also share one shape (`Ty.shape`), differing only in the leaves of the `Int` chain.
A theory reads a type only through the leaves it reads (`Theory.inBase`), so every point is in
`()` and in `String` alike, and `baseWithin String ()` holds. The solver reads a value by its
type: `()` has one value, so `__elem == y` holds there with `y` typed beside `__elem`, and no
`String` is that value. Within one shape the two readings agree: a value of `q`'s type is one of
`p`'s wherever `baseWithin` holds. -/
def Asked.within (q p : Asked) : Bool :=
  q.ctx == p.ctx && q.base.shape == p.base.shape && baseWithin q.base p.base &&
    propEntails q.held p.held && propEntails p.demanded q.demanded

/-- The binder references a predicate holds, a cast's target refinements' among them. -/
partial def CclFormal.Predicate.piBounds : Predicate → List Nat
  | .piBound j => [j]
  | .unop _ a | .proj a _ | .lam a => a.piBounds
  | .binop _ a b | .app a b => a.piBounds ++ b.piBounds
  | .cast v rs => v.piBounds ++ rs.flatMap Predicate.piBounds
  | _ => []

/-- The entries of `Δ` holding the binders that `ps`, read in `Δ`, reference: a reference reads
the point's binder at its location (`ctxLoc`), and the point's binders are the context's function
binders and roots, innermost first. A reference past the context reads no entry. -/
def entriesRead (Δ : List Binder) (ps : List Predicate) : List Nat :=
  let holders := (List.range Δ.length).filter fun i =>
    match (Δ[i]? : Option Binder) with
    | some (.alias _) => false
    | _ => true
  (ps.flatMap Predicate.piBounds).filterMap fun j => holders[(ctxLoc Δ j).1 - 1]?

/-- The entries of `Δ` a question over `ps` declares, as the solver declares a binder only where
it reads one (`ScopeEnv`, `src/ccl/infer/solver/smt.rs`): those `ps` reference, and those the
refinements of a declared entry's type reference in the entries outside it. -/
def declaredEntries (Δ : List Binder) (ps : List Predicate) : List Nat :=
  let step (read : List Nat) : List Nat :=
    (read ++ read.flatMap fun i =>
      match (Δ[i]? : Option Binder) with
      | some (.dom t) | some (.root t) =>
          (entriesRead (Δ.drop (i + 1)) (t.liftedRefinements [])).map (· + i + 1)
      | _ => []).eraseDups
  (List.range Δ.length).foldl (fun read _ => step read) (entriesRead Δ ps)

/-- The question's context as the solver declares it (`declaredEntries`): every entry it does not
declare holds a value of its type's shape (`Ty.shape`), with no fact stated of it. -/
def Asked.declaredContext (e : Asked) : List Binder :=
  let declared := declaredEntries e.ctx (e.held ++ e.demanded)
  e.ctx.mapIdx fun i b =>
    if declared.contains i then b
    else match b with
      | .dom d => .dom d.shape
      | .root x => .root x.shape
      | .alias σ => .alias σ

/-- A candidate point, written for a failure message. -/
def Candidate.describe (c : Candidate) : String :=
  let locs := c.1.map fun (l, v) =>
    s!"{(Predicate.toJson (Predicate.atLoc l)).compress} := {repr v}"
  let names := c.2.map fun (x, v) => s!"{x} := {repr v}"
  ", ".intercalate (locs ++ names)

/-- The solver's answers a run has recorded, each once. -/
structure RunTable where
  proven : Array Asked := #[]
  refused : Array Asked := #[]

/-- Record one answer, or the first fact every theory's answers share that it breaks. -/
def RunTable.add (t : RunTable) (e : Asked) : Except String RunTable := do
  if (if e.proven then t.proven else t.refused).contains e then
    return t
  let shown := e.toJson.compress
  if e.proven then
    if let some c := searchRefutation e.ctx e.base e.held e.demanded then
      throw s!"refuted: the solver proved {shown}, and it fails at {Candidate.describe c}"
    if let some q := t.refused.find? (·.within e) then
      throw s!"incoherent: the solver proved {shown} and refused {q.toJson.compress}, which asks \
        at most as much"
    return { t with proven := t.proven.push e }
  else
    if freeAsk e.declaredContext e.base e.held e.demanded then
      throw s!"refused-entailment: the solver refused {shown}, which holds in every theory with \
        the binders it reads"
    if let some p := t.proven.find? e.within then
      throw s!"incoherent: the solver refused {shown} and proved {p.toJson.compress}, which asks \
        at least as much"
    return { t with refused := t.refused.push e }

/-- Record a case's answers in order (`RunTable.add`). -/
def RunTable.check (t : RunTable) (table : List Asked) : Except String RunTable :=
  table.foldlM RunTable.add t

/-- Check a case's `"asked"` table into the run's, then answer the case from its own table. A
broken fact answers `error: <fact>: …` in place of the verdict. -/
def withTable (t : RunTable) (j : Lean.Json) (answer : List Asked → Except String String) :
    Except String (String × RunTable) := do
  let table ← askedTable j
  match t.check table with
  | .error broken => pure (s!"error: {broken}", t)
  | .ok t' => pure (← answer table, t')

/-! ## The verdicts -/

/-- `{"op":"sub","lhs":<Ty>,"rhs":<Ty>,"asked":[<Asked>]}` — the concrete subtype verdict, the
model asking its theory exactly where the Rust asked its solver. -/
def subVerdict (j : Lean.Json) (table : List Asked) : Except String String := do
  let lhs ← Ty.fromJson? (← j.getObjVal? "lhs")
  let rhs ← Ty.fromJson? (← j.getObjVal? "rhs")
  pure ((toString <$> underRecorded table (subtypeCheck · [] lhs rhs)).getD unasked)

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

/-- `{"op":"admits","kind":<TypeKind>,"ty":<Ty>,"got":<Bool>,"asked":[<Asked>]}` — whether the
solver's membership verdict at materialization is the model's. `admitsCheck_iff_admits` proves the model's
verdict is `Admits`, so a disagreement here is a program refused or an error missed. -/
def admitsVerdict (j : Lean.Json) (table : List Asked) : Except String String := do
  let kind ← TypeKind.fromJson? (← j.getObjVal? "kind")
  let ty ← Ty.fromJson? (← j.getObjVal? "ty")
  let got : Bool ← Lean.fromJson? (← j.getObjVal? "got")
  pure <| match underRecorded table (admitsCheck · kind ty) with
    | some want => if want == got then "ok" else s!"mismatch: {want}"
    | none => unasked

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

def verdict (t : RunTable) (line : String) : String × RunTable :=
  match Lean.Json.parse line with
  | .error e => (s!"error: parse: {e}", t)
  | .ok j =>
      let checked : Except String (String × RunTable) := do
        match ← (← j.getObjVal? "op").getStr? with
        | "sub" => withTable t j (subVerdict j)
        | "merge" => (·, t) <$> mergeVerdict j
        | "foldMerge" => (·, t) <$> foldMergeVerdict j
        | "mergeKind" => (·, t) <$> mergeKindVerdict j
        | "admits" => withTable t j (admitsVerdict j)
        | "coalesce" => (·, t) <$> coalesceVerdict j
        | op => throw s!"unknown op: {op}"
      match checked with
      | .error e => (s!"error: decode: {e}", t)
      | .ok answer => answer

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut table : RunTable := {}
  while true do
    let raw ← stdin.getLine
    let line := raw.trimAscii.toString
    if line.isEmpty then
      break
    let (answer, table') := verdict table line
    table := table'
    stdout.putStrLn answer
    stdout.flush
