import CclFormal.Ty
import CclFormal.Subtyping

/-!
# Terms, typing, and the small-step semantics (definitional core)

The pure-core term language, its values, capture-free substitution, the call-by-value small-step
relation, and the declarative typing judgment `HasTy Γ e T`. Progress/preservation and the two
corollaries (refinement soundness, case-binder preservation) live in `WellTypedTermsAreSafe.lean`.

## Adjudications (deviations-on-contact)

- **Terms are de Bruijn; types keep their named Pi binders.** The subtype
  relation never moves a binder, so names-with-renames mirrored the Rust one-to-one there. Reduction
  *duplicates and re-scopes* binders, where named representations buy α-conversion obligations and
  nothing else — and the Rust's term binders are uniquified (`uniquify`), so they are α-irrelevant
  identifiers, not semantic content. The typing oracle maps uniquified names to indices
  mechanically.
- **The non-dependent fragment first**: every refinement predicate is over
  the reserved `__elem` only (`Predicate.elemOnly`) — no predicate references an enclosing term
  binder. Types are therefore **closed under term substitution**, exactly the fragment the
  transitivity proof covers (`NoPi`); the dependent extension rides with the Pi-binder thread.
- **`cast` checks its refinements at runtime, and progress is stated modulo
  filtering.** In CCL a cast is the refinement introduction (lowering's filter); at runtime the
  corresponding `Restrict` *drops* elements. A scalar small-step mirrors that as: `cast` steps
  through when every refinement evaluates to `true` on the value and is **blocked** otherwise.
  "Well-typed terms don't get stuck" becomes "a well-typed term is a value, steps, or is
  filter-blocked at a cast" — and refinement soundness (`⊢ e : {T | p}` and `e ⇓ v` implies `p(v) =
  true`) holds because the cast is the only door a program writes, and a subtype edge adds a
  refinement only where the theory entails it, which a theory that reads values
  (`Theory.ValueReading`) makes true of the value.
- **The fragment is enforced *in the judgment*** (`Ty.TermFragment` premises on
  the rules that choose types freely: `lam`'s domain, `variant`'s tags, `sub`'s target), not assumed
  of the theorem statements. Hypothesizing it only at the boundary would not confine a derivation's
  *internal* types — `sub` can detour through arbitrary types — and two preservation counterexamples
  live on such detours; see `Ty.TermFragment`.
- **`refineV` — checked values inhabit the refinement.** `cast` is the only
  refinement *door* a program can write, but preservation forces a second, value-level introduction:
  `cast p v` (refinements holding) steps to `v`, and `v`'s refined typing must come from somewhere —
  `Subtyping` adds a refinement only where the theory entails it of every value of the base, which a
  refinement true of one value need not be. `refineV` says a refinement that *evaluates true on a
  value* types that value: the term-model face of literal-singleton typing (a refinement is a fact
  about a value). Runtime-checked (`refinementsHold`), value-only, so it is exactly the knowledge
  the `castV` step validates.
- **Typing is relative to a theory.** `HasTy Th` subsumes along `Subtyping Th`. Progress and
  preservation hold in every theory; refinement soundness holds in every theory with a reading of
  the values (`Theory.ValueReading`), whose point for a value holds an atom exactly when the atom
  evaluates to `true` on it. Evaluation reads `and` and `or` as Kleene's connectives, so a
  connective is decided by either side that decides it, and agrees with the propositional reading
  entailment uses (`Predicate.holds_eval`).

Left for later increments, recorded not dropped: `compose` (the point-free core — the source-shaped
lambda fragment is what the typing oracle checks first), records (keyed tuples; nothing new
algebraically), the dependent fragment, and wildcard `case` arms (needed before the case-binder
calibration lemma — the Rust's `case _:` payload-binder defect — can be *stated*).
-/

namespace CclFormal

/-- Term-level literals (the concrete fragment of `ccl::Lit`). -/
inductive Lit where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | unit
deriving Repr, DecidableEq

/-- The type of a literal. -/
def Lit.ty : Lit → Ty
  | .int _ => .base .int
  | .bool _ => .base .bool
  | .str _ => .base .string
  | .unit => .base .unit

/-- The primitive base of a literal. -/
def Lit.base : Lit → BaseTy
  | .int _ => .int
  | .bool _ => .bool
  | .str _ => .string
  | .unit => .unit

theorem Lit.ty_eq (l : Lit) : l.ty = .base l.base := by cases l <;> rfl

/-- The integer an integer literal holds; `none` for every other literal. -/
def Lit.intValue : Lit → Option Int
  | .int k => some k
  | _ => none

/-- The pure-core term language (de Bruijn indices; see the module docs).

`case` arms pair a variant tag with a body whose index 0 is the payload binder — the
scrutinee-derived bound the calibration lemma is about. `cast` carries the refinement set it
asserts; it is the only refinement introduction,
mirroring CCL (a filter's lowering). -/
inductive Term where
  | lit (l : Lit)
  | var (n : Nat)
  | lam (dom : Ty) (body : Term)
  | app (f a : Term)
  | letE (bound body : Term)
  | tuple (es : List Term)
  | proj (e : Term) (i : Nat)
  | variant (tag : FieldKey) (e : Term)
  | caseE (scrut : Term) (arms : List (FieldKey × Term))
  | cast (refinements : List Predicate) (e : Term)
deriving Repr

namespace Term

/-- Values: literals, lambdas, tuples of values, variants of values. -/
inductive IsVal : Term → Prop
  | lit (l : Lit) : IsVal (.lit l)
  | lam (dom : Ty) (body : Term) : IsVal (.lam dom body)
  | tuple {es : List Term} : (∀ e ∈ es, IsVal e) → IsVal (.tuple es)
  | variant {e : Term} (tag : FieldKey) : IsVal e → IsVal (.variant tag e)

/-- Shift free indices `≥ c` by one (the standard de Bruijn lift). -/
def shift (c : Nat) : Term → Term
  | .lit l => .lit l
  | .var n => if n < c then .var n else .var (n + 1)
  | .lam dom body => .lam dom (shift (c + 1) body)
  | .app f a => .app (shift c f) (shift c a)
  | .letE bound body => .letE (shift c bound) (shift (c + 1) body)
  | .tuple es => .tuple (es.attach.map fun ⟨e, _⟩ => shift c e)
  | .proj e i => .proj (shift c e) i
  | .variant tag e => .variant tag (shift c e)
  | .caseE scrut arms =>
      .caseE (shift c scrut) (arms.attach.map fun ⟨(tag, body), _⟩ => (tag, shift (c + 1) body))
  | .cast refinements e => .cast refinements (shift c e)
termination_by e => sizeOf e
decreasing_by all_goals
  first
  | (simp; omega)
  | (rename_i h _; have := List.sizeOf_lt_of_mem h; simp at this ⊢; omega)
  | (rename_i h; have := List.sizeOf_lt_of_mem h; simp at this ⊢; omega)

/-- Substitute `v` for index `k` (types are closed in this fragment, so no
type substitution exists to perform). -/
def subst (k : Nat) (v : Term) : Term → Term
  | .lit l => .lit l
  | .var n => if n = k then v else if n < k then .var n else .var (n - 1)
  | .lam dom body => .lam dom (subst (k + 1) (shift 0 v) body)
  | .app f a => .app (subst k v f) (subst k v a)
  | .letE bound body => .letE (subst k v bound) (subst (k + 1) (shift 0 v) body)
  | .tuple es => .tuple (es.attach.map fun ⟨e, _⟩ => subst k v e)
  | .proj e i => .proj (subst k v e) i
  | .variant tag e => .variant tag (subst k v e)
  | .caseE scrut arms =>
      .caseE (subst k v scrut)
        (arms.attach.map fun ⟨(tag, body), _⟩ => (tag, subst (k + 1) (shift 0 v) body))
  | .cast refinements e => .cast refinements (subst k v e)
termination_by e => sizeOf e
decreasing_by all_goals
  first
  | (simp; omega)
  | (rename_i h _; have := List.sizeOf_lt_of_mem h; simp at this ⊢; omega)
  | (rename_i h; have := List.sizeOf_lt_of_mem h; simp at this ⊢; omega)

end Term

/-! ## Values at paths -/

/-- A term's component at one field key: a tuple's position. A record field, a variant payload and
a literal have none here, as refinements read no path into a variant (`Ty.leaves`). -/
def Term.child : Term → FieldKey → Option Term
  | .tuple es, .idx i => es[i]?
  | _, _ => none

/-- A term's component at a path. -/
def Term.valueAt : Term → Path → Option Term
  | v, [] => some v
  | v, k :: π => (v.child k).bind fun c => c.valueAt π

/-- The literal at a path, where the term's component there is one. -/
def Term.litAt (v : Term) (π : Path) : Option Lit :=
  match v.valueAt π with
  | some (.lit l) => some l
  | _ => none

theorem Term.valueAt_append (π σ : Path) :
    (v : Term) → v.valueAt (π ++ σ) = (v.valueAt π).bind fun w => w.valueAt σ := by
  induction π with
  | nil => intro v; rfl
  | cons k π ih =>
      intro v
      simp only [List.cons_append, Term.valueAt]
      cases v.child k with
      | none => rfl
      | some c => exact ih c

theorem Term.litAt_append {v w : Term} {π : Path} (h : v.valueAt π = some w) (σ : Path) :
    v.litAt (π ++ σ) = w.litAt σ := by
  simp only [Term.litAt, Term.valueAt_append, h, Option.bind_some]

theorem Term.litAt_nil (v : Term) : v.litAt [] = match v with
    | .lit l => some l
    | _ => none := by
  cases v <;> rfl

theorem Term.eq_lit_of_litAt_nil {v : Term} {l : Lit} (h : v.litAt [] = some l) : v = .lit l := by
  rw [Term.litAt_nil] at h
  cases v <;> simp_all

/-- A value's components are values. -/
theorem Term.isVal_valueAt : (π : Path) → ∀ {v w : Term}, v.IsVal → v.valueAt π = some w → w.IsVal
  | [], _, _, hv, h => by
      simp only [Term.valueAt, Option.some.injEq] at h
      subst h
      exact hv
  | k :: π, v, w, hv, h => by
      simp only [Term.valueAt] at h
      cases hc : v.child k with
      | none => rw [hc] at h; simp at h
      | some c =>
          rw [hc, Option.bind_some] at h
          have hcv : c.IsVal := by
            cases v <;> cases k <;> simp [Term.child] at hc
            cases hv with | tuple hall => exact hall c (List.mem_of_getElem? hc)
          exact Term.isVal_valueAt π hcv h

/-! ## Predicate evaluation

A refinement predicate is a `Predicate` over the reserved element binder; its truth on a value is
what `cast` checks and what refinement soundness is about. Evaluation is partial — an op outside the
interpreted vocabulary, or a shape mismatch, yields `none` — mirroring that the wire emitter maps
only
a fixed `BinOpKind` vocabulary. -/

/-- The literal at a location of the values `vs`, where the value there is one: `vs[0]` is the
element, and `vs[𝑘 + 1]` is the value of the binder `piBound 𝑘`. -/
def Term.litIn (vs : List Term) (l : Loc) : Option Lit :=
  vs[l.1]?.bind fun v => v.litAt l.2

/-- Values for the free names a predicate mentions (`.var`). -/
abbrev Env := String → Option Lit

/-- Evaluate a predicate, reading the literal at each location in `read` and each free name in
`env`. Returns the literal result, or `none` where the fragment does not interpret. -/
def Predicate.evalRead (env : Env) (read : Loc → Option Lit) : Predicate → Option Lit
  | .elem => read (0, [])
  | .piBound k => read (k + 1, [])
  | .var x => env x
  | .litInt n => some (.int n)
  | .litBool b => some (.bool b)
  | .litStr s => some (.str s)
  | .litUnit => some .unit
  -- `not` is two-valued: it holds wherever its operand does not evaluate to `true`, as a theory
  -- reads it (`Theory.atom_not`).
  | .unop op a =>
      match op, Predicate.evalRead env read a with
      | "not", r => some (.bool !(r == some (.bool true)))
      | "neg", some (.int n) => some (.int (-n))
      | _, _ => none
  | .binop op a b =>
      match op, Predicate.evalRead env read a, Predicate.evalRead env read b with
      | "eq", some x, some y => some (.bool (x = y))
      | "ne", some x, some y => some (.bool (x ≠ y))
      | "lt", some (.int x), some (.int y) => some (.bool (x < y))
      | "le", some (.int x), some (.int y) => some (.bool (x ≤ y))
      | "gt", some (.int x), some (.int y) => some (.bool (x > y))
      | "ge", some (.int x), some (.int y) => some (.bool (x ≥ y))
      | "add", some (.int x), some (.int y) => some (.int (x + y))
      | "sub", some (.int x), some (.int y) => some (.int (x - y))
      | "mul", some (.int x), some (.int y) => some (.int (x * y))
      -- `and` and `or` are Kleene's: an operand that decides the result decides it whatever the
      -- other evaluates to, so evaluation agrees with the propositional reading the relation
      -- entails by (`Predicate.holds_evalRead`).
      | "and", some (.bool false), _ => some (.bool false)
      | "and", _, some (.bool false) => some (.bool false)
      | "and", some (.bool true), some (.bool true) => some (.bool true)
      | "or", some (.bool true), _ => some (.bool true)
      | "or", _, some (.bool true) => some (.bool true)
      | "or", some (.bool false), some (.bool false) => some (.bool false)
      | _, _, _ => none
  -- A projection chain from the element or a binder reads the literal at its location; any other
  -- projection reads a field of a literal result, which has none.
  | .proj a k =>
      match (Predicate.proj a k).asLoc with
      | some l => read l
      | none => none
  | .app _ _ => none
  -- A predicate's own binder and a reference to it: evaluation reads the element and the
  -- enclosing binders, and no value for a binder the predicate introduces.
  | .lam _ => none
  | .boundVar _ => none
  -- A cast is the refinement *introduction* the term calculus models as `Term.cast`;
  -- inside a predicate it stands for an embedded collection, which evaluation has no value for.
  | .cast _ _ => none

/-- Evaluate a predicate against the values `vs` bound to `__elem` and to the enclosing binders, as
`Term.litIn` places them. A free name evaluates to `none`: it denotes a value no frame here binds,
and the discharge that supplies it happens before a predicate is evaluated. -/
def Predicate.evalIn (vs : List Term) : Predicate → Option Lit :=
  Predicate.evalRead (fun _ => none) (Term.litIn vs)

/-- Evaluate a predicate against the value bound to `__elem`, with no enclosing binder's value: a
reference to a binder evaluates to `none`. -/
def Predicate.eval (v : Term) : Predicate → Option Lit := Predicate.evalIn [v]

/-- Every refinement of a set holds on `v`. -/
def Term.refinementsHold (refinements : List Predicate) (v : Term) : Bool :=
  refinements.all fun p => Predicate.eval v p == some (.bool true)

/-- A predicate reading a location reads the literal there. -/
theorem Predicate.evalRead_of_asLoc {env : Env} {read : Loc → Option Lit} :
    {q : Predicate} → {l : Loc} → q.asLoc = some l → Predicate.evalRead env read q = read l
  | .elem, l, h | .piBound _, l, h => by
      simp only [Predicate.asLoc, Option.some.injEq] at h
      subst h
      rfl
  | .proj a k, l, h => by
      simp only [Predicate.evalRead]
      rw [h]
  | .var _, _, h | .litInt _, _, h | .litBool _, _, h | .litStr _, _, h
  | .litUnit, _, h | .unop _ _, _, h | .binop _ _ _, _, h | .app _ _, _, h | .lam _, _, h
  | .boundVar _, _, h | .cast _ _, _, h => by simp [Predicate.asLoc] at h

theorem Predicate.evalIn_of_asLoc {vs : List Term} {q : Predicate} {l : Loc} (h : q.asLoc = some l) :
    Predicate.evalIn vs q = Term.litIn vs l :=
  Predicate.evalRead_of_asLoc h

/-- Evaluation is the propositional reading under the assignment that evaluation gives the atoms:
a predicate evaluates to `true` exactly when it holds there. -/
theorem Predicate.holds_evalRead {env : Env} {read : Loc → Option Lit} {f : Predicate → Bool}
    (hf : ∀ q, f q = (Predicate.evalRead env read q == some (.bool true))) :
    (q : Predicate) → q.holds f = (Predicate.evalRead env read q == some (.bool true))
  | .binop op a b => by
      have ha := Predicate.holds_evalRead hf a
      have hb := Predicate.holds_evalRead hf b
      unfold Predicate.holds
      by_cases hand : op = "and"
      · subst hand
        rw [if_pos rfl, ha, hb]
        simp only [Predicate.evalRead]
        generalize Predicate.evalRead env read a = x
        generalize Predicate.evalRead env read b = y
        rcases x with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rcases y with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rfl
      · rw [if_neg hand]
        by_cases hor : op = "or"
        · subst hor
          rw [if_pos rfl, ha, hb]
          simp only [Predicate.evalRead]
          generalize Predicate.evalRead env read a = x
          generalize Predicate.evalRead env read b = y
          rcases x with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rcases y with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rfl
        · rw [if_neg hor]
          exact hf _
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => hf _

theorem Predicate.holds_evalIn {vs : List Term} {f : Predicate → Bool}
    (hf : ∀ q, f q = (Predicate.evalIn vs q == some (.bool true))) :
    (q : Predicate) → q.holds f = (Predicate.evalIn vs q == some (.bool true)) :=
  Predicate.holds_evalRead hf

theorem Predicate.holds_eval {v : Term} {f : Predicate → Bool}
    (hf : ∀ q, f q = (Predicate.eval v q == some (.bool true))) :
    (q : Predicate) → q.holds f = (Predicate.eval v q == some (.bool true)) :=
  Predicate.holds_evalIn hf

/-- Evaluation reads the values only through their literals at locations. -/
theorem Predicate.evalIn_congr {vs ws : List Term} (h : ∀ l, Term.litIn vs l = Term.litIn ws l)
    (q : Predicate) : Predicate.evalIn vs q = Predicate.evalIn ws q := by
  unfold Predicate.evalIn
  rw [funext h]

/-- A predicate read at a binder reads every location one binder further out. -/
theorem Predicate.evalRead_atBinder (env : Env) (read : Loc → Option Lit) :
    (q : Predicate) →
      Predicate.evalRead env read q.atBinder = Predicate.evalRead env (read ∘ Loc.outer) q
  | .elem | .piBound _ => rfl
  | .unop op a => by
      simp only [Predicate.atBinder, Predicate.evalRead, Predicate.evalRead_atBinder env read a]
  | .binop op a b => by
      simp only [Predicate.atBinder, Predicate.evalRead, Predicate.evalRead_atBinder env read a,
        Predicate.evalRead_atBinder env read b]
  | .proj a k => by
      show Predicate.evalRead env read (Predicate.proj a.atBinder k) = _
      simp only [Predicate.evalRead]
      rw [show (Predicate.proj a.atBinder k).asLoc = (Predicate.proj a k).atBinder.asLoc from rfl,
        Predicate.asLoc_atBinder]
      cases (Predicate.proj a k).asLoc with
      | none => rfl
      | some l => rfl
  | .app _ _ | .lam _ | .cast _ _ | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit
  | .boundVar _ => rfl

/-- A predicate read at a binder evaluates against the values one binder further out. -/
theorem Predicate.evalIn_atBinder (v : Term) (vs : List Term) (q : Predicate) :
    Predicate.evalIn (v :: vs) q.atBinder = Predicate.evalIn vs q :=
  Predicate.evalRead_atBinder _ _ q

/-- A relocated predicate reads each location where the relocation sends it. -/
theorem Predicate.evalRead_relocate (env : Env) (read : Loc → Option Lit) (ρ : Nat → Loc) :
    (q : Predicate) →
      Predicate.evalRead env read (q.relocate ρ) =
        Predicate.evalRead env (fun l => read (l.relocate ρ)) q
  | .elem => rfl
  | .piBound j => by
      show Predicate.evalRead env read (Predicate.atLoc (ρ j)) = _
      rw [Predicate.evalRead_of_asLoc (Predicate.asLoc_atLoc (ρ j))]
      simp only [Predicate.evalRead, Loc.relocate, List.append_nil]
  | .unop op a => by
      simp only [Predicate.relocate, Predicate.evalRead, Predicate.evalRead_relocate env read ρ a]
  | .binop op a b => by
      simp only [Predicate.relocate, Predicate.evalRead, Predicate.evalRead_relocate env read ρ a,
        Predicate.evalRead_relocate env read ρ b]
  | .proj a k => by
      show Predicate.evalRead env read (Predicate.proj (a.relocate ρ) k) = _
      simp only [Predicate.evalRead]
      rw [show (Predicate.proj (a.relocate ρ) k).asLoc = ((Predicate.proj a k).relocate ρ).asLoc
        from rfl, Predicate.asLoc_relocate]
      cases (Predicate.proj a k).asLoc with
      | none => rfl
      | some l => rfl
  | .app _ _ | .lam _ | .cast _ _ | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit
  | .boundVar _ => rfl

/-! ## The call-by-value small-step relation -/

namespace Term

/-- One step. `cast` is the door refinements guard: it steps through exactly
when every refinement holds on the value (a blocked cast is a *filtered* element,
not a stuck term — see the module docs). -/
inductive Step : Term → Term → Prop
  | appL {f f' a} : Step f f' → Step (.app f a) (.app f' a)
  | appR {f a a'} : IsVal f → Step a a' → Step (.app f a) (.app f a')
  | beta {dom body a} : IsVal a → Step (.app (.lam dom body) a) (subst 0 a body)
  | letL {bound bound' body} : Step bound bound' → Step (.letE bound body) (.letE bound' body)
  | letV {bound body} : IsVal bound → Step (.letE bound body) (subst 0 bound body)
  | tupleAt {pre : List Term} {e e' : Term} {post : List Term} :
      (∀ x ∈ pre, IsVal x) → Step e e' →
      Step (.tuple (pre ++ e :: post)) (.tuple (pre ++ e' :: post))
  | projE {e e' i} : Step e e' → Step (.proj e i) (.proj e' i)
  | projV {es : List Term} {i : Nat} {e : Term} :
      (∀ x ∈ es, IsVal x) → es[i]? = some e → Step (.proj (.tuple es) i) e
  | variantE {tag e e'} : Step e e' → Step (.variant tag e) (.variant tag e')
  | caseS {scrut scrut' arms} : Step scrut scrut' → Step (.caseE scrut arms) (.caseE scrut' arms)
  | caseV {tag v arms body} :
      IsVal v → arms.lookup tag = some body →
      Step (.caseE (.variant tag v) arms) (subst 0 v body)
  | castE {refinements e e'} : Step e e' → Step (.cast refinements e) (.cast refinements e')
  | castV {refinements v} :
      IsVal v → refinementsHold refinements v = true → Step (.cast refinements v) v

/-- A term is *filter-blocked* when its next redex is a cast whose refinements do
not all hold on the value — the scalar face of a `Restrict` dropping a row.
Progress is stated modulo this outcome. -/
inductive Blocked : Term → Prop
  | castV {refinements v} : IsVal v → refinementsHold refinements v = false → Blocked
    (.cast refinements v)
  | appL {f a} : Blocked f → Blocked (.app f a)
  | appR {f a} : IsVal f → Blocked a → Blocked (.app f a)
  | letL {bound body} : Blocked bound → Blocked (.letE bound body)
  | tupleAt {pre : List Term} {e : Term} {post : List Term} :
      (∀ x ∈ pre, IsVal x) → Blocked e → Blocked (.tuple (pre ++ e :: post))
  | projE {e i} : Blocked e → Blocked (.proj e i)
  | variantE {tag e} : Blocked e → Blocked (.variant tag e)
  | caseS {scrut arms} : Blocked scrut → Blocked (.caseE scrut arms)
  | castE {refinements e} : Blocked e → Blocked (.cast refinements e)

end Term

/-! ## The declarative typing judgment -/

/-- Predicates of the non-dependent fragment: over `__elem` only, no
references to enclosing binders — neither a free name nor an index. -/
def Predicate.elemOnly : Predicate → Bool
  | .elem | .litInt _ | .litBool _ | .litStr _ | .litUnit => true
  | .var _ => false
  | .piBound _ => false
  | .unop _ a => a.elemOnly
  | .binop _ a b => a.elemOnly && b.elemOnly
  | .proj a _ => a.elemOnly
  | .app f a => f.elemOnly && a.elemOnly
  -- Outside the element-only fragment for the same reason `var` is: the term
  -- judgment scopes no frame for a binder the predicate introduces.
  | .lam _ => false
  | .boundVar _ => false
  | .cast _ _ => false

/-- A location an element-only predicate reads is the element's. -/
theorem Predicate.asLoc_root_of_elemOnly : {q : Predicate} → q.elemOnly = true → {l : Loc} →
    q.asLoc = some l → l.1 = 0
  | .elem, _, _, h => by simp only [Predicate.asLoc, Option.some.injEq] at h; subst h; rfl
  | .proj a k, he, _, h => by
      simp only [Predicate.elemOnly] at he
      simp only [Predicate.asLoc, Option.map_eq_some_iff] at h
      obtain ⟨l', hl', rfl⟩ := h
      exact Predicate.asLoc_root_of_elemOnly (l := l') he hl'
  | .piBound _, he, _, _ => by simp [Predicate.elemOnly] at he
  | .var _, _, _, h | .litInt _, _, _, h | .litBool _, _, _, h | .litStr _, _, _, h
  | .litUnit, _, _, h | .unop _ _, _, _, h | .binop _ _ _, _, _, h | .app _ _, _, _, h
  | .lam _, _, _, h | .boundVar _, _, _, h | .cast _ _, _, _, h => by simp [Predicate.asLoc] at h

/-- Two assignments that agree on the element-only atoms read an element-only predicate alike. -/
theorem Predicate.holds_congr_elemOnly {f g : Predicate → Bool}
    (h : ∀ a, a.elemOnly = true → f a = g a) :
    (q : Predicate) → q.elemOnly = true → q.holds f = q.holds g
  | .binop op a b, hq => by
      have hq' := hq
      simp only [Predicate.elemOnly, Bool.and_eq_true] at hq'
      unfold Predicate.holds
      rw [Predicate.holds_congr_elemOnly h a hq'.1, Predicate.holds_congr_elemOnly h b hq'.2,
        h _ hq]
  | .elem, hq | .var _, hq | .piBound _, hq | .litInt _, hq | .litBool _, hq | .litStr _, hq
  | .litUnit, hq | .unop _ _, hq | .proj _ _, hq | .app _ _, hq | .lam _, hq | .boundVar _, hq
  | .cast _ _, hq => h _ hq

/-- A projection chain from the element is element-only. -/
theorem Predicate.elemOnly_atPath (π : Path) : (Predicate.atPath π).elemOnly = true := by
  have : ∀ (e : Predicate), e.elemOnly = true → (π.foldl .proj e).elemOnly = true := by
    induction π with
    | nil => exact fun e he => he
    | cons k π ih => exact fun e he => ih (.proj e k) (by simpa [Predicate.elemOnly] using he)
  exact this .elem rfl

/-- Lifting keeps a predicate element-only. -/
theorem Predicate.elemOnly_lift (π : Path) :
    (q : Predicate) → q.elemOnly = true → (q.lift π).elemOnly = true
  | .elem, _ => Predicate.elemOnly_atPath π
  | .unop _ a, h => by
      simp only [Predicate.elemOnly] at h
      simpa [Predicate.lift, Predicate.elemOnly] using Predicate.elemOnly_lift π a h
  | .binop _ a b, h => by
      simp only [Predicate.elemOnly, Bool.and_eq_true] at h
      simp [Predicate.lift, Predicate.elemOnly, Predicate.elemOnly_lift π a h.1,
        Predicate.elemOnly_lift π b h.2]
  | .proj a _, h => by
      simp only [Predicate.elemOnly] at h
      simpa [Predicate.lift, Predicate.elemOnly] using Predicate.elemOnly_lift π a h
  | .app f a, h => by
      simp only [Predicate.elemOnly, Bool.and_eq_true] at h
      simp [Predicate.lift, Predicate.elemOnly, Predicate.elemOnly_lift π f h.1,
        Predicate.elemOnly_lift π a h.2]
  | .litInt _, _ | .litBool _, _ | .litStr _, _ | .litUnit, _ => rfl
  | .var _, h | .piBound _, h | .lam _, h | .boundVar _, h | .cast _ _, h => by
      simp [Predicate.elemOnly] at h

/-- A predicate over the element alone reads only the element's locations: it evaluates alike
wherever those agree, whatever the binders' values and the free names' are. -/
theorem Predicate.evalRead_of_elemOnly {env env' : Env} {read read' : Loc → Option Lit}
    (h : ∀ π, read (0, π) = read' (0, π)) :
    (q : Predicate) → q.elemOnly = true →
      Predicate.evalRead env read q = Predicate.evalRead env' read' q
  | .elem, _ => h []
  | .unop op a, hq => by
      simp only [Predicate.elemOnly] at hq
      simp only [Predicate.evalRead]
      rw [Predicate.evalRead_of_elemOnly h a hq]
  | .binop op a b, hq => by
      simp only [Predicate.elemOnly, Bool.and_eq_true] at hq
      simp only [Predicate.evalRead]
      rw [Predicate.evalRead_of_elemOnly h a hq.1, Predicate.evalRead_of_elemOnly h b hq.2]
  | .proj a k, hq => by
      simp only [Predicate.evalRead]
      cases hl : (Predicate.proj a k).asLoc with
      | none => rfl
      | some l =>
          obtain ⟨r, π⟩ := l
          have hr : r = 0 := Predicate.asLoc_root_of_elemOnly (q := .proj a k) hq hl
          subst hr
          exact h π
  | .app _ _, _ | .litInt _, _ | .litBool _, _ | .litStr _, _ | .litUnit, _ => rfl
  | .var _, hq | .piBound _, hq | .lam _, hq | .boundVar _, hq | .cast _ _, hq => by
      simp [Predicate.elemOnly] at hq

/-- A predicate over the element alone evaluates against the element whatever the binders' values
are. -/
theorem Predicate.evalIn_cons_of_elemOnly {v : Term} {vs ws : List Term} (q : Predicate)
    (hq : q.elemOnly = true) : Predicate.evalIn (v :: vs) q = Predicate.evalIn (v :: ws) q := by
  unfold Predicate.evalIn
  exact Predicate.evalRead_of_elemOnly (read := Term.litIn (v :: vs)) (read' := Term.litIn (v :: ws))
    (fun _ => rfl) q hq


/-- The types the term fragment covers, hereditarily: **every refinement
predicate is `Predicate.elemOnly`**, the non-dependent fragment. Off it, a refinement references an
enclosing binder the term judgment does not scope — the element-wise checks (`refinementsHold`,
`Predicate.eval`) hold no frame parameter to supply for a `piBound` index or a free name, so a
dependent refinement's truth on a value is not even stated here. The dependent fragment enters when
the judgment scopes its types' frames, not before.

A refinement layer is non-empty and its base unrefined, as `Type::refined` builds one
(`Ty.WellFormed`): a value whose evaluation satisfies a layer's refinements is typed at it by one
`refineV` over its base.

The shape follows `Ty.WellFormed`: an inductive with one constructor per head, so
`cases` is the inversion. -/
inductive Ty.TermFragment : Ty → Prop
  | base (b) : Ty.TermFragment (.base b)
  | uintRange (n) : Ty.TermFragment (.uintRange n)
  | dataSource (s) : Ty.TermFragment (.dataSource s)
  | txn : Ty.TermFragment .txn
  | fn {n k d c} : Ty.TermFragment d → Ty.TermFragment c →
      Ty.TermFragment (.fn n k d c)
  | tuple {ts} : (∀ t ∈ ts, Ty.TermFragment t) → Ty.TermFragment (.tuple ts)
  | record {fs} : (∀ f ∈ fs, Ty.TermFragment f.2) → Ty.TermFragment (.record fs)
  | variant {tags} : (∀ t ∈ tags, Ty.TermFragment t.2) → Ty.TermFragment (.variant tags)
  | refined {b ps} : (∀ p ∈ ps, p.elemOnly = true) → ps ≠ [] → b.isRefined = false →
      Ty.TermFragment b → Ty.TermFragment (.refined b ps)

/-- The types of the values a point's binders hold in the context `Δ`, innermost first: each
function binder's domain and each root. An alias holds no value of its own. -/
def Binder.boundTypes : List Binder → List Ty
  | [] => []
  | .dom d :: Δ => d :: Binder.boundTypes Δ
  | .root x :: Δ => x :: Binder.boundTypes Δ
  | .alias _ :: Δ => Binder.boundTypes Δ

/-- `Γ ⊢ e : T` for the pure core, in the theory `Th` of the refinement predicates. Contexts are
de Bruijn (index 0 is the innermost binder). Subsumption is the concrete relation in `Th` directly,
under a context `Δ` whose binders hold values: `sub` takes `Subtyping Th Δ T U` with a value
`ws[𝑖]` typed at each of `Binder.boundTypes Δ`. A function binder holds an argument, and a product
edge's root a value of the edge's lhs. The empty context needs no values.

`cast` is the refinement introduction a *program* writes: it asserts its refinements on top of the
value's type, and the small-step checks them — the pairing refinement soundness rests on. `refineV`
and `sub` under a non-empty context are the introductions preservation forces (see the module docs).
Refinements that evaluate true on a value type that value. A function type relates its codomains
under its binder (`StructurallyBelow.fn`), and a beta step supplies the argument value that binder
holds. `caseE` types every arm's body under the payload type the scrutinee's variant assigns to its
tag: the scrutinee-derived bound of the calibration lemma.

The rules that choose a type freely — `lam`'s domain annotation, `variant`'s tag table, `sub`'s
target, and `caseE`'s result (free only in the degenerate empty-tags elimination, where every arm
premise is vacuous and `U` is otherwise unconstrained) — require it in the term fragment
(`Ty.TermFragment`); everything else inherits fragment membership from its
premises (`hasTy_fragment` in `WellTypedTermsAreSafe.lean` is that invariant, stated). -/
inductive HasTy (Th : Theory) : List Ty → Term → Ty → Prop
  | lit {Γ} (l : Lit) : HasTy Th Γ (.lit l) l.ty
  | var {Γ n T} : Γ[n]? = some T → HasTy Th Γ (.var n) T
  | lam {Γ dom body cod} :
      dom.TermFragment →
      HasTy Th (dom :: Γ) body cod →
      HasTy Th Γ (.lam dom body) (.fn none .compute dom cod)
  | app {Γ f a name kind dom cod} :
      HasTy Th Γ f (.fn name kind dom cod) → HasTy Th Γ a dom →
      HasTy Th Γ (.app f a) cod
  | letE {Γ bound body T U} :
      HasTy Th Γ bound T → HasTy Th (T :: Γ) body U →
      HasTy Th Γ (.letE bound body) U
  | tuple {Γ} {es : List Term} {Ts : List Ty} :
      es.length = Ts.length →
      (∀ (i : Nat) e T, es[i]? = some e → Ts[i]? = some T → HasTy Th Γ e T) →
      HasTy Th Γ (.tuple es) (.tuple Ts)
  | proj {Γ e i} {Ts : List Ty} {T : Ty} :
      HasTy Th Γ e (.tuple Ts) → Ts[i]? = some T →
      HasTy Th Γ (.proj e i) T
  | variant {Γ e tag T} {tags : List (FieldKey × Ty)} :
      Ty.TermFragment (.variant tags) →
      HasTy Th Γ e T → tags.lookup tag = some T →
      HasTy Th Γ (.variant tag e) (.variant tags)
  | caseE {Γ scrut arms U} {tags : List (FieldKey × Ty)} :
      U.TermFragment →
      HasTy Th Γ scrut (.variant tags) →
      (∀ tag T, tags.lookup tag = some T → (arms.lookup tag).isSome) →
      (∀ tag T body, tags.lookup tag = some T → arms.lookup tag = some body →
        HasTy Th (T :: Γ) body U) →
      HasTy Th Γ (.caseE scrut arms) U
  | cast {Γ e T} {refinements : List Predicate} :
      HasTy Th Γ e T →
      refinements ≠ [] → (∀ p ∈ refinements, p.elemOnly = true) →
      T.isRefined = false →
      HasTy Th Γ (.cast refinements e) (.refined T refinements)
  | refineV {Γ v T} {refinements : List Predicate} :
      HasTy Th Γ v T → v.IsVal →
      Term.refinementsHold refinements v = true →
      refinements ≠ [] → (∀ p ∈ refinements, p.elemOnly = true) →
      T.isRefined = false →
      HasTy Th Γ v (.refined T refinements)
  | sub {Γ e T U} {Δ : List Binder} {ws : List Term} :
      HasTy Th Γ e T → Subtyping Th Δ T U → U.TermFragment →
      (∀ D ∈ Binder.boundTypes Δ, D.TermFragment) → ws.length = (Binder.boundTypes Δ).length →
      (∀ (i : Nat) (w : Term), ws[i]? = some w → w.IsVal) →
      (∀ (i : Nat) w D, ws[i]? = some w → (Binder.boundTypes Δ)[i]? = some D → HasTy Th Γ w D) →
      HasTy Th Γ e U

/-- Values `ws` for the binders a context holds, of the fragment types `Δ`, each typed in `Γ` at its
binder's type: what `HasTy.sub` takes to subsume under a context `Δ'` with
`Binder.boundTypes Δ' = Δ`. -/
structure HasTy.Values (Th : Theory) (Γ Δ : List Ty) (ws : List Term) : Prop where
  fragment : ∀ D ∈ Δ, D.TermFragment
  length : ws.length = Δ.length
  isVal : ∀ (i : Nat) (w : Term), ws[i]? = some w → w.IsVal
  hasTy : ∀ (i : Nat) w D, ws[i]? = some w → Δ[i]? = some D → HasTy Th Γ w D

/-- The empty context needs no values. -/
theorem HasTy.Values.nil {Th : Theory} {Γ : List Ty} : HasTy.Values Th Γ [] [] :=
  ⟨by simp, rfl, by simp, by simp⟩

/-- A value typed at a domain extends a context's values by an innermost binder. -/
theorem HasTy.Values.cons {Th : Theory} {Γ Δ : List Ty} {ws : List Term} {w : Term} {D : Ty}
    (hws : HasTy.Values Th Γ Δ ws) (hD : D.TermFragment) (hw : w.IsVal) (hwD : HasTy Th Γ w D) :
    HasTy.Values Th Γ (D :: Δ) (w :: ws) where
  fragment := by
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hX
    · exact hD
    · exact hws.fragment X hX
  length := by simp [hws.length]
  isVal := by
    intro i x hx
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; exact hx ▸ hw
    | succ i => exact hws.isVal i x (by simpa using hx)
  hasTy := by
    intro i x X hx hX
    cases i with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hX
        subst hx; subst hX
        exact hwD
    | succ i => exact hws.hasTy i x X (by simpa using hx) (by simpa using hX)

/-- The values of a context's outer binders. -/
theorem HasTy.Values.tail {Th : Theory} {Γ Δ : List Ty} {ws : List Term} {w : Term} {D : Ty}
    (hws : HasTy.Values Th Γ (D :: Δ) (w :: ws)) : HasTy.Values Th Γ Δ ws where
  fragment := fun X hX => hws.fragment X (List.mem_cons_of_mem _ hX)
  length := by simpa using hws.length
  isVal := fun i x hx => hws.isVal (i + 1) x (by simpa using hx)
  hasTy := fun i x X hx hX => hws.hasTy (i + 1) x X (by simpa using hx) (by simpa using hX)

/-- Every value of a context's values is a value. -/
theorem HasTy.Values.all_isVal {Th : Theory} {Γ Δ : List Ty} {ws : List Term}
    (hws : HasTy.Values Th Γ Δ ws) : ∀ w ∈ ws, w.IsVal := by
  intro w hw
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hw
  exact hws.isVal i w hi

/-- Subsumption under a context whose binders hold the values `ws`. -/
theorem HasTy.subUnder {Th : Theory} {Γ : List Ty} {Δ : List Binder} {ws : List Term} {e : Term}
    {T U : Ty} (h : HasTy Th Γ e T) (hs : Subtyping Th Δ T U) (hU : U.TermFragment)
    (hws : HasTy.Values Th Γ (Binder.boundTypes Δ) ws) : HasTy Th Γ e U :=
  .sub h hs hU hws.fragment hws.length hws.isVal hws.hasTy

/-- Subsumption under the empty context. -/
theorem HasTy.subNil {Th : Theory} {Γ : List Ty} {e : Term} {T U : Ty}
    (h : HasTy Th Γ e T) (hs : Subtyping Th [] T U) (hU : U.TermFragment) : HasTy Th Γ e U :=
  h.subUnder (Δ := []) hs hU .nil

/-! ## Reading values in a theory -/

/-- A predicate reading the element at a path reads it at that path's location. -/
theorem Predicate.asLoc_of_asPath : {q : Predicate} → {π : Path} → q.asPath = some π →
    q.asLoc = some (0, π)
  | .elem, π, h => by
      simp only [Predicate.asPath, Option.some.injEq] at h
      subst h
      rfl
  | .proj a k, π, h => by
      simp only [Predicate.asPath, Option.map_eq_some_iff] at h
      obtain ⟨σ, hσ, rfl⟩ := h
      simp [Predicate.asLoc, Predicate.asLoc_of_asPath hσ]
  | .var _, _, h | .piBound _, _, h | .litInt _, _, h | .litBool _, _, h | .litStr _, _, h
  | .litUnit, _, h | .unop _ _, _, h | .binop _ _ _, _, h | .app _ _, _, h | .lam _, _, h
  | .boundVar _, _, h | .cast _ _, _, h => by simp [Predicate.asPath] at h

/-- A path-headed predicate reads the literal at its path. -/
theorem Predicate.eval_of_asPath {v : Term} {q : Predicate} {π : Path} (h : q.asPath = some π) :
    Predicate.eval v q = v.litAt π := by
  show Predicate.evalIn [v] q = _
  rw [Predicate.evalIn_of_asLoc (Predicate.asLoc_of_asPath h)]
  rfl

/-- A predicate reading the element at a location reads it at that location's path. -/
theorem Predicate.asPath_of_asLoc_zero : {q : Predicate} → {π : Path} → q.asLoc = some (0, π) →
    q.asPath = some π
  | .elem, π, h => by
      simp only [Predicate.asLoc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl
  | .proj a k, π, h => by
      simp only [Predicate.asLoc, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨r, σ⟩, hl, hr, rfl⟩ := h
      simp only at hr
      subst hr
      simp [Predicate.asPath, Predicate.asPath_of_asLoc_zero hl]
  | .piBound _, _, h => by simp [Predicate.asLoc] at h
  | .var _, _, h | .litInt _, _, h | .litBool _, _, h | .litStr _, _, h
  | .litUnit, _, h | .unop _ _, _, h | .binop _ _ _, _, h | .app _ _, _, h | .lam _, _, h
  | .boundVar _, _, h | .cast _ _, _, h => by simp [Predicate.asLoc] at h

theorem Predicate.eval_atPath (v : Term) (π : Path) :
    Predicate.eval v (Predicate.atPath π) = v.litAt π :=
  Predicate.eval_of_asPath (Predicate.asPath_atPath π)

/-- Lifting re-roots the element's locations and keeps the binders'. -/
theorem Predicate.asLoc_lift (π : Path) : (q : Predicate) →
    (q.lift π).asLoc = q.asLoc.map fun l => if l.1 = 0 then (0, π ++ l.2) else l
  | .elem => by simp [Predicate.lift, Predicate.asLoc, Predicate.asLoc_atPath]
  | .piBound _ => by simp [Predicate.lift, Predicate.asLoc]
  | .proj a k => by
      simp only [Predicate.lift, Predicate.asLoc, Predicate.asLoc_lift π a, Option.map_map]
      congr 1
      funext l
      by_cases h : l.1 = 0 <;> simp [h]
  | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .binop _ _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => by
      simp [Predicate.lift, Predicate.asLoc]

/-- A predicate lifted to `π` reads each of the element's locations below `π`, and each binder's
location as it is. -/
theorem Predicate.evalRead_lift {env : Env} {read : Loc → Option Lit} (π : Path) :
    (q : Predicate) →
      Predicate.evalRead env read (q.lift π) =
        Predicate.evalRead env (fun l => if l.1 = 0 then read (0, π ++ l.2) else read l) q
  | .elem => by
      rw [Predicate.lift, Predicate.evalRead_of_asLoc (Predicate.asLoc_atPath π)]
      show read (0, π) = if (0 : Nat) = 0 then read (0, π ++ []) else read (0, [])
      rw [if_pos rfl, List.append_nil]
  | .proj a k => by
      show Predicate.evalRead env read (.proj (a.lift π) k) = _
      simp only [Predicate.evalRead]
      rw [show (Predicate.proj (a.lift π) k).asLoc = ((Predicate.proj a k).lift π).asLoc from rfl,
        Predicate.asLoc_lift]
      cases (Predicate.proj a k).asLoc with
      | none => rfl
      | some l =>
          obtain ⟨r, σ⟩ := l
          cases r with
          | zero => rfl
          | succ r => rfl
  | .unop op a => by
      simp only [Predicate.lift, Predicate.evalRead, Predicate.evalRead_lift π a]
  | .binop op a b => by
      simp only [Predicate.lift, Predicate.evalRead, Predicate.evalRead_lift π a,
        Predicate.evalRead_lift π b]
  | .piBound _ => rfl
  | .var _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .app _ _ | .lam _
  | .boundVar _ | .cast _ _ => rfl

/-- A predicate lifted to `π` evaluates as it does with the element's component there in place of
the element. -/
theorem Predicate.evalIn_lift {v w : Term} {vs : List Term} {π : Path}
    (hw : v.valueAt π = some w) (q : Predicate) :
    Predicate.evalIn (v :: vs) (q.lift π) = Predicate.evalIn (w :: vs) q := by
  unfold Predicate.evalIn
  rw [Predicate.evalRead_lift]
  congr 1
  funext l
  obtain ⟨r, σ⟩ := l
  cases r with
  | zero => exact Term.litAt_append hw σ
  | succ r => rfl

/-- Where the element reads the integer `k`, an atom `Predicate.boundAt` reads evaluates to its
reading. -/
theorem Predicate.evalRead_of_boundAt {env : Env} {read : Loc → Option Lit} {k : Int} {b : Bool}
    (hk : read (0, []) = some (.int k)) :
    (q : Predicate) → q.boundAt k = some b → Predicate.evalRead env read q = some (.bool b)
  | .binop op .elem (.litInt n), h => by
      unfold Predicate.boundAt at h
      by_cases hl : op = "lt"
      · subst hl
        simp only [if_true, Option.some.injEq] at h
        subst h
        simp [Predicate.evalRead, hk]
      · by_cases hg : op = "ge"
        · subst hg
          simp only [hl, if_false, if_true, Option.some.injEq] at h
          subst h
          simp [Predicate.evalRead, hk]
        · simp [hl, hg] at h
  | .binop op (.litInt n) .elem, h => by
      unfold Predicate.boundAt at h
      by_cases hg : op = "gt"
      · subst hg
        simp only [if_true, Option.some.injEq] at h
        subst h
        simp [Predicate.evalRead, hk]
      · simp [hg] at h

/-- A predicate lifted to `π` evaluates on a value as it does on the value's component there. -/
theorem Predicate.eval_lift {v w : Term} {π : Path} (hw : v.valueAt π = some w) (q : Predicate) :
    Predicate.eval v (q.lift π) = Predicate.eval w q :=
  Predicate.evalIn_lift hw q

/-- A reading of the term fragment's values in a theory `Th`: a point for each list of values `vs`,
holding the element `vs[0]` and the value `vs[𝑘 + 1]` of each binder `piBound 𝑘`. The point reads
every predicate as `Predicate.evalIn` does, its value at each path is of a primitive base exactly
where the element there is a literal of it, and its first binder is the point of the values one
binder further out. Preservation and refinement soundness hold in every theory with a reading
(`preservation`, `refinement_soundness`).

Without a reading a theory may entail what no value satisfies. A theory with no points satisfying a
component's refinements relates its tuple to any tuple of the same shape, whatever the other
components are. A theory whose points read no binder values may correlate a binder with the
element: if every point whose binder is at least 5 has an element at least 5, the theory relates
`fn {x ≥ 5} → Int` to `fn {x ≥ 5} → {y ≥ 5}`, and so types `(λ x: {≥ 5}. 3) 7` at `{y ≥ 5}`. -/
structure Theory.ValueReading (Th : Theory) where
  pt : List Term → Th.Point
  atom_eval : ∀ vs, (∀ v ∈ vs, v.IsVal) → ∀ q,
    Th.atom (pt vs) q = (Predicate.evalIn vs q == some (.bool true))
  prim_lit : ∀ v vs, v.IsVal → (∀ w ∈ vs, w.IsVal) → ∀ π b,
    Th.prim (pt (v :: vs)) π b ↔ ∃ l, v.litAt π = some l ∧ l.base = b
  binder_pt : ∀ v vs, v.IsVal → (∀ w ∈ vs, w.IsVal) → Th.binder (pt (v :: vs)) = pt vs

/-- A reading's point holds exactly the refinements that evaluate to `true` on its value. -/
theorem Theory.ValueReading.allHold_eq {Th : Theory} (R : Th.ValueReading) {v : Term}
    (hv : v.IsVal) (ps : List Predicate) :
    Predicate.allHold (Th.atom (R.pt [v])) ps = Term.refinementsHold ps v := by
  unfold Predicate.allHold Term.refinementsHold
  congr 1
  funext q
  exact Predicate.holds_eval (R.atom_eval [v] (by simpa using hv)) q

/-- An `==` that evaluates to `true` evaluates its operands alike. -/
theorem Predicate.evalRead_eq_true {env : Env} {read : Loc → Option Lit} {x y : Predicate}
    (h : (Predicate.evalRead env read (.binop "eq" x y) == some (.bool true)) = true) :
    ∃ z, Predicate.evalRead env read x = some z ∧ Predicate.evalRead env read y = some z := by
  cases hx : Predicate.evalRead env read x with
  | none =>
      cases hy : Predicate.evalRead env read y <;>
        simp only [Predicate.evalRead, hx, hy] at h <;> exact nomatch h
  | some zx =>
    cases hy : Predicate.evalRead env read y with
    | none =>
        simp only [Predicate.evalRead, hx, hy] at h
        exact nomatch h
    | some zy =>
      simp only [Predicate.evalRead, hx, hy] at h
      have h1 := eq_of_beq h
      injection h1 with h1
      injection h1 with h1
      exact ⟨zx, rfl, by rw [of_decide_eq_true h1]⟩

/-- An atom `__elem == 𝑙` read at `loc` that evaluates to `true` evaluates its literal to the
literal at `loc`. -/
theorem Predicate.evalRead_of_elemEquals {env : Env} {read : Loc → Option Lit} {a l : Predicate}
    (hl : a.elemEquals = some l) (loc : Loc)
    (ha : (Predicate.evalRead env read (a.liftLoc loc) == some (.bool true)) = true) :
    l.isLit = true ∧ Predicate.evalRead env read l = read loc := by
  have hat := Predicate.evalRead_of_asLoc (env := env) (read := read) (Predicate.asLoc_atLoc loc)
  obtain ⟨hlit, ha' | ha'⟩ := Predicate.elemEquals_cases hl <;> subst ha' <;>
    rw [Predicate.liftLoc_binop, Predicate.liftLoc_elem, Predicate.liftLoc_of_isLit hlit] at ha <;>
    obtain ⟨z, hx, hy⟩ := Predicate.evalRead_eq_true ha
  · rw [hat] at hx
    exact ⟨hlit, hy.trans hx.symm⟩
  · rw [hat] at hy
    exact ⟨hlit, hx.trans hy.symm⟩

/-- Two literals that evaluate alike are one literal. -/
theorem Predicate.eq_of_evalRead_lit {env : Env} {read : Loc → Option Lit} {l l' : Predicate}
    (hl : l.isLit = true) (hl' : l'.isLit = true)
    (h : Predicate.evalRead env read l = Predicate.evalRead env read l') : l = l' := by
  cases l <;> cases l' <;> simp_all [Predicate.isLit, Predicate.evalRead]

/-- `𝑒 < 𝑛` evaluates to `true` exactly where `𝑒` evaluates to an integer below `𝑛`. -/
theorem Predicate.evalRead_lt_true {env : Env} {read : Loc → Option Lit} (e : Predicate)
    (n : Int) :
    (Predicate.evalRead env read (.binop "lt" e (.litInt n)) == some (.bool true)) = true ↔
      ∃ k, Predicate.evalRead env read e = some (.int k) ∧ k < n := by
  cases he : Predicate.evalRead env read e with
  | none =>
      simp only [Predicate.evalRead, he]
      exact ⟨fun h => (nomatch h), fun ⟨_, hk, _⟩ => (nomatch hk)⟩
  | some z =>
      cases z with
      | int m =>
          simp only [Predicate.evalRead, he]
          refine ⟨fun h => ⟨m, rfl, ?_⟩, fun ⟨k, hk, hkn⟩ => ?_⟩
          · have h1 := eq_of_beq h
            injection h1 with h1
            injection h1 with h1
            exact of_decide_eq_true h1
          · injection hk with hk
            injection hk with hk
            subst hk
            rw [decide_eq_true hkn]
            rfl
      | _ =>
          simp only [Predicate.evalRead, he]
          exact ⟨fun h => (nomatch h), fun ⟨_, hk, _⟩ => (nomatch hk)⟩

/-- `𝑛 > 𝑒` evaluates to `true` exactly where `𝑒` evaluates to an integer below `𝑛`. -/
theorem Predicate.evalRead_gt_true {env : Env} {read : Loc → Option Lit} (e : Predicate)
    (n : Int) :
    (Predicate.evalRead env read (.binop "gt" (.litInt n) e) == some (.bool true)) = true ↔
      ∃ k, Predicate.evalRead env read e = some (.int k) ∧ k < n := by
  cases he : Predicate.evalRead env read e with
  | none =>
      simp only [Predicate.evalRead, he]
      exact ⟨fun h => (nomatch h), fun ⟨_, hk, _⟩ => (nomatch hk)⟩
  | some z =>
      cases z with
      | int m =>
          simp only [Predicate.evalRead, he]
          refine ⟨fun h => ⟨m, rfl, ?_⟩, fun ⟨k, hk, hkn⟩ => ?_⟩
          · have h1 := eq_of_beq h
            injection h1 with h1
            injection h1 with h1
            exact of_decide_eq_true h1
          · injection hk with hk
            injection hk with hk
            subst hk
            rw [decide_eq_true hkn]
            rfl
      | _ =>
          simp only [Predicate.evalRead, he]
          exact ⟨fun h => (nomatch h), fun ⟨_, hk, _⟩ => (nomatch hk)⟩

/-- A bound `__elem < 𝑛` read at `loc` evaluates to `true` exactly where the value at `loc` is an
integer below `𝑛`. -/
theorem Predicate.evalRead_of_elemBelow {env : Env} {read : Loc → Option Lit} {a : Predicate}
    {n : Int} (h : a.elemBelow = some n) (loc : Loc) :
    (Predicate.evalRead env read (a.liftLoc loc) == some (.bool true)) = true ↔
      ∃ k, read loc = some (.int k) ∧ k < n := by
  have hat := Predicate.evalRead_of_asLoc (env := env) (read := read) (Predicate.asLoc_atLoc loc)
  rcases Predicate.elemBelow_cases h with rfl | rfl <;>
    rw [Predicate.liftLoc_binop, Predicate.liftLoc_elem,
      Predicate.liftLoc_of_isLit (l := .litInt n) rfl]
  · rw [Predicate.evalRead_lt_true, hat]
  · rw [Predicate.evalRead_gt_true, hat]

/-- Reading each atom by its evaluation is coherent at every location: the value at a location
equals at most one literal, and an integer below `𝑚` is below every `𝑛 ≥ 𝑚`. -/
theorem Predicate.locCoherent_evalRead (env : Env) (read : Loc → Option Lit) :
    LocCoherent fun q => Predicate.evalRead env read q == some (.bool true) := fun loc =>
  { equals := fun hl hl' ha hb => by
      obtain ⟨hlit, he⟩ := Predicate.evalRead_of_elemEquals hl loc ha
      obtain ⟨hlit', he'⟩ := Predicate.evalRead_of_elemEquals hl' loc hb
      exact Predicate.eq_of_evalRead_lit hlit hlit' (he.trans he'.symm)
    below := fun hm hn hmn ha => by
      obtain ⟨k, hk, hkm⟩ := (Predicate.evalRead_of_elemBelow hm loc).mp ha
      exact (Predicate.evalRead_of_elemBelow hn loc).mpr ⟨k, hk, Int.lt_of_lt_of_le hkm hmn⟩ }

/-- The free reading's assignment before `not`: each comparison atom at the integers the values
hold, and every other atom by its evaluation. -/
theorem Predicate.readIn_evalRead (env : Env) (read : Loc → Option Lit) (q : Predicate) :
    Predicate.readIn (fun q => Predicate.evalRead env read q == some (.bool true))
      (fun (l : Loc) => (read l).bind Lit.intValue) q =
      (Predicate.evalRead env read q == some (.bool true)) := by
  unfold Predicate.readIn
  cases hb : q.boundIn (fun (l : Loc) => (read l).bind Lit.intValue) with
  | none => rfl
  | some b =>
      simp only [Option.getD_some]
      unfold Predicate.boundIn at hb
      cases hp : q.boundLoc with
      | none => simp [hp] at hb
      | some ln =>
          obtain ⟨l, n⟩ := ln
          rw [hp] at hb
          cases hm : (read l).bind Lit.intValue with
          | none => simp [hm] at hb
          | some m =>
              have hl : read l = some (.int m) := by
                cases hl' : read l with
                | none => simp [hl'] at hm
                | some x => cases x <;> simp_all [Lit.intValue]
              simp only [hm, Option.map_some, Option.some.injEq] at hb
              subst hb
              obtain ⟨op, x, y, rfl⟩ : ∃ op x y, q = .binop op x y := by
                cases q <;> first | exact ⟨_, _, _, rfl⟩ | exact nomatch hp
              dsimp only [Predicate.boundLoc] at hp
              by_cases hlg : op = "lt" ∨ op = "ge"
              · rw [if_pos hlg] at hp
                obtain ⟨k, rfl⟩ : ∃ k, y = .litInt k := by
                  cases y <;> first | exact ⟨_, rfl⟩ | exact nomatch hp
                cases he : x.asLoc with
                | none => simp [he] at hp
                | some σ =>
                    simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
                    obtain ⟨rfl, rfl⟩ := hp
                    have hev := Predicate.evalRead_of_asLoc (env := env) (read := read) he
                    rcases hlg with rfl | rfl
                    · simp only [Predicate.isLt, Predicate.evalRead, hev, hl, decide_true,
                        Bool.true_or, if_true]
                      generalize decide (m < k) = d
                      cases d <;> rfl
                    · simp only [Predicate.isLt, Predicate.evalRead, hev, hl]
                      simp only [show ("ge" = "lt") = False from by decide,
                        show ("ge" = "gt") = False from by decide, decide_false,
                        Bool.false_or, Bool.false_eq_true, if_false]
                      generalize decide (k ≤ m) = d
                      cases d <;> rfl
              · rw [if_neg hlg] at hp
                by_cases hg : op = "gt"
                · rw [if_pos hg] at hp
                  subst hg
                  obtain ⟨k, rfl⟩ : ∃ k, x = .litInt k := by
                    cases x <;> first | exact ⟨_, rfl⟩ | exact nomatch hp
                  cases he : y.asLoc with
                  | none => simp [he] at hp
                  | some σ =>
                      simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
                      obtain ⟨rfl, rfl⟩ := hp
                      have hev := Predicate.evalRead_of_asLoc (env := env) (read := read) he
                      simp only [Predicate.isLt, Predicate.evalRead, hev, hl, decide_true,
                        Bool.or_true, if_true, gt_iff_lt]
                      generalize decide (m < k) = d
                      cases d <;> rfl
                · rw [if_neg hg] at hp
                  exact nomatch hp

/-- Where an assignment gives each atom its evaluation, `truth` is evaluation: `and` and `or`
evaluate as Kleene's, and `not` as two-valued. -/
theorem Predicate.truth_evalRead {env : Env} {read : Loc → Option Lit} {w : Predicate → Bool}
    (hw : ∀ q, w q = (Predicate.evalRead env read q == some (.bool true))) :
    (q : Predicate) → q.truth w = (Predicate.evalRead env read q == some (.bool true))
  | .binop op a b => by
      have ha := Predicate.truth_evalRead hw a
      have hb := Predicate.truth_evalRead hw b
      unfold Predicate.truth
      by_cases hand : op = "and"
      · subst hand
        rw [if_pos rfl, ha, hb]
        simp only [Predicate.evalRead]
        generalize Predicate.evalRead env read a = x
        generalize Predicate.evalRead env read b = y
        rcases x with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rcases y with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rfl
      · rw [if_neg hand]
        by_cases hor : op = "or"
        · subst hor
          rw [if_pos rfl, ha, hb]
          simp only [Predicate.evalRead]
          generalize Predicate.evalRead env read a = x
          generalize Predicate.evalRead env read b = y
          rcases x with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rcases y with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rfl
        · rw [if_neg hor]
          exact hw _
  | .unop op a => by
      have ha := Predicate.truth_evalRead hw a
      by_cases hop : op = "not"
      · subst hop
        simp only [Predicate.truth, if_true, ha, Predicate.evalRead]
        generalize Predicate.evalRead env read a = x
        rcases x with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rfl
      · simp only [Predicate.truth, if_neg hop]
        exact hw _
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => hw _

/-- The free theory reads every list of values: the point assigning each atom its evaluation, with
the integer at each location where the value there is an integer literal, which the comparison
atoms read, and each other primitive base at the locations holding a literal of it. -/
def Theory.free.valueReading : Theory.free.ValueReading where
  pt vs := ⟨(fun q => Predicate.evalIn vs q == some (.bool true),
    fun (l : Loc) => (Term.litIn vs l).bind Lit.intValue,
    fun (l : Loc) b => (Term.litIn vs l).any fun x => x.base == b), by
      show LocCoherent (Predicate.readIn
        (fun q => Predicate.evalRead (fun _ => none) (Term.litIn vs) q == some (.bool true))
        fun (l : Loc) => (Term.litIn vs l).bind Lit.intValue)
      rw [funext (Predicate.readIn_evalRead (fun _ => none) (Term.litIn vs))]
      exact Predicate.locCoherent_evalRead _ _⟩
  atom_eval vs _ q := by
    have hr := Predicate.readIn_evalRead (fun _ => none) (Term.litIn vs)
    show Predicate.classical _ q = _
    by_cases hn : ∃ a, q = .unop "not" a
    · obtain ⟨a, rfl⟩ := hn
      simp only [Predicate.classical, if_true, Predicate.truth_evalRead hr a, Predicate.evalIn,
        Predicate.evalRead]
      generalize Predicate.evalRead (fun _ => none) (Term.litIn vs) a = x
      rcases x with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rfl
    · rw [Predicate.classical_eq _ fun a ha => hn ⟨a, ha⟩]
      exact hr q
  prim_lit v vs _ _ π b := by
    simp only [Theory.free, Term.litIn, List.getElem?_cons_zero, Option.bind_some]
    split
    · rename_i hbi
      subst hbi
      cases hl : v.litAt π with
      | none => simp
      | some l => cases l <;> simp [Lit.intValue, Lit.base]
    · cases hl : v.litAt π with
      | none => simp
      | some l => simp
  binder_pt v vs _ _ := by
    apply Subtype.ext
    simp only [Theory.free, freeBinder]
    refine Prod.ext (funext fun q => ?_) (Prod.ext (funext fun l => ?_) (funext fun l => ?_))
    · simp only [Predicate.evalIn_atBinder]
    all_goals first | rfl | simp [Term.litIn]

/-! ## First sanity facts -/

/-- Values do not step. -/
theorem Term.IsVal.not_step {v v' : Term} (hv : v.IsVal) : ¬ Term.Step v v' := by
  intro hs
  induction hs with
  | tupleAt hpre _ ih =>
    cases hv with
    | tuple hall =>
      exact ih (hall _ (by simp))
  | variantE _ ih =>
    cases hv with
    | variant _ he => exact ih he
  | _ => cases hv <;> simp_all

/-- Values are not blocked. -/
theorem Term.IsVal.not_blocked {v : Term} (hv : v.IsVal) : ¬ Term.Blocked v := by
  intro hb
  induction hb with
  | tupleAt hpre _ ih =>
    cases hv with
    | tuple hall => exact ih (hall _ (by simp))
  | variantE _ ih =>
    cases hv with
    | variant _ he => exact ih he
  | _ => cases hv <;> simp_all

end CclFormal
