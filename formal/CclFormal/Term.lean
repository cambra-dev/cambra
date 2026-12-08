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

/-- Evaluate a predicate against the value bound to `__elem`. Returns the
literal result, or `none` where the fragment does not interpret. -/
def Predicate.eval (v : Term) : Predicate → Option Lit
  | .elem => v.litAt []
  -- A reference to an enclosing binder — free name or index — denotes the
  -- frame's parameter, which element-wise evaluation does not hold: the
  -- discharge that supplies it happens before a predicate is evaluated.
  | .var _ => none
  | .piBound _ => none
  | .litInt n => some (.int n)
  | .litBool b => some (.bool b)
  | .litStr s => some (.str s)
  | .litUnit => some .unit
  | .unop op a =>
      match op, Predicate.eval v a with
      | "not", some (.bool b) => some (.bool !b)
      | "neg", some (.int n) => some (.int (-n))
      | _, _ => none
  | .binop op a b =>
      match op, Predicate.eval v a, Predicate.eval v b with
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
      -- entails by (`Predicate.holds_eval`).
      | "and", some (.bool false), _ => some (.bool false)
      | "and", _, some (.bool false) => some (.bool false)
      | "and", some (.bool true), some (.bool true) => some (.bool true)
      | "or", some (.bool true), _ => some (.bool true)
      | "or", _, some (.bool true) => some (.bool true)
      | "or", some (.bool false), some (.bool false) => some (.bool false)
      | _, _, _ => none
  -- A projection chain from the element reads the literal at its path; any other projection reads
  -- a field of a literal result, which has none.
  | .proj a k =>
      match (Predicate.proj a k).asPath with
      | some π => v.litAt π
      | none => none
  | .app _ _ => none
  -- A predicate's own binder and a reference to it: element-wise evaluation
  -- supplies `__elem` and nothing else, so there is no value to bind here.
  | .lam _ => none
  | .boundVar _ => none
  -- A cast is the refinement *introduction* the term calculus models as `Term.cast`;
  -- inside a predicate it stands for an embedded collection, which element-wise
  -- evaluation has no value for.
  | .cast _ _ => none

/-- Every refinement of a set holds on `v`. -/
def Term.refinementsHold (refinements : List Predicate) (v : Term) : Bool :=
  refinements.all fun p => Predicate.eval v p == some (.bool true)

/-- Evaluation is the propositional reading under the assignment that evaluation gives the atoms:
a predicate evaluates to `true` exactly when it holds there. -/
theorem Predicate.holds_eval {v : Term} {f : Predicate → Bool}
    (hf : ∀ q, f q = (Predicate.eval v q == some (.bool true))) :
    (q : Predicate) → q.holds f = (Predicate.eval v q == some (.bool true))
  | .binop op a b => by
      have ha := Predicate.holds_eval hf a
      have hb := Predicate.holds_eval hf b
      unfold Predicate.holds
      by_cases hand : op = "and"
      · subst hand
        rw [if_pos rfl, ha, hb]
        simp only [Predicate.eval]
        generalize Predicate.eval v a = x
        generalize Predicate.eval v b = y
        rcases x with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rcases y with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rfl
      · rw [if_neg hand]
        by_cases hor : op = "or"
        · subst hor
          rw [if_pos rfl, ha, hb]
          simp only [Predicate.eval]
          generalize Predicate.eval v a = x
          generalize Predicate.eval v b = y
          rcases x with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rcases y with _ | ⟨_ | ⟨_ | _⟩ | _ | _⟩ <;> rfl
        · rw [if_neg hor]
          exact hf _
  | .elem | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .unop _ _
  | .proj _ _ | .app _ _ | .lam _ | .boundVar _ | .cast _ _ => hf _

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

/-- `Γ ⊢ e : T` for the pure core, in the theory `Th` of the refinement predicates. Contexts are
de Bruijn (index 0 is the innermost binder). Subsumption is the concrete relation in `Th` directly:
with refinements closed at construction it carries no environments to instantiate.

`cast` is the refinement introduction a *program* writes: it asserts its refinements on top of the
value's type, and the small-step checks them — the pairing refinement soundness rests on. `refineV`
is the value-level introduction preservation forces (see the module docs): refinements that evaluate
true on a value type that value. `caseE` types every arm's body under the payload type the
scrutinee's variant assigns to its tag: the scrutinee-derived bound of the calibration lemma.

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
  | sub {Γ e T U} :
      HasTy Th Γ e T → Subtyping Th T U → U.TermFragment →
      HasTy Th Γ e U

/-! ## Reading values in a theory -/

/-- A path-headed predicate reads the literal at its path. -/
theorem Predicate.eval_of_asPath {v : Term} : {q : Predicate} → {π : Path} → q.asPath = some π →
    Predicate.eval v q = v.litAt π
  | .elem, π, h => by
      simp only [Predicate.asPath, Option.some.injEq] at h
      subst h
      rfl
  | .proj a k, π, h => by
      simp only [Predicate.eval]
      rw [h]
  | .var _, _, h | .piBound _, _, h | .litInt _, _, h | .litBool _, _, h | .litStr _, _, h
  | .litUnit, _, h | .unop _ _, _, h | .binop _ _ _, _, h | .app _ _, _, h | .lam _, _, h
  | .boundVar _, _, h | .cast _ _, _, h => by simp [Predicate.asPath] at h

theorem Predicate.eval_atPath (v : Term) (π : Path) :
    Predicate.eval v (Predicate.atPath π) = v.litAt π :=
  Predicate.eval_of_asPath (Predicate.asPath_atPath π)

/-- A predicate lifted to `π` evaluates on a value as it does on the value's component there. -/
theorem Predicate.eval_lift {v w : Term} {π : Path} (hw : v.valueAt π = some w) :
    (q : Predicate) → Predicate.eval v (q.lift π) = Predicate.eval w q
  | .elem => by
      simp only [Predicate.lift, Predicate.eval_atPath, Predicate.eval]
      simpa using Term.litAt_append hw []
  | .proj a k => by
      simp only [Predicate.lift, Predicate.eval, Predicate.asPath, Predicate.asPath_lift,
        Option.map_map]
      cases a.asPath with
      | none => rfl
      | some σ =>
          simp only [Option.map_some, Function.comp_apply, List.append_assoc]
          exact Term.litAt_append hw _
  | .unop op a => by simp only [Predicate.lift, Predicate.eval, Predicate.eval_lift hw a]
  | .binop op a b => by
      simp only [Predicate.lift, Predicate.eval, Predicate.eval_lift hw a,
        Predicate.eval_lift hw b]
  | .var _ | .piBound _ | .litInt _ | .litBool _ | .litStr _ | .litUnit | .app _ _ | .lam _
  | .boundVar _ | .cast _ _ => by simp [Predicate.lift, Predicate.eval]

/-- A reading of the term fragment's values in a theory `Th`: a point for each value, which reads
every predicate as `Predicate.eval` does, and whose value at each path is of a primitive base
exactly where the value there is a literal of it. Preservation and refinement soundness hold in
every theory with a reading (`preservation`, `refinement_soundness`). Without one a theory may
entail what no value satisfies: a theory with no points satisfying a component's refinements
relates its tuple to any tuple of the same shape, whatever the other components are. -/
structure Theory.ValueReading (Th : Theory) where
  pt : Term → Th.Point
  atom_eval : ∀ v, v.IsVal → ∀ q, Th.atom (pt v) q = (Predicate.eval v q == some (.bool true))
  prim_lit : ∀ v, v.IsVal → ∀ π b, Th.prim (pt v) π b ↔ ∃ l, v.litAt π = some l ∧ l.base = b

/-- A reading's point holds exactly the refinements that evaluate to `true` on its value. -/
theorem Theory.ValueReading.allHold_eq {Th : Theory} (R : Th.ValueReading) {v : Term}
    (hv : v.IsVal) (ps : List Predicate) :
    Predicate.allHold (Th.atom (R.pt v)) ps = Term.refinementsHold ps v := by
  unfold Predicate.allHold Term.refinementsHold
  congr 1
  funext q
  exact Predicate.holds_eval (R.atom_eval v hv) q

/-- An `==` that evaluates to `true` evaluates its operands alike. -/
theorem Predicate.eval_eq_true {v : Term} {x y : Predicate}
    (h : (Predicate.eval v (.binop "eq" x y) == some (.bool true)) = true) :
    ∃ z, Predicate.eval v x = some z ∧ Predicate.eval v y = some z := by
  cases hx : Predicate.eval v x with
  | none => simp [Predicate.eval, hx] at h
  | some zx =>
    cases hy : Predicate.eval v y with
    | none => simp [Predicate.eval, hx, hy] at h
    | some zy =>
      simp [Predicate.eval, hx, hy] at h
      exact ⟨zx, rfl, by simp [h]⟩

/-- An atom `__elem == 𝑙` read at `π` that evaluates to `true` on `v` evaluates its literal as it
does the value at `π`. -/
theorem Predicate.eval_of_elemEquals {v : Term} {a l : Predicate} (hl : a.elemEquals = some l)
    (π : Path) (ha : (Predicate.eval v (a.lift π) == some (.bool true)) = true) :
    l.isLit = true ∧ Predicate.eval v l = Predicate.eval v (.atPath π) := by
  match a, hl with
  | .binop op x y, hl =>
      have hop := Predicate.op_of_elemEquals hl
      subst hop
      dsimp only [Predicate.elemEquals] at hl
      rw [if_pos rfl] at hl
      obtain ⟨z, hx, hy⟩ := Predicate.eval_eq_true ha
      by_cases h1 : (x.isElem && y.isLit) = true
      · rw [if_pos h1] at hl
        cases hl
        rw [Bool.and_eq_true] at h1
        obtain ⟨he, hlit⟩ := h1
        obtain rfl := Predicate.eq_elem_of_isElem he
        exact ⟨hlit, by rw [← Predicate.lift_of_isLit hlit π]; exact hy.trans hx.symm⟩
      · rw [if_neg h1] at hl
        by_cases h2 : (y.isElem && x.isLit) = true
        · rw [if_pos h2] at hl
          cases hl
          rw [Bool.and_eq_true] at h2
          obtain ⟨he, hlit⟩ := h2
          obtain rfl := Predicate.eq_elem_of_isElem he
          exact ⟨hlit, by rw [← Predicate.lift_of_isLit hlit π]; exact hx.trans hy.symm⟩
        · rw [if_neg h2] at hl
          exact nomatch hl

/-- Two literals that evaluate alike are one literal. -/
theorem Predicate.eq_of_eval_lit {v : Term} {l l' : Predicate} (hl : l.isLit = true)
    (hl' : l'.isLit = true) (h : Predicate.eval v l = Predicate.eval v l') : l = l' := by
  cases l <;> cases l' <;> simp_all [Predicate.isLit, Predicate.eval]

/-- A bound `__elem < 𝑛` read at `π` evaluates to `true` on `v` exactly where the value at `π` is
an integer below `𝑛`. -/
theorem Predicate.eval_of_elemBelow {v : Term} {a : Predicate} {n : Int}
    (h : a.elemBelow = some n) (π : Path) :
    (Predicate.eval v (a.lift π) == some (.bool true)) = true ↔
      ∃ k, Predicate.eval v (.atPath π) = some (.int k) ∧ k < n := by
  match a, h with
  | .binop op x y, h =>
      dsimp only [Predicate.elemBelow] at h
      by_cases hl : op = "lt"
      · rw [if_pos hl] at h
        subst hl
        by_cases hx : x.isElem = true
        · rw [if_pos hx] at h
          obtain rfl := Predicate.eq_elem_of_isElem hx
          cases y <;> cases h
          simp only [Predicate.lift]
          constructor
          · intro he
            cases hve : Predicate.eval v (.atPath π) with
            | none => simp_all [Predicate.eval]
            | some z => cases z <;> simp_all [Predicate.eval]
          · rintro ⟨k, hk, hkn⟩
            simp_all [Predicate.eval]
        · rw [if_neg hx] at h
          exact nomatch h
      · rw [if_neg hl] at h
        by_cases hg : op = "gt"
        · rw [if_pos hg] at h
          subst hg
          by_cases hy : y.isElem = true
          · rw [if_pos hy] at h
            obtain rfl := Predicate.eq_elem_of_isElem hy
            cases x <;> cases h
            simp only [Predicate.lift]
            constructor
            · intro he
              cases hve : Predicate.eval v (.atPath π) with
              | none => simp_all [Predicate.eval]
              | some z => cases z <;> simp_all [Predicate.eval]
            · rintro ⟨k, hk, hkn⟩
              simp_all [Predicate.eval]
          · rw [if_neg hy] at h
            exact nomatch h
        · rw [if_neg hg] at h
          exact nomatch h

/-- Reading each atom by its evaluation on a value is coherent at every path: the value at a path
equals at most one literal, and an integer below `𝑚` is below every `𝑛 ≥ 𝑚`. -/
theorem Predicate.pathCoherent_eval (v : Term) :
    PathCoherent fun q => Predicate.eval v q == some (.bool true) := fun π =>
  { equals := fun hl hl' ha hb => by
      obtain ⟨hlit, he⟩ := Predicate.eval_of_elemEquals hl π ha
      obtain ⟨hlit', he'⟩ := Predicate.eval_of_elemEquals hl' π hb
      exact Predicate.eq_of_eval_lit hlit hlit' (he.trans he'.symm)
    below := fun hm hn hmn ha => by
      obtain ⟨k, hk, hkm⟩ := (Predicate.eval_of_elemBelow hm π).mp ha
      exact (Predicate.eval_of_elemBelow hn π).mpr ⟨k, hk, Int.lt_of_lt_of_le hkm hmn⟩ }

/-- The free theory reads every value: the point assigning each atom its evaluation, with the
integer at each path where the value there is an integer literal, which the comparison atoms read,
and each other primitive base at the paths holding a literal of it. -/
def Theory.free.valueReading : Theory.free.ValueReading where
  pt v := ⟨(fun q => Predicate.eval v q == some (.bool true),
    fun π => (v.litAt π).bind Lit.intValue,
    fun π b => (v.litAt π).any fun l => l.base == b), (Predicate.pathCoherent_eval v).readIn _⟩
  atom_eval v _ q := by
    show Predicate.readIn (fun q => Predicate.eval v q == some (.bool true))
      (fun π => (v.litAt π).bind Lit.intValue) q = _
    simp only [Predicate.readIn]
    cases hb : q.boundIn (fun π => (v.litAt π).bind Lit.intValue) with
    | none => rfl
    | some b =>
        simp only [Option.getD_some]
        unfold Predicate.boundIn at hb
        cases hp : q.boundPath with
        | none => simp [hp] at hb
        | some pn =>
            obtain ⟨π, n⟩ := pn
            rw [hp] at hb
            cases hm : (v.litAt π).bind Lit.intValue with
            | none => simp [hm] at hb
            | some m =>
                have hl : v.litAt π = some (.int m) := by
                  cases hl' : v.litAt π with
                  | none => simp [hl'] at hm
                  | some l => cases l <;> simp_all [Lit.intValue]
                simp only [hm, Option.map_some, Option.some.injEq] at hb
                subst hb
                obtain ⟨op, x, y, rfl⟩ : ∃ op x y, q = .binop op x y := by
                  cases q <;> first | exact ⟨_, _, _, rfl⟩ | exact nomatch hp
                dsimp only [Predicate.boundPath] at hp
                by_cases hlg : op = "lt" ∨ op = "ge"
                · rw [if_pos hlg] at hp
                  obtain ⟨k, rfl⟩ : ∃ k, y = .litInt k := by
                    cases y <;> first | exact ⟨_, rfl⟩ | exact nomatch hp
                  cases he : x.asPath with
                  | none => simp [he] at hp
                  | some σ =>
                      simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
                      obtain ⟨rfl, rfl⟩ := hp
                      have hev := Predicate.eval_of_asPath (v := v) he
                      rcases hlg with rfl | rfl
                      · simp only [Predicate.isLt, Predicate.eval, hev, hl, decide_true,
                          Bool.true_or, if_true]
                        generalize decide (m < k) = d
                        cases d <;> rfl
                      · simp only [Predicate.isLt, Predicate.eval, hev, hl]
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
                    cases he : y.asPath with
                    | none => simp [he] at hp
                    | some σ =>
                        simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
                        obtain ⟨rfl, rfl⟩ := hp
                        have hev := Predicate.eval_of_asPath (v := v) he
                        simp only [Predicate.isLt, Predicate.eval, hev, hl, decide_true,
                          Bool.or_true, if_true, gt_iff_lt]
                        generalize decide (m < k) = d
                        cases d <;> rfl
                  · rw [if_neg hg] at hp
                    exact nomatch hp
  prim_lit v _ π b := by
    simp only [Theory.free]
    split
    · rename_i hbi
      subst hbi
      cases hl : v.litAt π with
      | none => simp
      | some l => cases l <;> simp [Lit.intValue, Lit.base]
    · cases hl : v.litAt π with
      | none => simp
      | some l => simp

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
