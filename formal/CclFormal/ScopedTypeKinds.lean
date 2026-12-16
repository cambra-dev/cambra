import CclFormal.TypeKind

namespace CclFormal

/-- Reference zero names the last declaration in the scope. -/
inductive ScopedTy (depth : Nat) where
  | concrete (ty : Ty)
  | reference (index : Fin depth)
  | refined (base : ScopedTy depth) (predicates : List Predicate)
  | pair (left right : ScopedTy depth)
  | field (name : String) (value : ScopedTy depth)
  | function (kind : FunKind) (domain codomain : ScopedTy depth)
deriving Repr, DecidableEq

abbrev ScopedKind (depth : Nat) := TypeKind (ScopedTy depth)
abbrev TypeAssignment (depth : Nat) := Fin depth → Ty
abbrev TypeSubstitution (source target : Nat) := Fin source → ScopedTy target

def Ty.addRefinements (ty : Ty) (predicates : List Predicate) : Ty :=
  if predicates.isEmpty then ty
  else .refined ty.peel.1 (ty.peel.2 ++ predicates).eraseDups

def ScopedTy.evaluate (assignment : TypeAssignment depth) : ScopedTy depth → Ty
  | .concrete ty => ty
  | .reference index => assignment index
  | .refined base predicates => (base.evaluate assignment).addRefinements predicates
  | .pair left right => .tuple [left.evaluate assignment, right.evaluate assignment]
  | .field name value => .record [(name, value.evaluate assignment)]
  | .function kind domain codomain =>
      .fn none kind (domain.evaluate assignment) (codomain.evaluate assignment)

def ScopedTy.substitute (substitution : TypeSubstitution source target) :
    ScopedTy source → ScopedTy target
  | .concrete ty => .concrete ty
  | .reference index => substitution index
  | .refined base predicates => .refined (base.substitute substitution) predicates
  | .pair left right => .pair (left.substitute substitution) (right.substitute substitution)
  | .field name value => .field name (value.substitute substitution)
  | .function kind domain codomain =>
      .function kind (domain.substitute substitution) (codomain.substitute substitution)

def TypeSubstitution.evaluate (substitution : TypeSubstitution source target)
    (assignment : TypeAssignment target) : TypeAssignment source :=
  fun index => (substitution index).evaluate assignment

theorem ScopedTy.evaluate_substitution (ty : ScopedTy source)
    (substitution : TypeSubstitution source target) (assignment : TypeAssignment target) :
    (ty.substitute substitution).evaluate assignment =
      ty.evaluate (substitution.evaluate assignment) := by
  induction ty <;> simp [substitute, evaluate, TypeSubstitution.evaluate, *]

def ScopedKind.evaluate (kind : ScopedKind depth) (assignment : TypeAssignment depth) : TypeKind :=
  kind.mapTypes (ScopedTy.evaluate assignment)

def ScopedKind.substitute (kind : ScopedKind source) (substitution : TypeSubstitution source target) :
    ScopedKind target :=
  kind.mapTypes (ScopedTy.substitute substitution)

theorem ScopedKind.evaluate_substitution (kind : ScopedKind source)
    (substitution : TypeSubstitution source target) (assignment : TypeAssignment target) :
    (kind.substitute substitution).evaluate assignment =
      kind.evaluate (substitution.evaluate assignment) := by
  simp only [substitute, evaluate, TypeKind.mapTypes_compose]
  apply congrArg (fun f => kind.mapTypes f)
  funext ty
  exact ty.evaluate_substitution substitution assignment

def TypeAssignment.extend (assignment : TypeAssignment depth) (ty : Ty) :
    TypeAssignment (depth + 1) := Fin.cases ty assignment

def TypeAssignment.earlier (assignment : TypeAssignment (depth + 1)) : TypeAssignment depth :=
  fun i => assignment i.succ

@[simp] theorem TypeAssignment.earlier_extend (assignment : TypeAssignment depth) (ty : Ty) :
    (assignment.extend ty).earlier = assignment := by
  funext i
  simp [earlier, extend]

@[simp] theorem TypeAssignment.extend_zero (assignment : TypeAssignment depth) (ty : Ty) :
    assignment.extend ty 0 = ty := by simp [extend]

theorem TypeAssignment.extend_prefix (assignment : TypeAssignment (depth + 1)) :
    assignment.earlier.extend (assignment 0) = assignment := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [extend, earlier]

def ScopedTy.weaken (ty : ScopedTy depth) : ScopedTy (depth + 1) :=
  ty.substitute (fun i => .reference i.succ)

theorem ScopedTy.evaluate_weaken (ty : ScopedTy depth) (ρ : TypeAssignment (depth + 1)) :
    ty.weaken.evaluate ρ = ty.evaluate ρ.earlier :=
  ty.evaluate_substitution (fun i => .reference i.succ) ρ

def TypeSubstitution.extend (substitution : TypeSubstitution source target)
    (value : ScopedTy target) : TypeSubstitution (source + 1) target :=
  Fin.cases value substitution

theorem TypeSubstitution.evaluate_extend (substitution : TypeSubstitution source target)
    (value : ScopedTy target) (assignment : TypeAssignment target) :
    (substitution.extend value).evaluate assignment =
      (substitution.evaluate assignment).extend (value.evaluate assignment) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [extend, evaluate, TypeAssignment.extend]

def TypeSubstitution.lift (substitution : TypeSubstitution source target) :
    TypeSubstitution (source + 1) (target + 1) :=
  TypeSubstitution.extend (fun i => (substitution i).weaken) (.reference 0)

theorem TypeSubstitution.evaluate_lift (substitution : TypeSubstitution source target)
    (assignment : TypeAssignment (target + 1)) :
    substitution.lift.evaluate assignment =
      (substitution.evaluate assignment.earlier).extend (assignment 0) := by
  unfold lift
  rw [evaluate_extend]
  congr 1
  funext i
  exact (substitution i).evaluate_weaken assignment

inductive ClassifierScope : Nat → Type where
  | empty : ClassifierScope 0
  | extend (earlier : ClassifierScope depth) (kind : ScopedKind depth) : ClassifierScope (depth + 1)

def ClassifierScope.Admits : ClassifierScope depth → TypeAssignment depth → Prop
  | .empty, _ => True
  | .extend earlier kind, assignment =>
      earlier.Admits assignment.earlier ∧
        CclFormal.Admits (kind.evaluate assignment.earlier) (assignment 0)

theorem ClassifierScope.admits_extension (scope : ClassifierScope depth) (kind : ScopedKind depth)
    (assignment : TypeAssignment depth) (ty : Ty) :
    (scope.extend kind).Admits (assignment.extend ty) ↔
      scope.Admits assignment ∧ CclFormal.Admits (kind.evaluate assignment) ty := by
  simp [Admits]

def ClassifierScope.AdmitsType (scope : ClassifierScope depth) (ty : ScopedTy depth)
    (kind : ScopedKind depth) : Prop :=
  ∀ assignment, scope.Admits assignment →
    CclFormal.Admits (kind.evaluate assignment) (ty.evaluate assignment)

def ClassifierScope.ContainedIn (scope : ClassifierScope depth) (lhs rhs : ScopedKind depth) : Prop :=
  ∀ assignment, scope.Admits assignment →
    CclFormal.ContainedIn (lhs.evaluate assignment) (rhs.evaluate assignment)

def TypeSubstitution.Respects (substitution : TypeSubstitution source target)
    (original : ClassifierScope source) (result : ClassifierScope target) : Prop :=
  ∀ assignment, result.Admits assignment → original.Admits (substitution.evaluate assignment)

theorem ClassifierScope.substitute_admission {original : ClassifierScope source}
    {result : ClassifierScope target} {substitution : TypeSubstitution source target}
    {ty : ScopedTy source} {kind : ScopedKind source}
    (respects : substitution.Respects original result) (admitted : original.AdmitsType ty kind) :
    result.AdmitsType (ty.substitute substitution) (kind.substitute substitution) := by
  intro assignment valid
  rw [ScopedKind.evaluate_substitution, ScopedTy.evaluate_substitution]
  exact admitted _ (respects assignment valid)

theorem ClassifierScope.substitute_containment {original : ClassifierScope source}
    {result : ClassifierScope target} {substitution : TypeSubstitution source target}
    {lhs rhs : ScopedKind source}
    (respects : substitution.Respects original result) (contained : original.ContainedIn lhs rhs) :
    result.ContainedIn (lhs.substitute substitution) (rhs.substitute substitution) := by
  intro assignment valid
  rw [ScopedKind.evaluate_substitution, ScopedKind.evaluate_substitution]
  exact contained _ (respects assignment valid)

theorem TypeSubstitution.respects_lift {original : ClassifierScope source}
    {result : ClassifierScope target} {substitution : TypeSubstitution source target}
    (respects : substitution.Respects original result) (kind : ScopedKind source) :
    substitution.lift.Respects (original.extend kind) (result.extend (kind.substitute substitution)) := by
  intro assignment valid
  rw [evaluate_lift, ClassifierScope.admits_extension]
  change result.Admits assignment.earlier ∧
    CclFormal.Admits ((kind.substitute substitution).evaluate assignment.earlier) (assignment 0) at valid
  rw [ScopedKind.evaluate_substitution] at valid
  exact ⟨respects _ valid.1, valid.2⟩

theorem TypeSubstitution.respects_argument {original : ClassifierScope source}
    {result : ClassifierScope target} {substitution : TypeSubstitution source target}
    {kind : ScopedKind source} {value : ScopedTy target}
    (respects : substitution.Respects original result)
    (admitted : result.AdmitsType value (kind.substitute substitution)) :
    (substitution.extend value).Respects (original.extend kind) result := by
  intro assignment valid
  rw [evaluate_extend, ClassifierScope.admits_extension]
  refine ⟨respects _ valid, ?_⟩
  have h := admitted assignment valid
  rwa [ScopedKind.evaluate_substitution] at h

theorem ClassifierScope.singleton_witness_read_evaluates
    (earlier : ClassifierScope depth) (candidate : ScopedTy depth)
    (assignment : TypeAssignment (depth + 1))
    (valid : (earlier.extend (.candidates [candidate])).Admits assignment) :
    (ScopedTy.reference 0).evaluate assignment = candidate.weaken.evaluate assignment := by
  rw [ScopedTy.evaluate, ScopedTy.evaluate_weaken]
  have member : CclFormal.Admits (.candidates [candidate.evaluate assignment.earlier])
    (assignment 0) := valid.2
  cases member with
  | candidates present => simpa using present

theorem ClassifierScope.filtered_singleton_witness_read_evaluates
    (earlier : ClassifierScope depth) (candidate : ScopedTy depth)
    (assignment : TypeAssignment (depth + 1)) (predicates : List Predicate)
    (valid : (earlier.extend (.candidates [candidate])).Admits assignment) :
    (ScopedTy.refined (.reference 0) predicates).evaluate assignment =
      (ScopedTy.refined candidate.weaken predicates).evaluate assignment := by
  simp only [ScopedTy.evaluate, ← earlier.singleton_witness_read_evaluates candidate assignment valid]

/-- A nonempty filter remains on a witness when its domain is substituted. -/
theorem filtered_witness_substitution_excludes_dense_ranges (substitution : TypeSubstitution source target)
    (assignment : TypeAssignment target) (index : Fin source)
    (predicates : List Predicate) (nonempty : predicates ≠ []) :
    ¬ CclFormal.Admits .uintRanges
      (((ScopedTy.refined (.reference index) predicates).substitute substitution).evaluate assignment) := by
  rw [ScopedTy.evaluate_substitution]
  intro admitted
  cases predicates with
  | nil => exact nonempty rfl
  | cons p ps =>
      simp only [ScopedTy.evaluate, Ty.addRefinements, List.isEmpty_cons, Bool.false_eq_true,
        if_false] at admitted
      cases admitted

end CclFormal
