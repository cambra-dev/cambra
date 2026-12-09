import CclFormal.ScopedTypeKinds

namespace CclFormal

/-- A supplied argument reads the retained declarations before its position. -/
inductive SchemeArguments : Nat → Nat → Type where
  | empty : SchemeArguments 0 0
  | retain (earlier : SchemeArguments source target) : SchemeArguments (source + 1) (target + 1)
  | supply (earlier : SchemeArguments source target) (value : ScopedTy target) :
      SchemeArguments (source + 1) target

def SchemeArguments.substitution : SchemeArguments source target → TypeSubstitution source target
  | .empty => Fin.elim0
  | .retain earlier => earlier.substitution.lift
  | .supply earlier value => earlier.substitution.extend value

def SchemeArguments.remaining : SchemeArguments source target →
    ClassifierScope source → ClassifierScope target
  | .empty, .empty => .empty
  | .retain earlier, .extend original kind =>
      (earlier.remaining original).extend (kind.substitute earlier.substitution)
  | .supply earlier _, .extend original _ => earlier.remaining original

def SchemeArguments.Admissible : SchemeArguments source target → ClassifierScope source → Prop
  | .empty, .empty => True
  | .retain earlier, .extend original _ => earlier.Admissible original
  | .supply earlier value, .extend original kind =>
      earlier.Admissible original ∧
        (earlier.remaining original).AdmitsType value (kind.substitute earlier.substitution)

theorem SchemeArguments.instantiation_respects_classifiers
    {args : SchemeArguments source target} {original : ClassifierScope source}
    (valid : args.Admissible original) :
    args.substitution.Respects original (args.remaining original) := by
  induction args with
  | empty =>
      cases original
      intro assignment _
      trivial
  | retain earlier ih =>
      cases original with
      | extend original kind => exact TypeSubstitution.respects_lift (ih valid) kind
  | supply earlier value ih =>
      cases original with
      | extend original kind => exact TypeSubstitution.respects_argument (ih valid.1) valid.2

theorem SchemeArguments.instantiation_preserves_membership
    {args : SchemeArguments source target} {original : ClassifierScope source}
    {ty : ScopedTy source} {kind : ScopedKind source}
    (valid : args.Admissible original) (member : original.AdmitsType ty kind) :
    (args.remaining original).AdmitsType
      (ty.substitute args.substitution) (kind.substitute args.substitution) :=
  ClassifierScope.substitute_admission (args.instantiation_respects_classifiers valid) member

theorem SchemeArguments.instantiation_preserves_containment
    {args : SchemeArguments source target} {original : ClassifierScope source}
    {lhs rhs : ScopedKind source} (valid : args.Admissible original)
    (contained : original.ContainedIn lhs rhs) :
    (args.remaining original).ContainedIn (lhs.substitute args.substitution)
      (rhs.substitute args.substitution) :=
  ClassifierScope.substitute_containment (args.instantiation_respects_classifiers valid) contained

end CclFormal
