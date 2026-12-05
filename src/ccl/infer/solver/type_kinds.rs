//! Queries over type classifiers. Each conjunction constrains one candidate type.

use super::Solver;
use crate::ccl::ty::{FunBinder, FunKind, TypeKind, Witness, WitnessId};
use crate::ccl::{BaseType, Type};
use intervalsets::ops::{Difference, Intersection};
use intervalsets::{Interval, IntervalSet, MaybeEmpty};
use std::ops::ControlFlow;

type SubtypeCheck<'a> = dyn FnMut(&mut Solver, &Type, &Type) -> Option<bool> + 'a;

/// The evidence a classifier supplies about the comparison carrier of its members.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Carrier {
    Empty,
    Uniform(Type),
    Undetermined,
}

#[derive(Clone, Copy)]
struct Test<'a> {
    positive: bool,
    kind: &'a TypeKind,
}

impl<'a> Test<'a> {
    fn admission(kind: &'a TypeKind) -> Self {
        Self {
            positive: true,
            kind,
        }
    }

    fn exclusion(kind: &'a TypeKind) -> Self {
        Self {
            positive: false,
            kind,
        }
    }
}

/// Visit one conjunction at a time. A union of admissions and an intersection of exclusions
/// create branches. A conjunction retains every test on its candidate.
fn visit_conjunctions<'a, B>(
    mut pending: Vec<Test<'a>>,
    tests: &mut Vec<Test<'a>>,
    visit: &mut impl FnMut(&[Test<'a>]) -> ControlFlow<B>,
) -> ControlFlow<B> {
    let start = tests.len();
    let result = loop {
        let Some(test) = pending.pop() else {
            break visit(tests);
        };
        match (test.positive, test.kind) {
            (true, TypeKind::Intersection(arms)) | (false, TypeKind::Union(arms)) => {
                pending.extend(arms.iter().map(|kind| Test { kind, ..test }));
            }
            (true, TypeKind::Union(arms)) | (false, TypeKind::Intersection(arms)) => {
                break arms.iter().try_for_each(|kind| {
                    let mut branch = pending.clone();
                    branch.push(Test { kind, ..test });
                    visit_conjunctions(branch, tests, visit)
                });
            }
            _ => tests.push(test),
        }
    };
    tests.truncate(start);
    result
}

pub(super) struct Query<'a> {
    solver: &'a mut Solver,
    below: &'a mut SubtypeCheck<'a>,
    witness_carriers: Vec<(WitnessId, Type)>,
}

impl<'a> Query<'a> {
    pub(super) fn new(solver: &'a mut Solver, below: &'a mut SubtypeCheck<'a>) -> Self {
        Self {
            solver,
            below,
            witness_carriers: Vec::new(),
        }
    }
}

impl Query<'_> {
    /// Establish containment when every conjunction in the counterexample query is empty.
    /// A refutation supplies a member of the source. An unresolved premise is undecided.
    pub(super) fn contains(&mut self, source: &TypeKind, target: &TypeKind) -> Option<bool> {
        let mut undecided = false;
        let counterexample = visit_conjunctions(
            vec![Test::exclusion(target), Test::admission(source)],
            &mut Vec::new(),
            &mut |tests| match self.satisfiable(tests) {
                Some(true) => ControlFlow::Break(()),
                Some(false) => ControlFlow::Continue(()),
                None => {
                    undecided = true;
                    ControlFlow::Continue(())
                }
            },
        );
        match counterexample {
            ControlFlow::Break(()) => Some(false),
            ControlFlow::Continue(()) if undecided => None,
            ControlFlow::Continue(()) => Some(true),
        }
    }

    pub(super) fn carrier(&mut self, kind: &TypeKind) -> Carrier {
        let mut carrier = Carrier::Empty;
        let result = self.visit_carriers(kind, &mut |ty| {
            if undecided_type(&ty) {
                return ControlFlow::Break(());
            }
            match &carrier {
                Carrier::Empty => carrier = Carrier::Uniform(ty),
                Carrier::Uniform(held) if held.same_with_witnesses(&ty) => {}
                _ => return ControlFlow::Break(()),
            }
            ControlFlow::Continue(())
        });
        match result {
            ControlFlow::Break(()) => Carrier::Undetermined,
            ControlFlow::Continue(()) => carrier,
        }
    }

    pub(super) fn carrier_in(&mut self, kind: &TypeKind, witnesses: &[Witness]) -> Carrier {
        let outer = self.witness_carriers.len();
        self.enter_witnesses(witnesses);
        let carrier = self.carrier(kind);
        self.witness_carriers.truncate(outer);
        carrier
    }

    /// The carriers that a comparison must support. A carrier can still read a type parameter
    /// because the comparison requirement is itself checked in that parameter's scope.
    pub(super) fn comparison_choices_in(
        &mut self,
        kind: &TypeKind,
        witnesses: &[Witness],
    ) -> Option<Vec<Type>> {
        let outer = self.witness_carriers.len();
        self.enter_witnesses(witnesses);
        let mut carriers: Vec<Type> = Vec::new();
        let result = self.visit_carriers(kind, &mut |ty| {
            if !carriers.iter().any(|held| held.same_with_witnesses(&ty)) {
                carriers.push(ty);
            }
            ControlFlow::Continue(())
        });
        self.witness_carriers.truncate(outer);
        result.is_continue().then_some(carriers)
    }

    fn visit_carriers(
        &mut self,
        kind: &TypeKind,
        visit: &mut impl FnMut(Type) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        visit_conjunctions(vec![Test::admission(kind)], &mut Vec::new(), &mut |tests| {
            if let Some(members) = finite_candidates(tests) {
                for ty in members {
                    if self.accepts(ty, tests) != Some(false) {
                        visit(self.comparison_carrier(ty))?;
                    }
                }
                return ControlFlow::Continue(());
            }
            if has_range_bound(tests) {
                return if self.range_lengths(tests).0.is_empty() {
                    ControlFlow::Continue(())
                } else {
                    visit(Type::Base(BaseType::UInt))
                };
            }
            match self.fixed_carrier(tests) {
                Carrier::Empty => ControlFlow::Continue(()),
                Carrier::Uniform(ty) => visit(ty),
                Carrier::Undetermined => ControlFlow::Break(()),
            }
        })
    }

    fn enter_witnesses(&mut self, witnesses: &[Witness]) -> bool {
        let mut uniform = true;
        for witness in witnesses {
            if let Carrier::Uniform(carrier) = self.carrier(&witness.type_kind()) {
                self.witness_carriers.push((*witness.id(), carrier));
            } else {
                uniform = false;
            }
        }
        uniform
    }

    fn test(&mut self, ty: &Type, test: Test<'_>) -> Option<bool> {
        let admitted = match test.kind {
            TypeKind::Type => Some(true),
            TypeKind::UIntRanges => {
                if matches!(ty, Type::UIntRange(_)) {
                    Some(true)
                } else if undecided_type(ty) {
                    None
                } else {
                    Some(false)
                }
            }
            TypeKind::Enumerated(members) => {
                if members.iter().any(|d| ty.same_with_witnesses(d)) {
                    Some(true)
                } else if members.iter().any(|member| {
                    !different_type_heads(ty, member)
                        && (undecided_type(ty) || undecided_type(member))
                }) {
                    None
                } else {
                    Some(false)
                }
            }
            TypeKind::SubtypesOf(bound) => (self.below)(self.solver, ty, bound),
            TypeKind::SameCarrierAs(bound) => self.same_carrier(ty, bound),
            TypeKind::RefinementsOf(bound) => {
                let below = (self.below)(self.solver, ty, bound);
                let same = self.same_carrier(ty, bound);
                conjunction([below, same])
            }
            TypeKind::Union(_) | TypeKind::Intersection(_) => unreachable!("expected a leaf"),
        };
        admitted.map(|admitted| admitted == test.positive)
    }

    fn accepts(&mut self, ty: &Type, tests: &[Test<'_>]) -> Option<bool> {
        conjunction(tests.iter().map(|test| self.test(ty, *test)))
    }

    fn satisfiable(&mut self, tests: &[Test<'_>]) -> Option<bool> {
        if tests.iter().any(|test| {
            !test.positive
                && (matches!(test.kind, TypeKind::Type)
                    || tests
                        .iter()
                        .any(|other| other.positive && other.kind.same_classifier(test.kind)))
        }) {
            return Some(false);
        }
        if let Some(members) = finite_candidates(tests) {
            let mut unknown = false;
            for ty in members {
                match self.accepts(ty, tests) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => unknown = true,
                }
            }
            return (!unknown).then_some(false);
        }
        if has_range_bound(tests) {
            let (lengths, exact) = self.range_lengths(tests);
            return if lengths.is_empty() {
                Some(false)
            } else {
                exact.then_some(true)
            };
        }

        let bounds = subtype_bounds(tests).collect::<Vec<_>>();
        let bound = self.joint_bound(&bounds);
        let fixed = self.fixed_carrier(tests);
        if fixed == Carrier::Empty {
            return Some(false);
        }
        let upper_bounds = bound.iter().chain(bounds.iter().copied());
        for exclude in tests.iter().filter(|test| !test.positive) {
            let target = match exclude.kind {
                TypeKind::SubtypesOf(target) => target,
                TypeKind::RefinementsOf(target)
                    if matches!(&fixed, Carrier::Uniform(ty)
                        if self.same_carrier(ty, target) == Some(true)) =>
                {
                    target
                }
                TypeKind::SameCarrierAs(target)
                    if matches!(&fixed, Carrier::Uniform(ty)
                        if self.same_carrier(ty, target) == Some(true)) =>
                {
                    return Some(false);
                }
                _ => continue,
            };
            if upper_bounds
                .clone()
                .any(|upper| (self.below)(self.solver, upper, target) == Some(true))
            {
                return Some(false);
            }
        }
        bound
            .as_ref()
            .filter(|ty| self.accepts(ty, tests) == Some(true))
            .map(|_| true)
    }

    fn fixed_carrier(&mut self, tests: &[Test<'_>]) -> Carrier {
        let mut held: Option<Type> = None;
        let mut symbolic = None;
        for test in tests.iter().filter(|test| test.positive) {
            let ty = match test.kind {
                TypeKind::RefinementsOf(bound) | TypeKind::SameCarrierAs(bound) => {
                    self.comparison_carrier(bound)
                }
                TypeKind::SubtypesOf(bound) => match self.comparison_carrier(bound) {
                    ty @ Type::Base(_) => ty,
                    _ => continue,
                },
                _ => continue,
            };
            if undecided_type(&ty) {
                symbolic.get_or_insert(ty);
                continue;
            }
            if let Some(old) = &held
                && !old.same_with_witnesses(&ty)
            {
                return Carrier::Empty;
            }
            held = Some(ty);
        }
        if let Some(Type::Record(fields)) = &held
            && subtype_bounds(tests).any(|bound| {
                matches!(bound.peel_refinements(), Type::Record(required)
                if required.iter().any(|(name, _)| {
                    !fields.iter().any(|(held, _)| held == name)
                }))
            })
        {
            return Carrier::Empty;
        }
        held.or(symbolic)
            .map_or(Carrier::Undetermined, Carrier::Uniform)
    }

    fn same_carrier(&mut self, a: &Type, b: &Type) -> Option<bool> {
        let a = self.comparison_carrier(a);
        let b = self.comparison_carrier(b);
        if a.same_with_witnesses(&b) {
            Some(true)
        } else if undecided_type(&a) || undecided_type(&b) {
            None
        } else {
            Some(false)
        }
    }

    pub(super) fn comparison_carrier(&mut self, ty: &Type) -> Type {
        self.type_carrier(ty).canonical()
    }

    fn type_carrier(&mut self, ty: &Type) -> Type {
        match ty.peel_refinements() {
            Type::UIntRange(_) => Type::Base(BaseType::UInt),
            ty @ (Type::Param(_) | Type::FamilyApp(_)) => {
                let param = match ty {
                    Type::Param(param) => param,
                    Type::FamilyApp(app) => &app.param,
                    _ => unreachable!(),
                };
                let bound = || {
                    param
                        .bound
                        .as_ref()
                        .map(|ty| TypeKind::SubtypesOf(Box::new(ty.clone())))
                };
                let kind = param.type_kind.as_deref().cloned().or_else(bound);
                match kind.as_ref().map(|kind| self.carrier(kind)) {
                    Some(Carrier::Uniform(carrier)) => carrier,
                    _ => ty.clone(),
                }
            }
            Type::WitnessRef(id) => self
                .witness_carriers
                .iter()
                .rev()
                .find_map(|(w, ty)| (*w == *id).then(|| ty.clone()))
                .unwrap_or_else(|| ty.peel_refinements().clone()),
            Type::WitnessProjection(p) => {
                if let Some(witnesses) = p.term.ty.peel_refinements().sum()
                    && let Some((witness, _)) =
                        witnesses.get(p.position..).and_then(<[_]>::split_first)
                    && let Carrier::Uniform(carrier) =
                        self.carrier_in(&witness.type_kind(), &witnesses[..p.position])
                {
                    return carrier;
                }
                ty.clone()
            }
            Type::Fun {
                fun_kind,
                domain,
                codomain,
                ..
            } => {
                let mark = self.witness_carriers.len();
                let uniform = self.enter_witnesses(fun_kind.witnesses());
                let domain = Box::new(self.type_carrier(domain));
                let codomain = Box::new(self.type_carrier(codomain));
                self.witness_carriers.truncate(mark);
                Type::Fun {
                    binder: FunBinder::None,
                    fun_kind: if uniform && matches!(fun_kind, FunKind::Data(_)) {
                        FunKind::Data(None)
                    } else {
                        fun_kind.clone()
                    },
                    domain,
                    codomain,
                    capabilities: crate::ccl::capabilities::Capabilities::none(),
                }
            }
            ty => {
                let mut carrier = ty.clone();
                carrier.walk_children_mut(|child| *child = self.type_carrier(child));
                carrier
            }
        }
    }

    /// The greatest type below these bounds when the type grammar supplies one.
    fn joint_bound(&mut self, bounds: &[&Type]) -> Option<Type> {
        let (first, tail) = bounds.split_first()?;
        tail.iter()
            .try_fold((*first).clone(), |a, b| self.meet(&a, b))
    }

    fn meet(&mut self, a: &Type, b: &Type) -> Option<Type> {
        if (self.below)(self.solver, a, b) == Some(true) {
            return Some(a.clone());
        }
        if (self.below)(self.solver, b, a) == Some(true) {
            return Some(b.clone());
        }
        let (Type::Record(a), Type::Record(b)) = (a, b) else {
            return None;
        };
        let mut fields = a.clone();
        for (name, ty) in b {
            if let Some((_, old)) = fields.iter_mut().find(|(n, _)| n == name) {
                *old = self.meet(old, ty)?;
            } else {
                fields.push((name.clone(), ty.clone()));
            }
        }
        Some(Type::record(fields))
    }

    /// An upper bound on the lengths in the conjunction. The Boolean records exactness.
    fn range_lengths(&mut self, tests: &[Test<'_>]) -> (IntervalSet<u64>, bool) {
        let mut possible = IntervalSet::from(Interval::closed(0, u64::MAX));
        let mut exact = true;
        for test in tests {
            let range = match test.kind {
                TypeKind::Type | TypeKind::UIntRanges => {
                    Some(IntervalSet::from(Interval::closed(0, u64::MAX)))
                }
                TypeKind::Enumerated(types) if !types.iter().any(undecided_type) => {
                    Some(IntervalSet::new(
                        types
                            .iter()
                            .filter_map(|ty| match ty {
                                Type::UIntRange(n) => Some(Interval::closed(*n, *n)),
                                _ => None,
                            })
                            .collect(),
                    ))
                }
                TypeKind::SameCarrierAs(bound) => match self.comparison_carrier(bound) {
                    Type::Base(BaseType::UInt) => {
                        Some(IntervalSet::from(Interval::closed(0, u64::MAX)))
                    }
                    ty if !undecided_type(&ty) => Some(IntervalSet::empty()),
                    _ => None,
                },
                TypeKind::SubtypesOf(bound) | TypeKind::RefinementsOf(bound) => match &**bound {
                    Type::UIntRange(n) => Some(IntervalSet::from(Interval::closed(0, *n))),
                    Type::Base(BaseType::UInt) => {
                        Some(IntervalSet::from(Interval::closed(0, u64::MAX)))
                    }
                    Type::Base(_) => Some(IntervalSet::empty()),
                    _ => None,
                },
                _ => None,
            };
            match range {
                Some(range) if test.positive => possible = possible.intersection(&range),
                Some(range) => possible = possible.difference(&range),
                None => exact = false,
            }
        }
        (possible, exact)
    }
}

fn different_type_heads(a: &Type, b: &Type) -> bool {
    #[derive(PartialEq)]
    enum Head {
        Scalar,
        Tuple,
        Record,
        Variant,
        Function,
    }
    let head = |ty: &Type| match ty.peel_refinements() {
        Type::Base(_) | Type::UIntRange(_) => Some(Head::Scalar),
        Type::Tuple(_) | Type::DepTuple(_) | Type::OpenTuple(_) => Some(Head::Tuple),
        Type::Record(_) => Some(Head::Record),
        Type::Variant(..) => Some(Head::Variant),
        Type::Fun { .. } => Some(Head::Function),
        _ => None,
    };
    matches!((head(a), head(b)), (Some(a), Some(b)) if a != b)
}

fn conjunction(answers: impl IntoIterator<Item = Option<bool>>) -> Option<bool> {
    let mut open = false;
    for answer in answers {
        match answer {
            Some(false) => return Some(false),
            None => open = true,
            Some(true) => {}
        }
    }
    (!open).then_some(true)
}

fn finite_candidates<'a>(tests: &[Test<'a>]) -> Option<&'a [Type]> {
    tests
        .iter()
        .filter_map(|test| match (test.positive, test.kind) {
            (true, TypeKind::Enumerated(ds)) => Some(ds.as_slice()),
            _ => None,
        })
        .min_by_key(|ds| ds.len())
}

fn subtype_bounds<'a>(tests: &[Test<'a>]) -> impl Iterator<Item = &'a Type> {
    tests
        .iter()
        .filter_map(|test| match (test.positive, test.kind) {
            (true, TypeKind::SubtypesOf(b) | TypeKind::RefinementsOf(b)) => Some(&**b),
            _ => None,
        })
}

fn has_range_bound(tests: &[Test<'_>]) -> bool {
    tests
        .iter()
        .any(|test| test.positive && matches!(test.kind, TypeKind::UIntRanges))
}

pub(super) fn undecided_type(ty: &Type) -> bool {
    crate::ccl::subst::type_contains_infer(ty)
        || ty.holds_type(&|ty| {
            matches!(
                ty,
                Type::Hole
                    | Type::SharedHole(_)
                    | Type::BarrierHole(_)
                    | Type::Undetermined(_)
                    | Type::BoundedHole(_)
                    | Type::Param(_)
                    | Type::FamilyApp(_)
                    | Type::Fun {
                        fun_kind: FunKind::Var(_),
                        ..
                    }
                    | Type::WitnessProjection(_)
            )
        })
        || !crate::ccl::ty::free_witness_refs(ty, &[]).is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::infer::solver::constrain::{admits_resolved, contains_resolved, kind_carrier};
    use crate::ccl::infer::solver::smt::NoScope;

    fn record(fields: &[&str]) -> Type {
        Type::record(
            fields
                .iter()
                .map(|field| ((*field).into(), Type::Base(BaseType::Int)))
                .collect(),
        )
    }

    fn subtypes(ty: Type) -> TypeKind {
        TypeKind::SubtypesOf(Box::new(ty))
    }

    #[test]
    fn kind_containment_combines_record_bounds() {
        let sub = TypeKind::Intersection(vec![subtypes(record(&["x"])), subtypes(record(&["y"]))]);
        let sup = subtypes(record(&["x", "y"]));
        assert!(contains_resolved(
            &mut Solver::new(),
            &sub,
            &sup,
            &[],
            &NoScope
        ));
        assert!(!contains_resolved(
            &mut Solver::new(),
            &subtypes(record(&["x"])),
            &sup,
            &[],
            &NoScope
        ));
    }

    #[test]
    fn kind_containment_checks_coverage_by_a_union() {
        let sub = TypeKind::Intersection(vec![TypeKind::UIntRanges, subtypes(Type::UIntRange(3))]);
        let sup = TypeKind::Union(vec![
            TypeKind::Enumerated(vec![Type::UIntRange(0), Type::UIntRange(1)]),
            TypeKind::Enumerated(vec![Type::UIntRange(2), Type::UIntRange(3)]),
        ]);
        let mut solver = Solver::new();
        assert!(contains_resolved(&mut solver, &sub, &sup, &[], &NoScope));
        assert!(!contains_resolved(
            &mut solver,
            &sub,
            &TypeKind::Enumerated(vec![Type::UIntRange(3)]),
            &[],
            &NoScope
        ));
    }

    #[test]
    fn kind_carrier_reads_the_whole_intersection() {
        let xy = record(&["x", "y"]);
        let kind = TypeKind::Intersection(vec![
            subtypes(record(&["x"])),
            TypeKind::RefinementsOf(Box::new(xy.clone())),
        ]);
        assert_eq!(kind_carrier(&kind, &[]), Carrier::Uniform(xy));
        let empty = TypeKind::Intersection(vec![
            TypeKind::Enumerated(vec![Type::UIntRange(2)]),
            TypeKind::Enumerated(vec![Type::UIntRange(3)]),
        ]);
        assert_eq!(kind_carrier(&empty, &[]), Carrier::Empty);
    }

    #[test]
    fn kind_carrier_discards_impossible_record_branches() {
        let impossible = TypeKind::Intersection(vec![
            TypeKind::RefinementsOf(Box::new(record(&["x"]))),
            subtypes(record(&["x", "y"])),
        ]);
        let boolean = Type::Base(BaseType::Bool);
        let kind = TypeKind::Union(vec![
            impossible,
            TypeKind::Enumerated(vec![boolean.clone()]),
        ]);
        assert_eq!(kind_carrier(&kind, &[]), Carrier::Uniform(boolean));
    }

    #[test]
    fn kind_carrier_keeps_outer_witnesses_in_scope() {
        let int = Type::Base(BaseType::Int);
        let outer = Type::list_of(int.clone()).sum().unwrap()[0].clone();
        let inner = Type::sum_over(
            TypeKind::Enumerated(vec![Type::WitnessRef(*outer.id())]),
            FunBinder::None,
            int,
        );
        let dependent = Type::sum_binding(outer, inner);
        let got = crate::interpreter::operator_conversion::OpConversionContext::new()
            .extent_of(&dependent)
            .unwrap();
        assert_eq!(
            got,
            crate::interpreter::Extent::Function {
                domain: Box::new(crate::interpreter::Extent::Base(BaseType::UInt)),
                codomain: Box::new(crate::interpreter::Extent::Base(BaseType::Int)),
            }
        );
    }

    #[test]
    fn kind_membership_keeps_a_witness_filtered_through_a_union() {
        use crate::ccl::{BinOpKind, CompareKind, Lit, Name, TypedExpr};
        let list = Type::list_of(Type::Base(BaseType::Int));
        let witnesses = list.sum().unwrap();
        let uint = Type::Base(BaseType::UInt);
        let predicate = TypedExpr::binop(
            TypedExpr::var(Name::elem()).with_ty(uint.clone()),
            BinOpKind::Compare(CompareKind::NotEquals),
            TypedExpr::lit(Lit::Int(1)).with_ty(uint),
        )
        .with_ty(Type::Base(BaseType::Bool));
        let filtered = crate::ccl::ccl_utils::refine_with_bare(
            Type::WitnessRef(*witnesses[0].id()),
            &predicate,
        );
        let union = TypeKind::Union(vec![
            TypeKind::UIntRanges,
            TypeKind::Enumerated(vec![Type::Base(BaseType::Int)]),
        ]);
        assert!(!admits_resolved(
            &mut Solver::new(),
            &filtered,
            &union,
            witnesses,
            &NoScope
        ));
    }

    #[test]
    fn kind_candidates_compare_reused_binders_in_each_scope() {
        let list = || Type::list_of(Type::Base(BaseType::Int));
        let repeated = list();
        let reused = Type::Tuple(vec![repeated.clone(), repeated]);
        let fresh = Type::Tuple(vec![list(), list()]);
        for (a, b) in [(&reused, &fresh), (&fresh, &reused)] {
            assert!(admits_resolved(
                &mut Solver::new(),
                a,
                &TypeKind::Enumerated(vec![b.clone()]),
                &[],
                &NoScope,
            ));
        }
    }

    #[test]
    fn kind_candidates_with_one_witness_id_keep_distinct_ranges() {
        let first = Type::sum_over(
            TypeKind::Enumerated(vec![Type::UIntRange(1)]),
            FunBinder::None,
            Type::Base(BaseType::Int),
        );
        let mut second = first.clone();
        let Type::Fun { fun_kind, .. } = &mut second else {
            unreachable!()
        };
        let witness = &mut fun_kind.witnesses_mut()[0];
        *witness = witness.map_types(|_| Type::UIntRange(2));
        let a = Type::record(vec![("f".into(), first)]);
        let b = Type::record(vec![("f".into(), second)]);
        let ak = TypeKind::Enumerated(vec![a]);
        let bk = TypeKind::Enumerated(vec![b.clone()]);
        let sub = TypeKind::Intersection(vec![ak.clone(), TypeKind::Type]);
        let mut solver = Solver::new();
        assert!(!contains_resolved(&mut solver, &sub, &bk, &[], &NoScope));
        let joined = TypeKind::combine(crate::ccl::KindConnective::Union, vec![ak, bk]);
        assert!(admits_resolved(&mut solver, &b, &joined, &[], &NoScope));
    }

    #[test]
    fn kind_membership_solves_the_only_remaining_union_arm() {
        use crate::ccl::infer::solver::{constrain::settle_open_membership, fresh_var};
        let mut solver = Solver::new();
        let field = fresh_var(&mut solver, 1);
        let open = Type::record(vec![("x".into(), field.clone())]);
        let union = TypeKind::Union(vec![
            subtypes(record(&["x"])),
            TypeKind::Enumerated(vec![Type::Base(BaseType::Bool)]),
        ]);
        assert!(settle_open_membership(
            &mut solver,
            &open,
            &union,
            &[],
            &NoScope
        ));
        let Type::Infer(field) = &field else {
            unreachable!()
        };
        assert!(
            field
                .bounds(&solver)
                .upper()
                .iter()
                .any(|bound| bound.ty == Type::Base(BaseType::Int))
        );
    }

    #[test]
    fn kind_carrier_compares_collection_binders_in_scope() {
        let a = Type::list_of(Type::Base(BaseType::Int));
        let b = Type::list_of(Type::Base(BaseType::Int));
        assert!(admits_resolved(
            &mut Solver::new(),
            &a,
            &TypeKind::RefinementsOf(Box::new(b)),
            &[],
            &NoScope
        ));
    }
}
