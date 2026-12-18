//! Queries over type classifiers. Each conjunction constrains one candidate type.

use super::Solver;
use crate::ccl::ty::{FunBinder, FunKind, TypeKind, Witness, WitnessId};
use crate::ccl::{BaseType, Type};
use intervalsets::ops::{Difference, Intersection};
use intervalsets::{Interval, IntervalSet, MaybeEmpty};
use std::ops::ControlFlow;

/// Whether the first type is below the second, and with the flag set whether the edge is
/// lossless (`src/ccl/design/type-inference.md`, "Lossless edges").
type SubtypeCheck<'a> = dyn FnMut(&mut Solver, &Type, &Type, bool) -> Option<bool> + 'a;

/// The evidence a classifier supplies about the comparison type of its members: a type every
/// member's values embed in, each value staying distinct.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum ComparisonType {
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
    witness_comparison_types: Vec<(WitnessId, Type)>,
    /// The comparison type of a range: `Int`, or a representative range where the query is
    /// for how keys are held ([`Self::reading_ranges_as`]).
    ranges_as: Type,
}

impl<'a> Query<'a> {
    pub(super) fn new(solver: &'a mut Solver, below: &'a mut SubtypeCheck<'a>) -> Self {
        Self {
            solver,
            below,
            witness_comparison_types: Vec::new(),
            ranges_as: Type::Base(BaseType::Int),
        }
    }

    /// This query, with every range compared at `ranges_as` rather than at `Int`.
    pub(super) fn reading_ranges_as(self, ranges_as: Type) -> Self {
        Self { ranges_as, ..self }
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

    pub(super) fn kind_comparison_type(&mut self, kind: &TypeKind) -> ComparisonType {
        let mut comparison = ComparisonType::Empty;
        let result = self.visit_comparison_types(kind, &mut |ty| {
            if undecided_type(&ty) {
                return ControlFlow::Break(());
            }
            match &comparison {
                ComparisonType::Empty => comparison = ComparisonType::Uniform(ty),
                ComparisonType::Uniform(held) if held.same_with_witnesses(&ty) => {}
                _ => return ControlFlow::Break(()),
            }
            ControlFlow::Continue(())
        });
        match result {
            ControlFlow::Break(()) => ComparisonType::Undetermined,
            ControlFlow::Continue(()) => comparison,
        }
    }

    pub(super) fn kind_comparison_type_in(
        &mut self,
        kind: &TypeKind,
        witnesses: &[Witness],
    ) -> ComparisonType {
        let outer = self.witness_comparison_types.len();
        self.enter_witnesses(witnesses);
        let comparison = self.kind_comparison_type(kind);
        self.witness_comparison_types.truncate(outer);
        comparison
    }

    /// The comparison types that a comparison must support. A comparison type can still read a
    /// type parameter because the comparison requirement is itself checked in that parameter's
    /// scope.
    pub(super) fn comparison_choices_in(
        &mut self,
        kind: &TypeKind,
        witnesses: &[Witness],
    ) -> Option<Vec<Type>> {
        let outer = self.witness_comparison_types.len();
        self.enter_witnesses(witnesses);
        let mut choices: Vec<Type> = Vec::new();
        let result = self.visit_comparison_types(kind, &mut |ty| {
            if !choices.iter().any(|held| held.same_with_witnesses(&ty)) {
                choices.push(ty);
            }
            ControlFlow::Continue(())
        });
        self.witness_comparison_types.truncate(outer);
        result.is_continue().then_some(choices)
    }

    fn visit_comparison_types(
        &mut self,
        kind: &TypeKind,
        visit: &mut impl FnMut(Type) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        visit_conjunctions(vec![Test::admission(kind)], &mut Vec::new(), &mut |tests| {
            if let Some(members) = finite_candidates(tests) {
                for ty in members {
                    if self.accepts(ty, tests) != Some(false) {
                        visit(self.comparison_type(ty))?;
                    }
                }
                return ControlFlow::Continue(());
            }
            if has_range_bound(tests) {
                return if self.range_lengths(tests).0.is_empty() {
                    ControlFlow::Continue(())
                } else {
                    visit(self.ranges_as.clone())
                };
            }
            match self.fixed_comparison_type(tests) {
                ComparisonType::Empty => ControlFlow::Continue(()),
                ComparisonType::Uniform(ty) => visit(ty),
                ComparisonType::Undetermined => ControlFlow::Break(()),
            }
        })
    }

    fn enter_witnesses(&mut self, witnesses: &[Witness]) -> bool {
        let mut uniform = true;
        for witness in witnesses {
            if let ComparisonType::Uniform(comparison) =
                self.kind_comparison_type(&witness.type_kind())
            {
                self.witness_comparison_types
                    .push((*witness.id(), comparison));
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
            TypeKind::SubtypesOf(bound) => (self.below)(self.solver, ty, bound, false),
            TypeKind::LosslessSubtypesOf(bound) => (self.below)(self.solver, ty, bound, true),
            TypeKind::LosslessSupertypesOf(bound) => (self.below)(self.solver, bound, ty, true),
            TypeKind::Union(_) | TypeKind::Intersection(_) => unreachable!("expected a leaf"),
        };
        admitted.map(|admitted| admitted == test.positive)
    }

    fn accepts(&mut self, ty: &Type, tests: &[Test<'_>]) -> Option<bool> {
        conjunction(tests.iter().map(|test| self.test(ty, *test)))
    }

    /// Whether some type passes every test of the conjunction: `Some(true)` where one does,
    /// `Some(false)` where none does, and `None` where the rules below decide neither.
    ///
    /// [`contains`](Self::contains) reads `Some(false)` as the absence of a counterexample, so
    /// this answers `Some(false)` only from a refutation of every type the admissions accept:
    /// - an exclusion of `Type`, or of a kind the conjunction also admits;
    /// - a finite cover whose every candidate fails a test;
    /// - a range requirement whose possible lengths are empty;
    /// - admissions that fix two different shapes ([`Self::shapes_conflict`]);
    /// - an exclusion of `SubtypesOf(𝑇)` where an upper bound from the admissions is below `𝑇`;
    /// - an exclusion of `LosslessSubtypesOf(𝑇)` where an admission `LosslessSubtypesOf(𝑅)` has
    ///   `𝑅` lossless below `𝑇`, and an exclusion of `LosslessSupertypesOf(𝑇)` where an admission
    ///   `LosslessSupertypesOf(𝑅)` has `𝑇` lossless below `𝑅`: lossless edges compose.
    ///
    /// Without a finite cover or a range requirement, `Some(true)` needs a type that passes every
    /// test: the admissions' joint bound, or the bound of an admission `LosslessSupertypesOf(𝑅)`,
    /// which is its least member.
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
        if self.shapes_conflict(tests) {
            return Some(false);
        }
        let upper_bounds = bound.iter().chain(bounds.iter().copied());
        let admitted = |kind: fn(&TypeKind) -> Option<&Type>| {
            tests
                .iter()
                .filter(|test| test.positive)
                .filter_map(move |test| kind(test.kind))
        };
        for exclude in tests.iter().filter(|test| !test.positive) {
            let refuted = match exclude.kind {
                TypeKind::SubtypesOf(target) => upper_bounds
                    .clone()
                    .any(|upper| (self.below)(self.solver, upper, target, false) == Some(true)),
                TypeKind::LosslessSubtypesOf(target) => admitted(lossless_upper)
                    .any(|upper| (self.below)(self.solver, upper, target, true) == Some(true)),
                TypeKind::LosslessSupertypesOf(target) => admitted(lossless_lower)
                    .any(|lower| (self.below)(self.solver, target, lower, true) == Some(true)),
                _ => false,
            };
            if refuted {
                return Some(false);
            }
        }
        let least = admitted(lossless_lower).cloned().collect::<Vec<_>>();
        bound
            .iter()
            .chain(&least)
            .any(|ty| self.accepts(ty, tests) == Some(true))
            .then_some(true)
    }

    /// Whether the admissions fix two different shapes. A lossless edge keeps a type's
    /// shape: the comparison types of its scalars, the field names of each record, and the width of each tuple.
    /// So every member of `LosslessSubtypesOf(𝑅)` or `LosslessSupertypesOf(𝑅)` has `𝑅`'s
    /// shape, and every member of `SubtypesOf(𝐵)`, for a scalar `𝐵`, has `𝐵`'s comparison type. A
    /// fixed record shape conflicts with an upper bound requiring a field the record lacks.
    fn shapes_conflict(&mut self, tests: &[Test<'_>]) -> bool {
        // Emptiness is the comparison types', where a range is an `Int`.
        let ranges_as = std::mem::replace(&mut self.ranges_as, Type::Base(BaseType::Int));
        let conflict = self.shapes_conflict_at_int(tests);
        self.ranges_as = ranges_as;
        conflict
    }

    fn shapes_conflict_at_int(&mut self, tests: &[Test<'_>]) -> bool {
        let mut held: Vec<Type> = Vec::new();
        for test in tests.iter().filter(|test| test.positive) {
            let ty = match test.kind {
                TypeKind::LosslessSubtypesOf(bound) | TypeKind::LosslessSupertypesOf(bound) => {
                    self.comparison_type(bound)
                }
                TypeKind::SubtypesOf(bound) => match self.comparison_type(bound) {
                    ty @ Type::Base(_) => ty,
                    _ => continue,
                },
                _ => continue,
            };
            if held.iter().any(|old| shapes_differ(old, &ty)) {
                return true;
            }
            held.push(ty);
        }
        held.iter().any(|shape| {
            let Type::Record(fields) = shape else {
                return false;
            };
            subtype_bounds(tests).any(|bound| {
                matches!(bound.peel_refinements(), Type::Record(required)
                if required.iter().any(|(name, _)| {
                    !fields.iter().any(|(held, _)| held == name)
                }))
            })
        })
    }

    /// The comparison type of an upper bound the admissions share. Every member of
    /// `LosslessSubtypesOf(𝑅)` embeds in `𝑅`'s comparison type, and every member of
    /// `SubtypesOf(𝐵)`, for a scalar `𝐵`, has `𝐵`'s comparison type. A lower bound fixes none: its members reach above it.
    fn fixed_comparison_type(&mut self, tests: &[Test<'_>]) -> ComparisonType {
        if self.shapes_conflict(tests) {
            return ComparisonType::Empty;
        }
        let mut held: Option<Type> = None;
        let mut symbolic = None;
        for test in tests.iter().filter(|test| test.positive) {
            let ty = match test.kind {
                TypeKind::LosslessSubtypesOf(bound) => self.comparison_type(bound),
                TypeKind::SubtypesOf(bound) => match self.comparison_type(bound) {
                    ty @ (Type::Base(_) | Type::UIntRange(_)) => ty,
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
                return ComparisonType::Undetermined;
            }
            held = Some(ty);
        }
        held.or(symbolic)
            .map_or(ComparisonType::Undetermined, ComparisonType::Uniform)
    }

    pub(super) fn comparison_type(&mut self, ty: &Type) -> Type {
        self.comparison_type_unsorted(ty).canonical()
    }

    fn comparison_type_unsorted(&mut self, ty: &Type) -> Type {
        match ty.peel_refinements() {
            Type::UIntRange(_) => self.ranges_as.clone(),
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
                match kind.as_ref().map(|kind| self.kind_comparison_type(kind)) {
                    Some(ComparisonType::Uniform(comparison)) => comparison,
                    _ => ty.clone(),
                }
            }
            Type::WitnessRef(id) => self
                .witness_comparison_types
                .iter()
                .rev()
                .find_map(|(w, ty)| (*w == *id).then(|| ty.clone()))
                .unwrap_or_else(|| ty.peel_refinements().clone()),
            Type::WitnessProjection(p) => {
                if let Some(witnesses) = p.term.ty.peel_refinements().sum()
                    && let Some((witness, _)) =
                        witnesses.get(p.position..).and_then(<[_]>::split_first)
                    && let ComparisonType::Uniform(comparison) =
                        self.kind_comparison_type_in(&witness.type_kind(), &witnesses[..p.position])
                {
                    return comparison;
                }
                ty.clone()
            }
            Type::Fun {
                fun_kind,
                domain,
                codomain,
                ..
            } => {
                let mark = self.witness_comparison_types.len();
                let uniform = self.enter_witnesses(fun_kind.witnesses());
                let domain = Box::new(self.comparison_type_unsorted(domain));
                let codomain = Box::new(self.comparison_type_unsorted(codomain));
                self.witness_comparison_types.truncate(mark);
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
                let mut comparison = ty.clone();
                comparison.walk_children_mut(|child| *child = self.comparison_type_unsorted(child));
                comparison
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
        if (self.below)(self.solver, a, b, false) == Some(true) {
            return Some(a.clone());
        }
        if (self.below)(self.solver, b, a, false) == Some(true) {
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
                // A range is above `0..𝑚` exactly when it is at least as long, and above no
                // other scalar.
                TypeKind::LosslessSupertypesOf(bound) => match &**bound {
                    Type::UIntRange(m) => Some(IntervalSet::from(Interval::closed(*m, u64::MAX))),
                    Type::Base(_) => Some(IntervalSet::empty()),
                    ty if different_type_heads(ty, &Type::UIntRange(0)) => {
                        Some(IntervalSet::empty())
                    }
                    _ => None,
                },
                TypeKind::SubtypesOf(bound) | TypeKind::LosslessSubtypesOf(bound) => match &**bound
                {
                    Type::UIntRange(n) => Some(IntervalSet::from(Interval::closed(0, *n))),
                    Type::Base(BaseType::Int) => {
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

/// Whether two comparison types certainly have different shapes ([`Query::shapes_conflict`]): different
/// heads, different scalars, records with different field names, or tuples of different
/// widths, at the top or at a position both list. A variant's arms are not part of its shape,
/// and an open part has every shape.
fn shapes_differ(a: &Type, b: &Type) -> bool {
    match (a, b) {
        (Type::Base(a), Type::Base(b)) => a != b,
        (Type::Record(a), Type::Record(b)) => {
            a.len() != b.len()
                || a.iter()
                    .any(|(name, a)| match b.iter().find(|(n, _)| n == name) {
                        Some((_, b)) => shapes_differ(a, b),
                        None => true,
                    })
        }
        (Type::Tuple(a), Type::Tuple(b)) => {
            a.len() != b.len() || a.iter().zip(b).any(|(a, b)| shapes_differ(a, b))
        }
        _ => different_type_heads(a, b),
    }
}

/// The bound of an admission `LosslessSubtypesOf(𝑅)`.
fn lossless_upper(kind: &TypeKind) -> Option<&Type> {
    match kind {
        TypeKind::LosslessSubtypesOf(bound) => Some(bound),
        _ => None,
    }
}

/// The bound of an admission `LosslessSupertypesOf(𝑅)`.
fn lossless_lower(kind: &TypeKind) -> Option<&Type> {
    match kind {
        TypeKind::LosslessSupertypesOf(bound) => Some(bound),
        _ => None,
    }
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
            (true, TypeKind::SubtypesOf(b) | TypeKind::LosslessSubtypesOf(b)) => Some(&**b),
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
    use crate::ccl::infer::solver::constrain::{
        admits_resolved, contains_resolved, kind_comparison_type,
    };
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
    fn kind_comparison_type_reads_the_whole_intersection() {
        let xy = record(&["x", "y"]);
        let kind = TypeKind::Intersection(vec![
            subtypes(record(&["x"])),
            TypeKind::LosslessSubtypesOf(Box::new(xy.clone())),
        ]);
        assert_eq!(
            kind_comparison_type(&kind, &[]),
            ComparisonType::Uniform(xy)
        );
        let empty = TypeKind::Intersection(vec![
            TypeKind::Enumerated(vec![Type::UIntRange(2)]),
            TypeKind::Enumerated(vec![Type::UIntRange(3)]),
        ]);
        assert_eq!(kind_comparison_type(&empty, &[]), ComparisonType::Empty);
    }

    #[test]
    fn kind_comparison_type_discards_impossible_record_branches() {
        let impossible = TypeKind::Intersection(vec![
            TypeKind::LosslessSubtypesOf(Box::new(record(&["x"]))),
            subtypes(record(&["x", "y"])),
        ]);
        let boolean = Type::Base(BaseType::Bool);
        let kind = TypeKind::Union(vec![
            impossible,
            TypeKind::Enumerated(vec![boolean.clone()]),
        ]);
        assert_eq!(
            kind_comparison_type(&kind, &[]),
            ComparisonType::Uniform(boolean)
        );
    }

    #[test]
    fn kind_comparison_type_keeps_outer_witnesses_in_scope() {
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
                domain: Box::new(crate::interpreter::Extent::all_indices()),
                codomain: Box::new(crate::interpreter::Extent::Base(BaseType::Int)),
            }
        );
    }

    #[test]
    fn kind_membership_keeps_a_witness_filtered_through_a_union() {
        use crate::ccl::{BinOpKind, CompareKind, Lit, Name, TypedExpr};
        let list = Type::list_of(Type::Base(BaseType::Int));
        let witnesses = list.sum().unwrap();
        let int = Type::Base(BaseType::Int);
        let predicate = TypedExpr::binop(
            TypedExpr::var(Name::elem()).with_ty(int.clone()),
            BinOpKind::Compare(CompareKind::NotEquals),
            TypedExpr::lit(Lit::int(1)).with_ty(int),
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
    fn kind_comparison_type_compares_collection_binders_in_scope() {
        let a = Type::list_of(Type::Base(BaseType::Int));
        let b = Type::list_of(Type::Base(BaseType::Int));
        assert!(admits_resolved(
            &mut Solver::new(),
            &a,
            &TypeKind::LosslessSubtypesOf(Box::new(b)),
            &[],
            &NoScope
        ));
    }
}
