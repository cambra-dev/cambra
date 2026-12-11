//! Typed consequences of capability inclusion. A Raise(S) that must belong to
//! a finite set of Raise(T) alternatives entails subtyping when only one
//! alternative can admit it. A variable's current lower set is not an upper bound.
use super::{
    Capabilities, Capability, CapabilitySet, CapabilityVar, CapabilityVarId, Effect, Family,
    Filter, Upper, taken_away,
};
use crate::ccl::Type;
use crate::ccl::infer::solver::{ConstrainCache, Solver, constrain_subtype_in, smt::NoScope};
use crate::ccl::subst::type_contains_infer;
use std::collections::HashMap;
use std::rc::Rc;

/// A finite upper approximation of the raised types of a set expression.
/// None denotes an alternative whose raised types are not bounded by a finite list.
fn finite_targets(solver: &mut Solver, set: &CapabilitySet) -> Option<Vec<Type>> {
    if !set.vars.is_empty() {
        return None;
    }
    finite_items(solver, set.items())
}

fn finite_items(
    solver: &mut Solver,
    items: impl IntoIterator<Item = Capability>,
) -> Option<Vec<Type>> {
    let raise = Capability::Every(Family::Raise.top());
    let mut targets = Vec::new();
    for item in items {
        match item {
            Capability::Causes(Effect::Raise(r)) => {
                if !targets.contains(&r.ty) {
                    targets.push(r.ty);
                }
            }
            Capability::Every(_) | Capability::Param(_) if item.may_include(solver, &raise) => {
                return None;
            }
            _ => {}
        }
    }
    Some(targets)
}

fn blocks_all_raises(solver: &mut Solver, filter: &Filter) -> bool {
    let raise = Capability::Every(Family::Raise.top());
    filter.of_causes == Some(false)
        || taken_away(solver, &raise, &filter.except)
        || taken_away(solver, &raise, &filter.stated)
}

/// An upper approximation obtained from the explicit upper and definition
/// relations. Filtering can only remove members, so a source's upper bound
/// also bounds its contribution. No inference variable is resolved.
fn allowed_targets(
    solver: &mut Solver,
    allowed: &Capabilities,
    memo: &mut HashMap<CapabilityVarId, Option<Rc<[Type]>>>,
) -> Option<Rc<[Type]>> {
    if let Some(set) = allowed.known_set() {
        return finite_targets(solver, set).map(Rc::from);
    }
    let var = allowed
        .provided_var()
        .expect("a subset limit is a set or a variable");
    if let Some(answer) = memo.get(&var.uid) {
        return answer.clone();
    }
    // An active cycle does not prove a finite upper approximation.
    memo.insert(var.uid, None);
    let answer = crate::util::ensure_sufficient_stack(|| targets_of_variable(solver, var, memo))
        .map(Rc::from);
    memo.insert(var.uid, answer.clone());
    answer
}

fn targets_of_variable(
    solver: &mut Solver,
    var: &CapabilityVar,
    memo: &mut HashMap<CapabilityVarId, Option<Rc<[Type]>>>,
) -> Option<Vec<Type>> {
    // Each upper is independently necessary. Any finite one gives an upper
    // approximation, even if the variable will receive further contributions.
    for upper in var.uppers(solver) {
        if upper.of_causes
            && let Some(targets) = allowed_targets(solver, &upper.allowed, memo)
        {
            return Some(targets.to_vec());
        }
    }
    if !var.direction_defined(solver, true) || !var.trait_effects(solver).is_empty() {
        return None;
    }
    // A defined set is the union of its generators. Only at such a set is
    // the absence of a generator a fact rather than incomplete inference.
    let mut targets = finite_items(solver, var.own(solver).into_iter().map(|l| l.item))?;
    for edge in var.generating_flows(solver) {
        if edge.target.uid != var.uid || blocks_all_raises(solver, &edge.filter) {
            continue;
        }
        // A typed target must be stated in the recipient's lexical frame.
        // Until that relation has a transported payload, keep it an alternative.
        if edge.source.level(solver) > var.level(solver)
            || edge
                .source
                .telescope
                .iter()
                .any(|n| !var.telescope.contains(n))
        {
            return None;
        }
        let source = allowed_targets(solver, &Capabilities::var(edge.source.clone()), memo)?;
        for ty in source.iter() {
            if !targets.contains(ty) {
                targets.push(ty.clone());
            }
        }
    }
    Some(targets)
}

fn constrain_one(solver: &mut Solver, raised: &Type, upper: &Upper) {
    let Some(targets) = allowed_targets(solver, &upper.allowed, &mut HashMap::new()) else {
        return;
    };
    let mut candidates = Vec::new();
    for ty in targets.iter() {
        if !candidates.contains(ty) {
            candidates.push(ty.clone());
        }
    }
    // Alternatives are removed only by a proof over fixed types. In particular,
    // a currently empty input or a variable type's current resolution proves nothing.
    let fixed = |ty: &Type| {
        !type_contains_infer(ty)
            && !ty.holds_type(&|t| {
                matches!(
                    t,
                    Type::Param(_)
                        | Type::FamilyApp(_)
                        | Type::WitnessRef(_)
                        | Type::CollectionProjection(_)
                        | Type::Hole
                        | Type::SharedHole(_)
                        | Type::BoundedHole(_)
                )
            })
    };
    if fixed(raised) && candidates.len() > 1 {
        let mut remaining = Vec::new();
        for target in candidates {
            if fixed(&target) {
                if super::covers(solver, raised, &target) {
                    return;
                }
                if super::excludes(solver, raised, &target) {
                    continue;
                }
            }
            remaining.push(target);
        }
        candidates = remaining;
    }
    let [target] = candidates.as_slice() else {
        return;
    };
    if type_contains_infer(raised) || type_contains_infer(target) {
        let _ = constrain_subtype_in(
            solver,
            raised,
            target,
            &mut ConstrainCache::new().without_capabilities(),
            &NoScope,
        );
    }
}

impl CapabilityVar {
    /// Deliver the typed consequences of a raise that unconditionally reaches this variable.
    pub(super) fn constrain_raised(&self, solver: &mut Solver, item: &Capability) {
        let Capability::Causes(Effect::Raise(raised)) = item else {
            return;
        };
        for upper in self.uppers(solver).iter().filter(|u| u.of_causes) {
            constrain_one(solver, &raised.ty, upper);
        }
    }

    /// Revisit typed subset consequences at a constraint scope's closing boundary.
    /// A guarded or provisional raise does not entail a subtype constraint.
    pub(crate) fn constrain_definite_raises(&self, solver: &mut Solver) {
        if !self.state(solver).uppers.iter().any(|u| u.of_causes) {
            return;
        }
        for actual in self.resolve(solver, Some(true), true) {
            self.constrain_raised(solver, &actual.item);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::capabilities::{Blame, Every, LocatedCapability, Raised};
    use crate::ccl::infer_var::Telescope;
    use crate::ccl::provenance::NodeId;
    use crate::ccl::{BaseType, InferVar};
    use std::rc::Rc;

    fn record_raise(solver: &mut Solver, v: &Rc<CapabilityVar>, ty: Type) {
        v.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::Raise(Raised::at(NodeId::fresh(), ty))),
                at: None,
            },
        );
    }

    fn limit(allowed: Capabilities) -> Upper {
        Upper {
            allowed,
            of_causes: true,
            of_requires: false,
            forbidden: Default::default(),
            blame: Blame::Signature(None),
        }
    }

    #[rstest::rstest]
    #[case::source_still_open(false, false)]
    #[case::source_excludes_raises(true, true)]
    fn a_parameter_dependent_subset_delivers_only_a_forced_typed_alternative(
        #[case] source_excludes_raises: bool,
        #[case] expected: bool,
    ) {
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let actual = CapabilityVar::fresh(solver, 0, &scope);
        let declared = CapabilityVar::fresh(solver, 0, &scope);
        let parameter = CapabilityVar::fresh(solver, 0, &scope);
        let exception = InferVar::fresh(solver, 0);
        let int = Type::Base(BaseType::Int);
        actual.bound_above(solver, limit(Capabilities::var(Rc::clone(&declared))));
        // Neither the currently empty variable nor partially built declaration
        // is a complete description of what can admit this exception.
        record_raise(solver, &actual, int.clone());
        record_raise(solver, &declared, Type::Infer(Rc::clone(&exception)));
        declared.flows_from(solver, &parameter, Filter::default());
        declared.define_direction(solver, true);
        actual.constrain_definite_raises(solver);
        assert!(exception.bounds(solver).lower().is_empty());
        if source_excludes_raises {
            let without_raises =
                Every::of_direction(true).less(solver, [Capability::Every(Family::Raise.top())]);
            parameter.bound_above(
                solver,
                limit(Capabilities::known(CapabilitySet {
                    tops: [without_raises].into(),
                    ..Default::default()
                })),
            );
        }
        // The bound was installed after the actual raise. The unique alternative
        // becomes provable without replacing the subset by a resolved set.
        actual.constrain_definite_raises(solver);
        assert_eq!(
            exception.bounds(solver).lower().iter().any(|b| b.ty == int),
            expected
        );
    }

    #[test]
    fn a_wildcard_raise_is_an_alternative_to_a_typed_raise() {
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let actual = CapabilityVar::fresh(solver, 0, &scope);
        let exception = InferVar::fresh(solver, 0);
        actual.bound_above(
            solver,
            limit(Capabilities::known(CapabilitySet {
                causes: [Effect::Raise(Raised::at(
                    NodeId::fresh(),
                    Type::Infer(Rc::clone(&exception)),
                ))]
                .into(),
                tops: [Family::Raise.top()].into(),
                ..Default::default()
            })),
        );
        record_raise(solver, &actual, Type::Base(BaseType::Int));
        assert!(exception.bounds(solver).lower().is_empty());
    }

    #[test]
    fn checking_an_unresolved_alternative_does_not_choose_one() {
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let actual = CapabilityVar::fresh(solver, 0, &scope);
        let a = InferVar::fresh(solver, 0);
        let b = InferVar::fresh(solver, 0);
        let allowed = Capabilities::known(CapabilitySet {
            causes: [&a, &b]
                .into_iter()
                .map(|v| Effect::Raise(Raised::at(NodeId::fresh(), Type::Infer(Rc::clone(v)))))
                .collect(),
            ..Default::default()
        });
        actual.bound_above(solver, limit(allowed));
        record_raise(solver, &actual, Type::Base(BaseType::Int));
        let _ = crate::ccl::capabilities::exceeded_uppers(solver, Default::default());
        assert!(a.bounds(solver).lower().is_empty());
        assert!(b.bounds(solver).lower().is_empty());
    }

    #[test]
    fn the_defined_set_and_its_typed_membership_survive_instantiation() {
        use crate::ccl::infer::solver::PolyScheme;
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let actual = CapabilityVar::fresh(solver, 1, &scope);
        let declared = CapabilityVar::fresh(solver, 1, &scope);
        let parameter = CapabilityVar::fresh(solver, 1, &scope);
        let exception = InferVar::fresh(solver, 1);
        let without_raises =
            Every::of_direction(true).less(solver, [Capability::Every(Family::Raise.top())]);
        parameter.bound_above(
            solver,
            limit(Capabilities::known(CapabilitySet {
                tops: [without_raises].into(),
                ..Default::default()
            })),
        );
        record_raise(solver, &declared, Type::Infer(exception));
        declared.flows_from(solver, &parameter, Filter::default());
        declared.define_direction(solver, true);
        actual.bound_above(solver, limit(Capabilities::var(Rc::clone(&declared))));
        let int = Type::Base(BaseType::Int);
        let body = Type::fun(int.clone(), int.clone())
            .with_capabilities(Capabilities::split(actual, declared));
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        let site = NodeId::fresh();
        let instance =
            scheme.instantiate_with_params(solver, 0, &scope, site.into(), &[], Default::default());
        assert!(instance.capability_scheme.emit(solver, site).is_empty());
        let Type::Fun { capabilities, .. } = instance.ty else {
            panic!()
        };
        let (actual, declared) = capabilities.variable_positions().unwrap();
        assert!(declared.defined_directions(solver).1);
        let target = declared
            .own(solver)
            .into_iter()
            .find_map(|c| match c.item {
                Capability::Causes(Effect::Raise(Raised {
                    ty: Type::Infer(v), ..
                })) => Some(v),
                _ => None,
            })
            .expect("the quantified exception type is instantiated");
        assert!(target.bounds(solver).lower().is_empty());
        record_raise(solver, actual, int.clone());
        assert!(target.bounds(solver).lower().iter().any(|b| b.ty == int));
    }

    #[test]
    fn a_guarded_raise_does_not_force_a_type_before_catch_resolution() {
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let source = CapabilityVar::fresh(solver, 0, &scope);
        let actual = CapabilityVar::fresh(solver, 0, &scope);
        let exception = InferVar::fresh(solver, 0);
        actual.bound_above(
            solver,
            limit(Capabilities::known(CapabilitySet {
                causes: [Effect::Raise(Raised::at(
                    NodeId::fresh(),
                    Type::Infer(Rc::clone(&exception)),
                ))]
                .into(),
                ..Default::default()
            })),
        );
        let int = Type::Base(BaseType::Int);
        actual.flows_from(
            solver,
            &source,
            Filter {
                catches: Some(Rc::new(crate::ccl::capabilities::Catch::new(
                    NodeId::fresh(),
                    vec![int.clone()],
                ))),
                ..Default::default()
            },
        );
        record_raise(solver, &source, int);
        actual.constrain_definite_raises(solver);
        assert!(exception.bounds(solver).lower().is_empty());
    }
}
