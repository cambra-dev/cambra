//! Discharge subtype premises by the ordinary comparison rules.

use super::{family_covers_scope, typed_family_instance_subst};
use crate::ccl::Type;
use crate::ccl::capabilities::{Capabilities, CapabilityPremise, Filter};
use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::constrain::{
    PremiseProof, proof_capabilities, proof_type_node, proves_scheme_subtype,
};
use crate::ccl::infer::solver::held::{Held, HeldVisitor, HoldsSolverState};
use crate::ccl::infer::solver::smt::ScopeEnv;
use crate::ccl::ty::{
    HeldTerm, PolyParam, PolyType, SubtypeRequirement, TypeParamId, cmp_type_for_term,
};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// The proof reads detached types exactly where re-emission would read them.
/// A hole or a written clause needs to be elaborated before it can be compared.
struct Detached {
    valid: bool,
    terms: HashSet<*const HeldTerm>,
}

impl HeldVisitor for Detached {
    fn held(&mut self, held: Held) {
        self.valid &= matches!(held, Held::Capability(v) if v.is_quantified());
    }

    fn type_node(&mut self, ty: &Type) {
        self.valid &= proof_type_node(ty);
    }

    fn trait_premise(&mut self, _: usize) {
        // A held call still reads evidence from its scheme. The detached
        // subtype proof does not resolve that evidence.
        self.valid = false;
    }

    fn enter_capabilities(&mut self, capabilities: &Capabilities) -> bool {
        self.valid &= proof_capabilities(capabilities);
        self.valid
    }

    fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
        self.valid && self.terms.insert(Rc::as_ptr(term))
    }
}

fn detached(relation: &SubtypeRequirement) -> bool {
    let mut walk = Detached {
        valid: true,
        terms: HashSet::new(),
    };
    relation.walk_held(&mut walk);
    walk.valid
}

/// Declaration bounds are premises too. Equality of an entire bound can
/// discharge a repeated requirement even when it contains a written clause
/// which the detached solver cannot elaborate. Holes in two occurrences
/// would be inferred independently.
fn stated(declarations: &HashMap<TypeParamId, &PolyParam>, lower: &Type, upper: &Type) -> bool {
    for (endpoint, other, is_lower) in [(lower, upper, true), (upper, lower, false)] {
        let Type::Param(parameter) = endpoint else {
            continue;
        };
        let Some(p) = declarations.get(&parameter.id) else {
            continue;
        };
        let bounds = if is_lower { &p.upper } else { &p.lower };
        let same = |ty: &Type| cmp_type_for_term(ty, other).is_eq();
        let present =
            (is_lower && p.bound().is_some_and(same)) || bounds.iter().any(|(ty, _)| same(ty));
        if present
            && !other.holds_type(&|ty| match ty {
                Type::Fun { capabilities, .. } => capabilities
                    .clause()
                    .is_some_and(|c| c.open_requires || c.open_causes),
                _ => ty.is_unresolved(),
            })
        {
            return true;
        }
    }
    false
}

struct Proof<'a> {
    comparisons: &'a [SubtypeRequirement],
    capabilities: &'a [CapabilityPremise],
    declarations: &'a HashMap<TypeParamId, &'a PolyParam>,
    by_parameter: &'a HashMap<TypeParamId, Vec<usize>>,
    removed: &'a [bool],
    candidate: usize,
}

impl PremiseProof for Proof<'_> {
    fn comparison(
        &self,
        solver: &mut Solver,
        lower: &Type,
        upper: &Type,
        scope: &dyn ScopeEnv,
    ) -> bool {
        if stated(self.declarations, lower, upper) {
            return true;
        }
        for (actual, other, actual_is_lower) in [(lower, upper, true), (upper, lower, false)] {
            let Some((parameter, _)) = actual.applied_parameter() else {
                continue;
            };
            let Some(sites) = self.by_parameter.get(&parameter.id) else {
                continue;
            };
            for &site in sites {
                if site == self.candidate || self.removed[site] {
                    continue;
                }
                let premise = &self.comparisons[site];
                let (formal, then) = if actual_is_lower {
                    (&premise.lower, &premise.upper)
                } else {
                    (&premise.upper, &premise.lower)
                };
                let Some((parameter, args)) = formal.applied_parameter() else {
                    continue;
                };
                let Some(binders) = premise.pointwise_binders() else {
                    continue;
                };
                if !family_covers_scope(parameter, args, binders) {
                    continue;
                }
                let Some(into) = typed_family_instance_subst(
                    solver,
                    formal,
                    binders,
                    actual,
                    |solver, name, ty| {
                        scope
                            .binder_type(solver, name)
                            .is_some_and(|domain| cmp_type_for_term(&domain, ty).is_eq())
                    },
                ) else {
                    continue;
                };
                if cmp_type_for_term(&into.apply_type_in(solver, then), other).is_eq() {
                    return true;
                }
            }
        }
        false
    }

    fn capability(&self, premise: &CapabilityPremise) -> bool {
        self.capabilities
            .iter()
            .any(|known| match (known, premise) {
                (CapabilityPremise::Flows(a), CapabilityPremise::Flows(b)) => {
                    a.source.uid == b.source.uid
                        && a.target.uid == b.target.uid
                        && a.filter
                            == (Filter {
                                at: a.filter.at,
                                ..Default::default()
                            })
                        && b.filter
                            == (Filter {
                                at: b.filter.at,
                                ..Default::default()
                            })
                }
                _ => known == premise,
            })
    }
}

/// Remove a comparison only when every leaf of its derivation is proved by
/// premises that remain. A removed comparison cannot supply a later proof.
pub(super) fn remove_redundant(solver: &mut Solver, poly: &mut PolyType) -> bool {
    if poly.subtypes.is_empty() {
        return false;
    }
    let declarations = poly.params.iter().map(|p| (p.param.id, p)).collect();
    let by_parameter = std::cell::OnceCell::new();
    let mut removed = vec![false; poly.subtypes.len()];
    for (i, relation) in poly.subtypes.iter().enumerate() {
        if relation.lower.applied_parameter().is_some()
            || relation.upper.applied_parameter().is_some()
        {
            removed[i] = relation.pointwise_binders().is_some()
                && stated(&declarations, &relation.lower, &relation.upper);
            continue;
        }
        if relation.pointwise_binders().is_none() || !detached(relation) {
            // A closed comparison can also stand under an unrelated lexical
            // definition. It needs no assumptions from the current scheme.
            removed[i] = super::proves_unconditional_comparison(solver, relation);
            continue;
        }
        let proof = Proof {
            declarations: &declarations,
            comparisons: &poly.subtypes,
            capabilities: &poly.capability_scheme.premises,
            by_parameter: by_parameter.get_or_init(|| {
                let mut sites = HashMap::<_, Vec<_>>::new();
                for (i, relation) in poly.subtypes.iter().enumerate() {
                    if relation.pointwise_binders().is_none() {
                        continue;
                    }
                    for endpoint in [&relation.lower, &relation.upper] {
                        if let Some((parameter, _)) = endpoint.applied_parameter() {
                            sites.entry(parameter.id).or_default().push(i);
                        }
                    }
                }
                sites
            }),
            removed: &removed,
            candidate: i,
        };
        if proves_scheme_subtype(solver, relation, &proof) {
            removed[i] = true;
        }
    }
    let before = poly.subtypes.len();
    let mut removed = removed.into_iter();
    poly.subtypes.retain(|_| !removed.next().unwrap());
    poly.subtypes.len() != before
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::capabilities::{
        Capability, CapabilitySet, CapabilityVar, Effect, LocatedCapability,
    };
    use crate::ccl::infer::solver::generalize::{indexed_parameter, parameter_at_indices};
    use crate::ccl::infer::solver::scheme::PolyScheme;
    use crate::ccl::infer_var::Telescope;
    use crate::ccl::subst::Subst;
    use crate::ccl::ty::{FunBinder, FunKind, SubtypeContext};
    use crate::ccl::{BaseType, Name};

    #[test]
    fn declared_bounds_prove_only_the_same_fixed_requirement() {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let parameter = crate::ccl::ty::TypeParam::generalized("A", None);
        let a = Type::Param(Rc::clone(&parameter));
        let mut declaration = PolyParam::with_bound(parameter, None, None);
        declaration.lower.push((int.clone(), None));
        let partial = Type::fun(int.clone(), Type::Hole);
        declaration.upper.push((partial.clone(), None));
        let mut scheme = PolyScheme::poly(0, a.clone());
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        poly.params.push(declaration);
        let reverse = SubtypeRequirement::new(a.clone(), int.clone());
        let incomplete = SubtypeRequirement::new(a.clone(), partial);
        poly.subtypes = vec![
            SubtypeRequirement::new(int, a),
            reverse.clone(),
            incomplete.clone(),
        ];
        assert!(remove_redundant(solver, poly));
        assert_eq!(poly.subtypes, [reverse, incomplete]);
    }

    #[rstest::rstest]
    #[case::both(true, true, true)]
    #[case::missing_type(false, true, true)]
    #[case::missing_capability(true, false, true)]
    #[case::extra_quantifier(true, true, false)]
    fn a_function_bound_requires_both_its_result_and_capability_proofs(
        #[case] result: bool,
        #[case] capability: bool,
        #[case] complete_scope: bool,
    ) {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let unit = Type::Tuple(Vec::new());
        let parameter = Name::fresh("formal");
        let mut binders = vec![(parameter, int.clone())];
        let declaration = indexed_parameter("T", 1, &binders);
        let family = parameter_at_indices(Rc::clone(&declaration.param), binders.clone());
        if !complete_scope {
            // A proof quantified over an empty type does not establish the
            // comparison at an actual function parameter.
            binders.push((Name::fresh("empty"), Type::UIntRange(0)));
        }
        let mut bound = SubtypeRequirement::new(unit.clone(), family);
        bound.context = Some(Box::new(SubtypeContext {
            binders,
            lexical: Vec::new(),
            lower: Subst::id(),
            upper: Subst::id(),
            guard: None,
        }));
        let accepted = CapabilityVar::declare(1, Telescope::empty(), Default::default());
        let mut lower = Type::fun(int.clone(), unit.clone());
        let Type::Fun { capabilities, .. } = &mut lower else {
            unreachable!()
        };
        *capabilities = Capabilities::known(CapabilitySet {
            causes: [Effect::AffectWorld].into_iter().collect(),
            ..Default::default()
        });
        let actual = Name::fresh("actual");
        let codomain = parameter_at_indices(
            Rc::clone(&declaration.param),
            vec![(actual.clone(), int.clone())],
        );
        let mut upper =
            Type::fun_binding(FunBinder::Whole(actual), int, codomain, FunKind::Compute);
        let Type::Fun { capabilities, .. } = &mut upper else {
            unreachable!()
        };
        *capabilities = Capabilities::var(Rc::clone(&accepted));
        let comparison = SubtypeRequirement::new(lower, upper);
        let mut scheme = PolyScheme::poly(0, unit);
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        poly.params.push(declaration);
        poly.capability_scheme.parameters.push(Rc::clone(&accepted));
        if result {
            poly.subtypes.push(bound);
        }
        if capability {
            poly.capability_scheme
                .premises
                .push(CapabilityPremise::Contains {
                    owner: accepted,
                    value: LocatedCapability {
                        item: Capability::Causes(Effect::AffectWorld),
                        at: None,
                    },
                });
        }
        poly.subtypes.push(comparison.clone());
        let proved = result && capability && complete_scope;
        assert_eq!(remove_redundant(solver, poly), proved);
        assert_eq!(poly.subtypes.contains(&comparison), !proved);
    }
}
