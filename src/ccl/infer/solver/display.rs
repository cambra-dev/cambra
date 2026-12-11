//! Presentation of inferred polymorphic types.

use super::Solver;
use crate::ccl::ty::PolyType;
use crate::ccl::{Level, Type};
use std::rc::Rc;

/// The inferred scheme for a diagnostic about a live type.
pub fn poly_for_display(solver: &mut Solver, ty: &Type, cutoff: Level) -> Option<PolyType> {
    if let Type::Poly(poly) = ty {
        return Some((**poly).clone());
    }
    super::presentation::inferred_type(solver, ty, cutoff, None)
}

/// Spell a set of native requirements already selected by the checker. Failure
/// to render the enclosing type never suppresses the diagnostic.
pub(in crate::ccl::infer) fn requirements_for_display(
    solver: &mut Solver,
    ty: &Type,
    cutoff: Level,
    requirements: &[(
        Rc<super::traits::TraitObligation>,
        crate::ccl::ty::TraitRequirement,
    )],
) -> String {
    let poly = super::presentation::inferred_type(solver, ty, cutoff, Some(requirements))
        .unwrap_or_else(|| PolyType {
            subtypes: Vec::new(),
            result_barriers: Vec::new(),
            memberships: Vec::new(),
            function_kinds: Default::default(),
            capability_scheme: Default::default(),
            params: Vec::new(),
            body: ty.clone(),
            requires: requirements
                .iter()
                .map(|(_, r)| Rc::new(r.clone()))
                .collect(),
        });
    poly.requires_text(crate::ccl::chl_print::chl_type)
        .join(", ")
}
