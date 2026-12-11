//! Presentation of inferred polymorphic types.

use super::Solver;
use crate::ccl::ty::PolyType;
use crate::ccl::{Level, Type};
use std::rc::Rc;

/// A polymorphic type retained for presentation, including native residual premises.
#[derive(Debug, Clone, PartialEq)]
pub struct InferredPoly {
    /// The type. Without parameters or premises it is its body alone.
    pub poly: PolyType,
}

impl InferredPoly {
    /// Apply `f` to every type this holds.
    pub fn map_types(&mut self, f: &mut impl FnMut(&mut Type)) {
        self.poly = self.poly.map_types(|ty| {
            let mut ty = ty.clone();
            f(&mut ty);
            ty
        });
    }
}

impl std::fmt::Display for InferredPoly {
    /// In the checker's notation, as [`Display for Type`](Type) writes the `Poly`.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.poly.is_trivial() {
            write!(f, "{}", self.poly.body)
        } else {
            write!(f, "{}", Type::Poly(Rc::new(self.poly.clone())))
        }
    }
}

/// The inferred scheme of `ty` for a diagnostic or a module interface.
pub fn poly_for_display(solver: &mut Solver, ty: &Type, cutoff: Level) -> Option<InferredPoly> {
    if let Type::Poly(poly) = ty
        && poly.has_native_premises()
    {
        return Some(InferredPoly {
            poly: (**poly).clone(),
        });
    }
    super::presentation::inferred_type(solver, ty, cutoff, None).map(|poly| InferredPoly { poly })
}

/// The binding's actual declarations and premises, independent of its original solver.
pub(in crate::ccl::infer) fn scheme_for_display(
    scheme: &super::scheme::PolyScheme,
) -> InferredPoly {
    InferredPoly {
        poly: scheme.polymorphic.as_ref().clone(),
    }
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
