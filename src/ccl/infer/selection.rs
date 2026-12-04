//! The region a mutable-variable read requires, from the parts of its value the program uses
//! (`crate::ccl::mut_read::selections`).
//!
//! A mention reading a variable begins a [`Selection`]: the variable's whole value, recorded on
//! nothing yet. A node that [`selects`] a part of an operand's value takes the operand's selection
//! as the operand leaves emission, extends it by its step, and yields it in turn. A `let` that
//! [`copies`] its right-hand side binds that selection to its binder, and each use of the binder
//! yields it again. Wherever a selection is used any other way it is demanded: its region is
//! recorded on the mention's own capability variable, since the mention performs the read. A
//! capability variable resolves through its edges when it is read, so a region recorded after the
//! mention left emission reaches every variable the mention's reaches.

use std::rc::Rc;

use crate::ccl::{
    Expr, Name, TypedBinding,
    capabilities::{Capability, CapabilityVar, Requirement},
    mut_read::selections::{Step, copies, selects},
    place::{EvaluatedKey, Footprint, FootprintStep},
};

use super::context::InferCtx;

/// A part of a read's value, which a use records on the read's mention when it takes it whole.
#[derive(Clone)]
pub(crate) struct Selection {
    /// The mention's own capability variable.
    var: Rc<CapabilityVar>,
    region: Footprint,
    /// Whether the read is through a reference, whose region is a cell's rather than a
    /// variable's.
    through_reference: bool,
}

impl Selection {
    pub(super) fn of_variable(var: Rc<CapabilityVar>, name: &Name) -> Self {
        Self {
            var,
            region: name.clone().into(),
            through_reference: false,
        }
    }

    pub(super) fn of_reference(var: Rc<CapabilityVar>, region: Footprint) -> Self {
        Self {
            var,
            region,
            through_reference: true,
        }
    }

    fn requirement(&self) -> Requirement {
        if self.through_reference {
            Requirement::read_cell_region(self.region.clone())
        } else {
            Requirement::read_region(self.region.clone())
        }
    }
}

/// A `let` binder holding a copy of a selection.
pub(super) struct Copy {
    selection: Selection,
    used: bool,
}

impl InferCtx {
    /// `expr`, whose rule has run, leaves emission. `began` is the selection its rule began, and
    /// `taken` the one it took from the operand it [`selects`] from, which it extends by its
    /// step. The result goes to the node taking it, or is demanded here.
    pub(super) fn yield_selection(
        &mut self,
        expr: &Expr,
        began: Option<Selection>,
        taken: Option<Selection>,
    ) {
        debug_assert!(
            began.is_none() || taken.is_none(),
            "a node begins a selection or selects from its operand's, not both"
        );
        let selection = match (began, taken) {
            (Some(began), _) => Some(began),
            (None, Some(taken)) => self.step(expr, taken),
            (None, None) => None,
        };
        if let Some(selection) = selection
            && let Some(selection) = self.taking.yield_from(expr.node_id(), selection)
        {
            self.demand(selection);
        }
    }

    /// `selection`, taken from `expr`'s operand, extended by `expr`'s step: none once a checked
    /// lookup has demanded it.
    fn step(&mut self, expr: &Expr, mut selection: Selection) -> Option<Selection> {
        let (_, step) = selects(expr).expect("a node takes a selection only from its operand");
        match step {
            Step::Same => {}
            Step::Field(key) => selection
                .region
                .path
                .push(FootprintStep::Field(key.clone())),
            Step::Entry(key) => selection
                .region
                .path
                .push(FootprintStep::Index(EvaluatedKey::of(key))),
            Step::Checked(key) => {
                selection
                    .region
                    .path
                    .push(FootprintStep::Index(EvaluatedKey::of(key)));
                self.demand(selection);
                return None;
            }
        }
        Some(selection)
    }

    /// A use takes `selection` whole: record its region on the mention, located here.
    pub(super) fn demand(&mut self, selection: Selection) {
        let requirement = selection.requirement();
        self.record_capability_on(&selection.var, Capability::Requires(requirement));
    }

    /// The selection a use of `name` yields, when `name` binds a copy of one.
    pub(super) fn use_copy(&mut self, name: &Name) -> Option<Selection> {
        let copy = self.read_copies.get_mut(name)?;
        copy.used = true;
        Some(copy.selection.clone())
    }

    /// A type naming a copy uses its value whole: demand the selection of each copy a type slot of
    /// `expr` names.
    pub(super) fn demand_copies_in_types(&mut self, expr: &Expr) {
        if self.read_copies.is_empty() {
            return;
        }
        let mut named = Vec::new();
        expr.walk_type_slots(|ty| {
            for name in crate::ccl::subst::type_free_vars(ty) {
                if let Some(copy) = self.read_copies.get_mut(&name) {
                    copy.used = true;
                    named.push(copy.selection.clone());
                }
            }
        });
        for selection in named {
            self.demand(selection);
        }
    }

    /// Run `f`, emitting the body of a `let` of `binding`, with `binding` a copy of `selection`,
    /// the selection its right-hand side yielded. A copy nothing uses reads the whole value, as
    /// its right-hand side did, and a binding that does not copy takes the value whole.
    pub(super) fn with_copy<R>(
        &mut self,
        binding: &TypedBinding,
        selection: Option<Selection>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let Some(selection) = selection else {
            return f(self);
        };
        if !copies(binding) {
            self.demand(selection);
            return f(self);
        }
        let shadowed = self.read_copies.insert(
            binding.name.clone(),
            Copy {
                selection,
                used: false,
            },
        );
        let result = f(self);
        let copy = self
            .read_copies
            .remove(&binding.name)
            .expect("a copy stays bound over its body");
        if let Some(shadowed) = shadowed {
            self.read_copies.insert(binding.name.clone(), shadowed);
        }
        if !copy.used {
            self.demand(copy.selection);
        }
        result
    }
}
