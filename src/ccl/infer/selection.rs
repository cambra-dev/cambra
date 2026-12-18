//! The region a mutable-variable read requires, from the parts of its value the program uses
//! (`crate::ccl::mut_read::selections`).
//!
//! A mention reading a variable begins a [`Selection`]: the variable's whole value, recorded on
//! nothing yet. Emission drives the walk [`Selecting`] provides: a node that selects a part of an
//! operand's value takes the operand's selection as the operand leaves emission, extends it by its
//! step, and yields it in turn, and a `let` that copies its right-hand side binds that selection
//! to its binder. Wherever a selection is used any other way it is demanded: its region is
//! recorded on the mention's own capability variable, since the mention performs the read. A
//! capability variable resolves through its edges when it is read, so a region recorded after the
//! mention left emission reaches every variable the mention's reaches.

use std::rc::Rc;

use crate::ccl::{
    Name,
    capabilities::{Capability, CapabilityVar, Requirement},
    mut_read::selections::{Selected, Selecting, Selector, Step},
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
    /// Whether the selection is a checked lookup's `Option`, holding the entry `region` names.
    in_option: bool,
}

impl Selection {
    pub(super) fn of_variable(var: Rc<CapabilityVar>, name: &Name) -> Self {
        Self {
            var,
            region: name.clone().into(),
            through_reference: false,
            in_option: false,
        }
    }

    pub(super) fn of_reference(var: Rc<CapabilityVar>, region: Footprint) -> Self {
        Self {
            var,
            region,
            through_reference: true,
            in_option: false,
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

impl Selected for Selection {
    fn select(&mut self, step: &Step<'_>) {
        self.region.path.push(match step {
            Step::Same | Step::Collection(_) => return,
            Step::Field(key) => FootprintStep::Field((*key).clone()),
            Step::Entry(key) | Step::Checked(key) => FootprintStep::Index(EvaluatedKey::of(key)),
        });
        self.in_option = matches!(step, Step::Checked(_));
    }

    fn option_payload(&self) -> Option<Self> {
        self.in_option.then(|| Self {
            in_option: false,
            ..self.clone()
        })
    }
}

impl Selecting for InferCtx {
    type Selection = Selection;

    fn selector(&mut self) -> &mut Selector<Selection> {
        &mut self.selector
    }

    /// Record the selection's region on the mention, which performs the read.
    fn demand(&mut self, selection: Selection) {
        self.record_capability_on(
            &selection.var,
            Capability::Requires(selection.requirement()),
        );
    }
}
