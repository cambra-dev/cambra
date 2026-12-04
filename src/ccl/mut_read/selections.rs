//! The part of a mutable-variable read each use of its value selects.
//!
//! A read takes the variable's whole value where it is mentioned, and what the program then looks
//! at is what it depends on: a component projected from the value, or the value applied at a key,
//! through any `let` that copies it, a source-written one included. The read's region is the
//! union of what its uses select. A use as any other operand takes the value whole, as do a type
//! naming a copy, a place declared from the value, and a copy nothing uses
//! (`src/ccl/design/mutability.md`, "A read requires the parts its uses select").
//!
//! Inference follows these rules as it emits each node, recording the region on the mention's own
//! capabilities (`infer::selection`). Transaction planning follows them over a block to name the
//! entry keys its decision evaluates (`transact_phase::entry_accesses`). [`selects`] and
//! [`copies`] are the rules both apply.

use crate::ccl::{Builtin, Expr, ProjKey, TypedBinding, TypedExprNode, place::ParameterMode};

/// How a node's value is part of the value of the operand [`selects`] names.
pub(crate) enum Step<'a> {
    /// The node's value is its operand's: a `let`'s body.
    Same,
    /// A product's component.
    Field(&'a ProjKey),
    /// The operand applied at a key: an entry of a collection, or a stored function's result
    /// there. A function is written only whole, and a whole write overlaps every key.
    Entry(&'a Expr),
    /// A checked lookup at a key. Its `Option` holds the entry rather than being a part of the
    /// operand, so nothing selects further.
    Checked(&'a Expr),
}

/// The operand whose value `expr`'s value is a part of, and the step that selects it. Every other
/// operand, of `expr` or of any other node, uses its value whole.
pub(crate) fn selects(expr: &Expr) -> Option<(&Expr, Step<'_>)> {
    match &expr.node {
        TypedExprNode::Let { body, .. } => Some((body, Step::Same)),
        TypedExprNode::Apply { function, argument } => match &function.node {
            TypedExprNode::Proj(key) => Some((argument, Step::Field(key))),
            TypedExprNode::Builtin(Builtin::LookupChecked) => match &argument.node {
                TypedExprNode::Tuple(parts) => match parts.as_slice() {
                    [collection, key] => Some((collection, Step::Checked(key))),
                    _ => None,
                },
                _ => None,
            },
            TypedExprNode::Builtin(_) => None,
            _ => Some((function, Step::Entry(argument))),
        },
        _ => None,
    }
}

/// Whether `binding` copies its right-hand side's value, so that a use of the binder selects from
/// that value as the same use of the right-hand side would. A binding that borrows a place, or
/// declares one, does not.
pub(crate) fn copies(binding: &TypedBinding) -> bool {
    binding.parameter_mode == ParameterMode::Value
        && !binding
            .user_annotation
            .as_ref()
            .is_some_and(|annotation| annotation.ty.is_place())
}

/// The operands whose selections the nodes being walked take, innermost last. A node's selection
/// goes to the node taking it, wherever that node is above it, or is demanded where it stands.
pub(crate) struct Taking<S> {
    frames: Vec<(crate::ccl::provenance::NodeId, Option<S>)>,
}

impl<S> Default for Taking<S> {
    fn default() -> Self {
        Self { frames: Vec::new() }
    }
}

impl<S> Taking<S> {
    /// Take the selection the node with id `operand` yields.
    pub(crate) fn take_from(&mut self, operand: crate::ccl::provenance::NodeId) {
        self.frames.push((operand, None));
    }

    /// The selection taken since the matching [`Self::take_from`].
    pub(crate) fn taken(&mut self) -> Option<S> {
        self.frames
            .pop()
            .expect("a node takes its operand's selection between take_from and taken")
            .1
    }

    /// `node` yields `selection`: give it to the node taking it, or return it for the caller to
    /// demand.
    pub(crate) fn yield_from(
        &mut self,
        node: crate::ccl::provenance::NodeId,
        selection: S,
    ) -> Option<S> {
        match self
            .frames
            .iter_mut()
            .rev()
            .find(|(operand, _)| *operand == node)
        {
            Some((_, taken)) => {
                *taken = Some(selection);
                None
            }
            None => Some(selection),
        }
    }
}
