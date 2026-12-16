//! The part of a mutable-variable read each use of its value selects.
//!
//! A read takes the variable's whole value where it is mentioned, and what the program then looks
//! at is what it depends on: a component projected from the value, or the value applied at a key,
//! through any `let` that copies it, a source-written one included. The read's region is the
//! union of what its uses select. A use as any other operand takes the value whole, as do a type
//! naming a copy, a place declared from the value, and a copy nothing uses
//! (`src/ccl/design/mutability.md`, "A read requires the parts its uses select").
//!
//! [`Selecting`] is the one walk that applies these rules. Inference drives it as it emits each
//! node, recording each region on the mention's own capabilities (`infer::selection`).
//! Transaction planning drives it over a block to name the entry keys its decision evaluates
//! (`transact_phase::entry_accesses`). The two differ only in what a selection carries
//! ([`Selected`]) and in what demanding one does ([`Selecting::demand`]).

use std::collections::HashMap;

use crate::ccl::{
    Builtin, Expr, Name, ProjKey, TypedBinding, TypedExprNode, place::ParameterMode,
    provenance::NodeId,
};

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
    /// A call of the trait function `function`, whose trait has the collection rule. The call's
    /// value is its operand's where the rule answers its obligation, and a function of the
    /// operand's whole value where an instance does
    /// (`src/ccl/design/type-inference.md`, "A collection is answered off the table").
    Collection(&'a Expr),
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
            TypedExprNode::TraitFn { trait_, .. } if trait_.reads_collections() => {
                Some((argument, Step::Collection(function)))
            }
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

/// What a selection carries: the part of a read's value it names so far.
pub(crate) trait Selected: Clone {
    /// Extend the selection by `step`, a [`Step::Field`], [`Step::Entry`] or [`Step::Checked`].
    /// [`Step::Same`] and [`Step::Collection`] select nothing further.
    fn select(&mut self, step: &Step<'_>);
}

/// A `let` binder holding a copy of a selection, and whether anything has used it.
struct BoundCopy<S> {
    selection: S,
    used: bool,
}

/// What a walk following these rules holds between nodes: the copies the `let`s in scope bind,
/// and the operands whose selections the nodes being walked take, innermost last. A node's
/// selection goes to the node taking it, wherever that node is above it.
pub(crate) struct Selector<S> {
    copies: HashMap<Name, BoundCopy<S>>,
    taking: Vec<(NodeId, Option<S>)>,
}

impl<S> Default for Selector<S> {
    fn default() -> Self {
        Self {
            copies: HashMap::new(),
            taking: Vec::new(),
        }
    }
}

/// A walk that follows a read's selections, as inference and transaction planning do. An
/// implementation supplies its [`Selector`] and what demanding a selection does; the provided
/// methods are the rules.
pub(crate) trait Selecting {
    type Selection: Selected;

    fn selector(&mut self) -> &mut Selector<Self::Selection>;

    /// A use takes `selection` whole.
    fn demand(&mut self, selection: Self::Selection);

    /// `expr` enters the walk: a type naming a copy uses its value whole, and a node selecting
    /// from an operand takes that operand's selection. Returns that operand, for
    /// [`Self::selection_taken`].
    fn enter_selecting(&mut self, expr: &Expr) -> Option<NodeId> {
        if !self.selector().copies.is_empty() {
            let mut named = Vec::new();
            let copies = &mut self.selector().copies;
            expr.walk_type_slots(|ty| {
                for name in crate::ccl::subst::type_free_vars(ty) {
                    if let Some(copy) = copies.get_mut(&name) {
                        copy.used = true;
                        named.push(copy.selection.clone());
                    }
                }
            });
            for selection in named {
                self.demand(selection);
            }
        }
        let operand = selects(expr).map(|(operand, _)| operand.node_id());
        if let Some(operand) = operand {
            self.take_selection(operand);
        }
        operand
    }

    /// Take the selection the node with id `operand` yields.
    fn take_selection(&mut self, operand: NodeId) {
        self.selector().taking.push((operand, None));
    }

    /// The selection taken since the matching [`Self::take_selection`].
    fn selection_taken(&mut self) -> Option<Self::Selection> {
        self.selector()
            .taking
            .pop()
            .expect("a node takes its operand's selection between take_selection and taken")
            .1
    }

    /// `expr` leaves the walk. `began` is the selection it began, at a read's mention or a use of
    /// a copy, and `taken` the one it took from the operand it [`selects`] from, which it extends
    /// by its step. The result goes to the node taking it, or is demanded here.
    fn yield_selection(
        &mut self,
        expr: &Expr,
        began: Option<Self::Selection>,
        taken: Option<Self::Selection>,
    ) {
        debug_assert!(
            began.is_none() || taken.is_none(),
            "a node begins a selection or selects from its operand's, not both"
        );
        let selection = match (began, taken) {
            (Some(began), _) => began,
            (None, Some(mut taken)) => {
                let (_, step) =
                    selects(expr).expect("a node takes a selection only from its operand");
                match step {
                    Step::Same => {}
                    Step::Field(_) | Step::Entry(_) => taken.select(&step),
                    // The `Option` a checked lookup yields holds the entry: nothing selects
                    // further, so the lookup uses it whole.
                    Step::Checked(_) => {
                        taken.select(&step);
                        self.demand(taken);
                        return;
                    }
                    // A call the rule has not answered when it leaves the walk uses its operand
                    // whole.
                    Step::Collection(function) => {
                        if !crate::ccl::infer::solve::answered_by_collection_rule(function) {
                            self.demand(taken);
                            return;
                        }
                    }
                }
                taken
            }
            (None, None) => return,
        };
        let node = expr.node_id();
        match self
            .selector()
            .taking
            .iter_mut()
            .rev()
            .find(|(operand, _)| *operand == node)
        {
            Some((_, taken)) => *taken = Some(selection),
            None => self.demand(selection),
        }
    }

    /// The selection a use of `name` yields, when `name` binds a copy of one.
    fn use_copy(&mut self, name: &Name) -> Option<Self::Selection> {
        let copy = self.selector().copies.get_mut(name)?;
        copy.used = true;
        Some(copy.selection.clone())
    }

    /// Run `f`, walking the body of a `let` of `binding`, with `binding` a copy of `selection`,
    /// the selection its right-hand side yielded. A copy nothing uses reads the whole value, as
    /// its right-hand side did, and a binding that does not copy takes the value whole.
    fn with_copy<R>(
        &mut self,
        binding: &TypedBinding,
        selection: Option<Self::Selection>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let Some(selection) = selection else {
            return f(self);
        };
        if !copies(binding) {
            self.demand(selection);
            return f(self);
        }
        let shadowed = self.selector().copies.insert(
            binding.name.clone(),
            BoundCopy {
                selection,
                used: false,
            },
        );
        let result = f(self);
        let copies = &mut self.selector().copies;
        let copy = copies
            .remove(&binding.name)
            .expect("a copy stays bound over its body");
        if let Some(shadowed) = shadowed {
            copies.insert(binding.name.clone(), shadowed);
        }
        if !copy.used {
            self.demand(copy.selection);
        }
        result
    }
}
