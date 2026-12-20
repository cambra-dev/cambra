//! The part of a mutable-variable read each use of its value selects.
//!
//! A read takes the variable's whole value where it is mentioned, and what the program then looks
//! at is what it depends on: a component projected from the value, or the value applied at a key,
//! through any `let` that copies it, a source-written one included. The read's region is the
//! union of what its uses select. A use as any other operand takes the value whole, as do a type
//! naming a copy, a place declared from the value, and a copy nothing uses
//! (`src/ccl/design/mutability.md`, "A read requires the parts its uses select"). A type naming a
//! copy only in the domain of a membership proposition `(𝑘 : 𝐷)` selects nothing of it: the
//! checked lookup that states the proposition selected what it depends on. A checked lookup's
//! `Option` holds the entry it found, which a `match` whose one arm is `some` reads through that
//! arm's payload ([`Selecting::match_payload`]).
//!
//! [`Selecting`] is the one walk that applies these rules. Inference drives it as it emits each
//! node, recording each region on the mention's own capabilities (`infer::selection`).
//! Transaction planning drives it over a block to name the entry keys its decision evaluates
//! (`transact_phase::entry_accesses`). The two differ only in what a selection carries
//! ([`Selected`]) and in what demanding one does ([`Selecting::demand`]).

use std::collections::{HashMap, HashSet};

use crate::ccl::{
    Branch, Builtin, Expr, Name, Pattern, PatternHead, ProjKey, Type, TypedBinding, TypedExprNode,
    V_SOME, place::ParameterMode, provenance::NodeId,
};

/// How a node's value is part of the value of the operand [`selects`] names.
pub(crate) enum Step<'a> {
    /// The node's value is its operand's: a `let`'s body, or the body of a `match`'s one arm.
    Same,
    /// A product's component.
    Field(&'a ProjKey),
    /// The operand applied at a key: an entry of a collection, or a stored function's result
    /// there. A function is written only whole, and a whole write overlaps every key.
    Entry(&'a Expr),
    /// A checked lookup at a key. Its `Option` holds the entry rather than being a part of the
    /// operand: a `match` whose one arm is `some` reads the entry through that arm's payload
    /// ([`Selecting::match_payload`]), and any other use takes the entry whole.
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
        TypedExprNode::Case { branches, .. } => match branches.as_slice() {
            [branch] => Some((&branch.body, Step::Same)),
            _ => None,
        },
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

/// Call `mention` on each name the terms `ty` holds read outside the domain of a membership
/// proposition `(𝑘 : 𝐷)`.
///
/// Only a checked lookup states a membership proposition, of the key it looked up and the
/// domain of its collection operand (`nominal::lookup_checked_refinement`). The proposition
/// observes whether `𝑘` is present in that operand. The lookup is a node of the walk, and its
/// operand's reads select the entry at `𝑘` or more, so the domain needs no selection of its own.
/// A name bound inside `ty` is reported too; no copy's binder is bound there, since names are
/// unique.
///
/// A checked lookup `(𝑐, 𝑘) ▷ lookup?` that a type holds is read the same way. The facts a type
/// states of it, `ctor_is(some)` and `ctor_payload(some)`, are the membership proposition of
/// `𝑘` in `𝑐` and the entry it proves present. Such a type stands on the term whose value it
/// describes, the checked read lowering binds beside a write through an entry (`m[k]!.f := v`)
/// say, and that term's lookup is the node of the walk that selects the entry.
fn type_mentions(
    ty: &Type,
    seen: &mut HashSet<*const crate::ccl::TypedExpr>,
    mention: &mut dyn FnMut(&Name),
) {
    ty.walk_held_terms(&mut |term| {
        if seen.insert(std::rc::Rc::as_ptr(term)) {
            term_mentions(term, seen, mention);
        }
    });
}

/// The key `𝑘` of `(𝑐, 𝑘) ▷ lookup?` with `𝑐` a name.
fn checked_lookup_key(term: &Expr) -> Option<&Expr> {
    let TypedExprNode::Apply { function, argument } = &term.node else {
        return None;
    };
    if !matches!(
        function.node,
        TypedExprNode::Builtin(Builtin::LookupChecked)
    ) {
        return None;
    }
    let TypedExprNode::Tuple(parts) = &argument.node else {
        return None;
    };
    match parts.as_slice() {
        [collection, key] if matches!(collection.node, TypedExprNode::Var(_)) => Some(key),
        _ => None,
    }
}

fn term_mentions(
    term: &Expr,
    seen: &mut HashSet<*const crate::ccl::TypedExpr>,
    mention: &mut dyn FnMut(&Name),
) {
    crate::util::ensure_sufficient_stack(|| {
        if let TypedExprNode::Member { key, .. } = &term.node {
            term_mentions(key, seen, mention);
            return;
        }
        if let Some(key) = checked_lookup_key(term) {
            term_mentions(key, seen, mention);
            return;
        }
        if let TypedExprNode::Var(name) = &term.node {
            mention(name);
        }
        term.walk_type_slots(|ty| type_mentions(ty, seen, mention));
        term.walk_children(|child| term_mentions(child, seen, mention));
    })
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
    /// [`Step::Same`] and [`Step::Collection`] select nothing further. A selection extended by a
    /// [`Step::Checked`] is the lookup's `Option` ([`Self::option_payload`]).
    fn select(&mut self, step: &Step<'_>);

    /// The entry a checked lookup's `Option` holds, which is its `some` payload; `None` for a
    /// selection that is no checked lookup's `Option`.
    fn option_payload(&self) -> Option<Self>;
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

    /// `expr` enters the walk: a type naming a copy outside a membership proposition's domain
    /// uses its value whole ([`type_mentions`]), and a node selecting from an operand takes that
    /// operand's selection. Returns that operand, for [`Self::selection_taken`].
    fn enter_selecting(&mut self, expr: &Expr) -> Option<NodeId> {
        if !self.selector().copies.is_empty() {
            let mut named = Vec::new();
            let copies = &mut self.selector().copies;
            expr.walk_type_slots(|ty| {
                let free = crate::ccl::subst::type_free_vars(ty);
                if !free.iter().any(|name| copies.contains_key(name)) {
                    return;
                }
                type_mentions(ty, &mut HashSet::new(), &mut |name| {
                    if let Some(copy) = copies.get_mut(name) {
                        copy.used = true;
                        named.push(copy.selection.clone());
                    }
                });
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
                // A checked lookup's `Option` has no component or entry of its own: a node
                // stepping into it uses it whole, the entry it holds.
                if taken.option_payload().is_some() && !matches!(step, Step::Same) {
                    self.demand(taken);
                    return;
                }
                match step {
                    Step::Same => {}
                    Step::Field(_) | Step::Entry(_) | Step::Checked(_) => taken.select(&step),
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

    /// What a `match` with arms `branches` binds an arm's payload to, where `scrutinee` is the
    /// selection its scrutinee yields.
    ///
    /// A `match` whose one branch is `Option::some`, over a checked lookup's `Option`, reads only
    /// the entry the lookup found. Its `none` arm is `unreachable` and has no branch, so which
    /// constructor built the `Option` decides nothing (`src/ccl/design/type-inference.md`,
    /// "Unreachable arms"). Its arm binds a copy of the entry's selection, which the caller passes
    /// to [`Self::with_copy`]. Any other `match` uses its scrutinee whole: it reads which
    /// constructor built the scrutinee, or a payload that no step of a selection names.
    fn match_payload(
        &mut self,
        scrutinee: Option<Self::Selection>,
        branches: &[Branch],
    ) -> Option<Self::Selection> {
        let scrutinee = scrutinee?;
        let only_some = matches!(
            branches,
            [Branch {
                pattern: Some(Pattern {
                    head: PatternHead::Constructor { decl, ctor },
                    ..
                }),
                ..
            }] if decl.is_option() && ctor.as_str() == V_SOME.name()
        );
        match scrutinee.option_payload() {
            Some(payload) if only_some => Some(payload),
            _ => {
                self.demand(scrutinee);
                None
            }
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
