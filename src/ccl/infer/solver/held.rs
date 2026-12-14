//! The solver state a value holds: every handle to a typing run's state that a type, a
//! capability set, a requirement or an expression carries, reached through one walk
//! (`src/ccl/design/type-inference.md`, "Solver state a value holds").
//!
//! A handle is reported where the value holds it, and the walk does not follow what is recorded
//! on it: an inference variable's bounds and a capability variable's incoming edges are the
//! solver's, not the value's. Every operation that has to see all of a value's state, a copy, a
//! check that a run's state stays in the run, reads it through [`HoldsSolverState`], so a slot
//! or a kind of handle is added in one place. An operation that replaces what a value holds, the
//! settling of a run's state and the closing of what a run hands back as it ends, rewrites it
//! through the same trait ([`HoldsSolverState::rewrite_held`]), which reaches the same parts the
//! walk does.

use std::rc::Rc;

use crate::ccl::Type;
use crate::ccl::capabilities::{Capabilities, CapabilityVar, CapabilityVarId, Requirement};
use crate::ccl::expr::TypedExpr;
use crate::ccl::infer::solver::traits::{TraitObligation, TraitObligationId};
use crate::ccl::infer_var::{InferVar, InferVarId};
use crate::ccl::ty::{FunKind, FunKindVar, FunKindVarId, TermHolder, TraitRequirement};

/// One handle to a typing run's state.
#[derive(Clone)]
pub enum Held {
    Infer(Rc<InferVar>),
    FunKind(Rc<FunKindVar>),
    Capability(Rc<CapabilityVar>),
    /// An ordering requirement, whose proof state its run records.
    Ordering(Requirement),
    /// A trait obligation a node's call holds ([`crate::ccl::expr::CallObligation`]).
    Obligation(Rc<TraitObligation>),
}

/// A handle's identity: what a copy of solver state is keyed by ([`Held::key`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HeldKey {
    Infer(InferVarId),
    FunKind(FunKindVarId),
    Capability(CapabilityVarId),
    Ordering(u32),
    Obligation(TraitObligationId),
}

impl Held {
    /// Run-local variable level, or no level for a proof.
    pub(crate) fn level(&self, solver: &super::Solver) -> Option<crate::ccl::Level> {
        match self {
            Held::Infer(v) => Some(v.level(solver)),
            Held::FunKind(k) => Some(k.level(solver)),
            Held::Capability(c) => Some(c.level(solver)),
            Held::Ordering(_) | Held::Obligation(_) => None,
        }
    }

    pub fn key(&self) -> HeldKey {
        match self {
            Held::Infer(v) => HeldKey::Infer(v.uid),
            Held::FunKind(k) => HeldKey::FunKind(k.uid),
            Held::Capability(c) => HeldKey::Capability(c.uid),
            Held::Ordering(r) => HeldKey::Ordering(
                r.ordering()
                    .expect("an ordering handle holds an ordering requirement")
                    .id,
            ),
            Held::Obligation(o) => HeldKey::Obligation(o.uid),
        }
    }
}

/// One kind of handle, as [`Held`] holds it: what a map of copies keyed by [`HeldKey`] stores and
/// gives back for that kind.
pub trait HeldKind: Sized {
    fn held_key(&self) -> HeldKey;
    fn into_held(self) -> Held;
    fn from_held(held: &Held) -> Option<&Self>;
}

macro_rules! held_kind {
    ($ty:ty, $variant:ident, |$x:ident| $key:expr) => {
        impl HeldKind for $ty {
            fn held_key(&self) -> HeldKey {
                let $x = self;
                HeldKey::$variant($key)
            }
            fn into_held(self) -> Held {
                Held::$variant(self)
            }
            fn from_held(held: &Held) -> Option<&Self> {
                match held {
                    Held::$variant(x) => Some(x),
                    _ => None,
                }
            }
        }
    };
}

held_kind!(Rc<InferVar>, Infer, |v| v.uid);
held_kind!(Rc<FunKindVar>, FunKind, |k| k.uid);
held_kind!(Rc<CapabilityVar>, Capability, |c| c.uid);
held_kind!(Rc<TraitObligation>, Obligation, |o| o.uid);
held_kind!(Requirement, Ordering, |r| r
    .ordering()
    .expect("an ordering handle holds an ordering requirement")
    .id);

/// What a walk of held state does at each handle and at each held term.
pub trait HeldVisitor {
    fn held(&mut self, held: Held);

    /// The type node itself, before its handles and children.
    fn type_node(&mut self, _ty: &Type) {}

    /// Whether to enter a run-global ordering proof's state.
    fn enter_ordering(&mut self, _r: &Requirement) -> bool {
        true
    }

    /// Whether to walk `term`, a term a type holds (a refinement's predicate, a projection's
    /// sum, a family's argument). A term can be shared by many types, so a walk that has seen
    /// one may skip it.
    fn enter_term(&mut self, _term: &Rc<crate::ccl::ty::HeldTerm>) -> bool {
        true
    }
}

impl<F: FnMut(Held)> HeldVisitor for F {
    fn held(&mut self, held: Held) {
        self(held)
    }
}

/// What a rewrite of held state replaces ([`HoldsSolverState::rewrite_held`]). The rewrite
/// enters every part a walk reports; at each capability value and each ordering requirement it
/// first asks the rewriter for a replacement.
pub trait HeldRewriter {
    /// What `ty`, an inference variable, becomes, or `None` to keep it. The rewrite
    /// then enters what the answer holds.
    fn type_variable(&mut self, _ty: &Type) -> Option<Type> {
        None
    }

    /// What `k`, a funkind variable, becomes, or `None` to keep it.
    fn fun_kind_variable(&mut self, _k: &Rc<FunKindVar>) -> Option<Rc<FunKindVar>> {
        None
    }
    /// What `capabilities` becomes, or `None` to keep it. The rewrite then enters what the
    /// answer holds.
    fn capabilities(&mut self, _capabilities: &Capabilities) -> Option<Capabilities> {
        None
    }

    /// What the ordering requirement `r` becomes, whole, or `None` to rewrite what it holds
    /// ([`Requirement::rewrite_ordering_parts`]). A rewriter answering one rewrites its parts
    /// itself, so it decides how a requirement nested in its own parts is met.
    fn ordering(&mut self, _r: &Requirement) -> Option<Requirement> {
        None
    }

    /// Rewrite the obligation recorded on a call. Whether the slot changed.
    fn obligation(&mut self, _slot: &mut crate::ccl::expr::CallObligation) -> bool {
        false
    }

    /// Rewrite the term `held` holds; whether the slot changed, including a repoint at a term
    /// already rewritten. A rewriter uses [`rewrite_held_term`] to share those copies.
    fn held_term(&mut self, held: &mut dyn TermHolder) -> bool;
}

/// Rewrite one held-term slot, reporting a cache hit that repoints it as a change. Callers
/// rewriting a copy of a containing value need to install that copy even on such a hit.
pub(crate) fn rewrite_held_term(
    memo: &crate::ccl::ccl_utils::PredMemo,
    held: &mut dyn TermHolder,
    rewrite: impl FnOnce(&mut TypedExpr) -> bool,
) -> bool {
    let before = Rc::as_ptr(held.held());
    memo.rebuild(held, &(), rewrite) || before != Rc::as_ptr(held.held())
}

/// A value that can hold handles to a typing run's state.
pub trait HoldsSolverState {
    /// Report every handle this value holds, itself or inside what it holds.
    fn walk_held(&self, v: &mut dyn HeldVisitor);

    /// Rewrite what this value holds in place, entering each part [`Self::walk_held`] reports;
    /// whether anything changed. The handles themselves are replaced only where `m` answers
    /// for the value holding them.
    fn rewrite_held(&mut self, m: &mut dyn HeldRewriter) -> bool;
}

impl HoldsSolverState for Type {
    fn walk_held(&self, v: &mut dyn HeldVisitor) {
        v.type_node(self);
        match self {
            Type::Infer(var) => v.held(Held::Infer(Rc::clone(var))),
            Type::Fun {
                fun_kind,
                capabilities,
                domain,
                codomain,
                ..
            } => {
                fun_kind.walk_held(v);
                capabilities.walk_held(v);
                // The known kind already walked its witness ranges.
                domain.walk_held(v);
                codomain.walk_held(v);
                return;
            }
            _ => {}
        }
        for term in held_terms_here(self) {
            if v.enter_term(term) {
                term.walk_held(v);
            }
        }
        self.walk_children(|child| child.walk_held(v));
    }

    fn rewrite_held(&mut self, m: &mut dyn HeldRewriter) -> bool {
        let mut changed = false;
        if matches!(self, Type::Infer(_))
            && let Some(replaced) = m.type_variable(self)
            && replaced != *self
        {
            *self = replaced;
            changed = true;
        }
        if let Type::Fun {
            fun_kind,
            capabilities,
            domain,
            codomain,
            ..
        } = self
        {
            changed |= fun_kind.rewrite_held(m);
            changed |= capabilities.rewrite_held(m);
            changed |= domain.rewrite_held(m);
            changed |= codomain.rewrite_held(m);
            return changed;
        }
        match self {
            Type::Refinement(_, refinements) => {
                refinements.rewrite_each(|_, refinement| changed |= m.held_term(refinement))
            }
            _ => {
                for held in self.held_terms_mut() {
                    changed |= m.held_term(held);
                }
            }
        }
        self.walk_children_mut(|child| changed |= child.rewrite_held(m));
        changed
    }
}

impl HoldsSolverState for FunKind {
    fn walk_held(&self, v: &mut dyn HeldVisitor) {
        if let FunKind::Var(k) = self {
            v.held(Held::FunKind(Rc::clone(k)));
        }
        for witness in self.witnesses() {
            for ty in witness.types() {
                ty.walk_held(v);
            }
        }
    }

    /// A kind variable is replaced where the rewriter answers for it
    /// ([`HeldRewriter::fun_kind_variable`]); a concrete sum holds its own witness ranges.
    fn rewrite_held(&mut self, m: &mut dyn HeldRewriter) -> bool {
        if let FunKind::Var(k) = self
            && let Some(replaced) = m.fun_kind_variable(k)
            && !Rc::ptr_eq(&replaced, k)
        {
            *self = FunKind::Var(replaced);
            return true;
        }
        let mut changed = false;
        for witness in self.witnesses_mut() {
            for ty in witness.types_mut() {
                changed |= ty.rewrite_held(m);
            }
        }
        changed
    }
}

impl HoldsSolverState for TraitRequirement {
    fn walk_held(&self, v: &mut dyn HeldVisitor) {
        for ty in self
            .args
            .iter()
            .chain(self.assoc.iter().map(|(_, t)| t))
            .chain(self.binders.iter().map(|(_, t)| t))
        {
            ty.walk_held(v);
        }
    }

    fn rewrite_held(&mut self, m: &mut dyn HeldRewriter) -> bool {
        let mut changed = false;
        let rewritten = self.map_types(|ty| {
            let mut ty = ty.clone();
            changed |= ty.rewrite_held(m);
            ty
        });
        if changed {
            *self = rewritten;
        }
        changed
    }
}

impl HoldsSolverState for TypedExpr {
    fn walk_held(&self, v: &mut dyn HeldVisitor) {
        self.walk_type_slots(|ty| ty.walk_held(v));
        self.capabilities.walk_held(v);
        self.own_capabilities.walk_held(v);
        if let Some(obligation) = self.node.call_obligation().and_then(|o| o.get()) {
            v.held(Held::Obligation(Rc::clone(obligation)));
        }
        self.walk_children(|child| child.walk_held(v));
    }

    /// Children first: a node's capabilities can be the union of its children's, read as they
    /// were before the rewrite replaced them.
    fn rewrite_held(&mut self, m: &mut dyn HeldRewriter) -> bool {
        let mut changed = false;
        self.walk_children_mut(|child| changed |= child.rewrite_held(m));
        self.walk_type_slots_mut(|ty| changed |= ty.rewrite_held(m));
        changed |= self.capabilities.rewrite_held(m);
        changed |= self.own_capabilities.rewrite_held(m);
        if let Some(slot) = self.node.call_obligation_mut() {
            changed |= m.obligation(slot);
        }
        changed
    }
}

/// The terms `ty` holds at its own node: a refinement's predicates, a projection's sum, a
/// family's arguments.
fn held_terms_here(ty: &Type) -> impl Iterator<Item = &Rc<crate::ccl::ty::HeldTerm>> {
    let predicates = match ty {
        Type::Refinement(_, refinements) => Some(refinements.iter().map(|r| &r.predicate)),
        _ => None,
    };
    predicates.into_iter().flatten().chain(ty.held_terms())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::{BaseType, FunBinder, TypeKind, Witness};

    #[test]
    fn walking_and_rewriting_visit_the_same_held_state() {
        use crate::ccl::capabilities::{Capability, CapabilitySet, Effect, Every, Raised, Repr};
        use crate::ccl::expr::Duplicate;
        use crate::ccl::infer::solver::traits::StdTrait;
        use crate::ccl::infer_var::{Origin, Telescope};
        use crate::ccl::{BinOpKind, CompareKind, Refinement};
        use std::collections::HashSet;

        #[derive(Default)]
        struct Reads(HashSet<HeldKey>);
        impl HeldRewriter for Reads {
            fn type_variable(&mut self, ty: &Type) -> Option<Type> {
                match ty {
                    Type::Infer(v) => self.0.insert(HeldKey::Infer(v.uid)),
                    _ => unreachable!(),
                };
                None
            }
            fn fun_kind_variable(&mut self, k: &Rc<FunKindVar>) -> Option<Rc<FunKindVar>> {
                self.0.insert(HeldKey::FunKind(k.uid));
                None
            }
            fn capabilities(&mut self, caps: &Capabilities) -> Option<Capabilities> {
                if let Repr::Var(v) = caps.repr() {
                    self.0.insert(HeldKey::Capability(v.uid));
                }
                None
            }
            fn obligation(&mut self, slot: &mut crate::ccl::expr::CallObligation) -> bool {
                if let Some(o) = slot.get() {
                    self.0.insert(HeldKey::Obligation(o.uid));
                }
                false
            }
            fn held_term(&mut self, held: &mut dyn TermHolder) -> bool {
                held.held().duplicate().rewrite_held(self)
            }
        }

        let solver = &mut super::super::Solver::new();
        let mut new_ty = || Type::Infer(InferVar::fresh(solver, 1));
        let range = new_ty();
        let predicate_ty = new_ty();
        let raised_ty = new_ty();
        let excluded_ty = new_ty();
        let mut pred = TypedExpr::binop(
            TypedExpr::var("x").with_ty(predicate_ty.clone()),
            BinOpKind::Compare(CompareKind::Equals),
            TypedExpr::var("y"),
        );
        let node = pred.node_id();
        let table = Rc::new(crate::ccl::lower::std_instances());
        let obligation = TraitObligation::new(
            &table,
            table.std_trait(StdTrait::Equatable),
            Vec::new(),
            node,
            Origin::Node(node),
        );
        *pred.node.call_obligation_mut().unwrap() =
            crate::ccl::expr::CallObligation::placed(Rc::clone(&obligation));
        let cap = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        let rendered = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        let exclusion = Capability::Causes(Effect::Raise(Raised::at(node, excluded_ty.clone())));
        let mut value = Type::Fun {
            binder: FunBinder::None,
            fun_kind: FunKind::Data(Some(Rc::new(vec![Witness::mint(TypeKind::Enumerated(
                vec![range.clone()],
            ))]))),
            domain: Box::new(Type::refined_one(
                Type::Base(BaseType::Int),
                Refinement::born(crate::ccl::ty::HeldTerm::new(pred)),
            )),
            codomain: Box::new(Type::Fun {
                binder: FunBinder::None,
                fun_kind: FunKind::Compute,
                domain: Box::new(Type::Base(BaseType::Int)),
                codomain: Box::new(Type::Base(BaseType::Int)),
                capabilities: Capabilities::var(Rc::clone(&cap)),
            }),
            capabilities: Capabilities::known(CapabilitySet {
                causes: [Effect::Raise(Raised::at(node, raised_ty.clone()))].into(),
                tops: [Every {
                    except: [exclusion].into(),
                    ..Every::of_direction(true)
                }]
                .into(),
                vars: [(rendered.uid, Rc::clone(&rendered))].into(),
                ..Default::default()
            }),
        };
        let mut expected = HashSet::from([
            HeldKey::Capability(cap.uid),
            HeldKey::Obligation(obligation.uid),
            HeldKey::Capability(rendered.uid),
        ]);
        for ty in [range, predicate_ty, raised_ty, excluded_ty] {
            let Type::Infer(v) = ty else { unreachable!() };
            expected.insert(HeldKey::Infer(v.uid));
        }
        let mut walked = HashSet::new();
        value.walk_held(&mut |held: Held| {
            walked.insert(held.key());
        });
        assert_eq!(walked, expected);
        // A known set's vars are rendering-only and intentionally not rewritten.
        expected.remove(&HeldKey::Capability(rendered.uid));
        let mut rewrites = Reads::default();
        assert!(!value.rewrite_held(&mut rewrites));
        assert_eq!(rewrites.0, expected);
    }

    #[test]
    fn a_known_kind_has_its_own_candidate_state_and_a_function_walks_it_once() {
        let solver = &mut super::super::Solver::new();
        let var = InferVar::fresh(solver, 1);
        let kind = FunKind::Data(Some(Rc::new(vec![Witness::mint(TypeKind::Enumerated(
            vec![Type::Infer(Rc::clone(&var))],
        ))])));
        let mut reads = Vec::new();
        kind.walk_held(&mut |held: Held| reads.push(held.key()));
        assert_eq!(reads, [HeldKey::Infer(var.uid)]);
        reads.clear();
        Type::Fun {
            binder: FunBinder::None,
            fun_kind: kind,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: Capabilities::none(),
        }
        .walk_held(&mut |held: Held| reads.push(held.key()));
        assert_eq!(reads, [HeldKey::Infer(var.uid)]);
    }
}
