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

use std::collections::HashMap;
use std::rc::Rc;

use crate::ccl::capabilities::{Capabilities, CapabilityVar, CapabilityVarId, Requirement};
use crate::ccl::expr::TypedExpr;
use crate::ccl::infer::solver::traits::{TraitObligation, TraitObligationId};
use crate::ccl::infer_var::{InferVar, InferVarId};
use crate::ccl::ty::{
    FunKind, FunKindVar, FunKindVarId, FunctionKindScheme, HeldTerm, LetReadDefinition, TermHolder,
    TraitRequirement,
};
use crate::ccl::{Name, Type};

/// A lexical definition kept as checked, with the predicate view demanded by
/// a scope exit or a comparison in a scheme computed once.
pub(crate) enum LexicalDefinition {
    Source {
        term: Rc<HeldTerm>,
        predicate: std::cell::OnceCell<Rc<HeldTerm>>,
    },
    Prepared(Rc<HeldTerm>),
}

impl LexicalDefinition {
    pub(crate) fn source(mut term: TypedExpr) -> Rc<Self> {
        term.erase_argument_lists();
        Rc::new(Self::Source {
            term: HeldTerm::new(term),
            predicate: std::cell::OnceCell::new(),
        })
    }

    pub(crate) fn prepared(term: Rc<HeldTerm>) -> Rc<Self> {
        Rc::new(Self::Prepared(term))
    }

    pub(crate) fn held(&self) -> &Rc<HeldTerm> {
        match self {
            Self::Source { term, predicate } => predicate.get().unwrap_or(term),
            Self::Prepared(term) => term,
        }
    }

    pub(crate) fn for_type(&self, solver: &mut super::Solver) -> &Rc<HeldTerm> {
        let Self::Source { term, predicate } = self else {
            return self.held();
        };
        predicate.get_or_init(|| {
            if crate::ccl::ccl_utils::binds_a_transparent_let(term) {
                let predicate = crate::ccl::ccl_utils::predicate_term(solver, term);
                HeldTerm::derived(predicate, term)
            } else {
                Rc::clone(term)
            }
        })
    }
}

impl super::Solver {
    /// A free read of a transparent source binder denotes its definition
    /// even when a later comparison follows a bound back into its scope.
    /// A premise's definitions apply only under its own explicit lets.
    pub(super) fn source_definition(&self, name: &Name) -> Option<&Rc<HeldTerm>> {
        let definition = self.lexical_definitions.get(name)?;
        match &**definition {
            LexicalDefinition::Source { .. } => Some(definition.held()),
            LexicalDefinition::Prepared(_) => None,
        }
    }
}

/// Read the definitions a term depends on, including those read by
/// earlier definitions. Visit each binder once even through shared paths.
pub(super) fn read_definitions(
    names: impl IntoIterator<Item = Name>,
    reads: crate::ccl::free_names::Reads,
    mut known: impl FnMut(&Name) -> Option<Rc<HeldTerm>>,
    mut lookup: impl FnMut(&Name) -> Option<Rc<HeldTerm>>,
) -> Vec<crate::ccl::ty::TypeLetExit> {
    let mut definitions = Vec::new();
    let mut pending: Vec<_> = names.into_iter().collect();
    let mut visited = std::collections::HashSet::new();
    while let Some(name) = pending.pop() {
        if !visited.insert(name.clone()) {
            continue;
        }
        if let Some(term) = known(&name) {
            pending.extend(crate::ccl::free_names::names(&term, reads));
        } else if let Some(term) = lookup(&name) {
            pending.extend(crate::ccl::free_names::names(&term, reads));
            definitions.push((name, term));
        }
    }
    definitions
}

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
    /// The level of a solver variable or method call. Ordering proofs and trait instances
    /// have no level of their own.
    pub(crate) fn level(&self, solver: &super::Solver) -> Option<crate::ccl::Level> {
        match self {
            Held::Infer(v) => Some(v.level(solver)),
            Held::FunKind(k) => Some(k.level(solver)),
            Held::Capability(c) => Some(c.level(solver)),
            Held::Ordering(_) => None,
            Held::Obligation(o) => o.method_level(),
        }
    }

    pub(crate) fn is_quantified(&self) -> bool {
        match self {
            Held::Infer(v) => v.is_quantified(),
            Held::FunKind(k) => k.is_quantified(),
            Held::Capability(v) => v.is_quantified(),
            Held::Ordering(r) => r.ordering().is_some_and(|o| o.quantified),
            Held::Obligation(_) => false,
        }
    }

    /// The state a copy of this handle can reach. The caller decides which handles to follow.
    pub(crate) fn walk_copy_records(&self, solver: &super::Solver, v: &mut dyn HeldVisitor) {
        self.walk_records(solver, v, |_| true);
    }

    pub(crate) fn walk_records(
        &self,
        solver: &super::Solver,
        v: &mut dyn HeldVisitor,
        mut retains_watch: impl FnMut(&Rc<TraitObligation>) -> bool,
    ) {
        match self {
            Self::Infer(var) => {
                v.held(Self::FunKind(Rc::clone(var.fun_kind())));
                for k in var.witness_scope_kinds(solver) {
                    v.held(Self::FunKind(k));
                }
                let bounds = var.bounds(solver);
                for b in bounds.lower().iter().chain(bounds.upper().iter()) {
                    if let Some(other) = b.variable() {
                        v.subtype_neighbor(Rc::clone(other));
                    } else {
                        b.ty.walk_held(v);
                    }
                    walk_bound_frames(b, v);
                }
                for guard in &bounds.guarded_upper {
                    guard.bound.ty.walk_held(v);
                    walk_bound_frames(&guard.bound, v);
                    guard.guard.walk_held(v);
                }
                for kind in &bounds.type_kinds {
                    for ty in kind.children() {
                        ty.walk_held(v);
                    }
                }
                for other in bounds.incoming_variables() {
                    v.subtype_neighbor(Rc::clone(other));
                }
                for (obligation, _) in var.watches(solver) {
                    if retains_watch(obligation) {
                        v.held(Self::Obligation(Rc::clone(obligation)));
                    }
                }
                for membership in crate::ccl::infer_var::suspended_memberships_of(solver, var) {
                    for ty in membership.kind.children() {
                        ty.walk_held(v);
                    }
                    for witness in membership.witnesses.witnesses() {
                        for ty in witness.types() {
                            ty.walk_held(v);
                        }
                    }
                }
                for (_, reading) in var.suspensions(solver) {
                    if crate::ccl::infer_var::has_suspended_memberships(solver, reading) {
                        v.held(Self::Infer(Rc::clone(reading)));
                    }
                }
            }
            Self::FunKind(kind) if !kind.is_quantified() => {
                Self::walk_kind_records(
                    kind,
                    kind.lower_edges(solver)
                        .into_iter()
                        .chain(kind.upper_edges(solver)),
                    v,
                );
            }
            Self::FunKind(_) => {}
            Self::Capability(capability) => {
                if !capability.is_quantified() {
                    capability.walk_copy_held(solver, v);
                }
            }
            Self::Ordering(requirement) => {
                // Its operand view was visited by the value walker. These include assumptions
                // recorded by the run, not only those the view stores.
                let order = requirement.ordering().expect("ordering handle");
                if order.quantified {
                    return;
                }
                for assumption in order.assumptions(solver) {
                    assumption.walk_held(v);
                }
            }
            Self::Obligation(obligation) => obligation.walk_copy_held(v),
        }
    }

    pub(super) fn walk_kind_records(
        kind: &FunKindVar,
        edges: impl IntoIterator<Item = (FunKind, crate::ccl::subst::Subst)>,
        v: &mut dyn HeldVisitor,
    ) {
        if let Some(owner) = kind.binders_of() {
            v.held(Self::FunKind(Rc::clone(owner)));
        }
        for (other, subst) in edges {
            other.walk_held(v);
            subst.walk_held_payloads(v);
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

fn walk_bound_frames(bound: &crate::ccl::Bound, v: &mut dyn HeldVisitor) {
    for frame in [&bound.self_subst, &bound.ty_subst] {
        if let Some(projected) = v.project_bound_frame(frame) {
            projected.walk_held_payloads(v);
        } else {
            frame.walk_held_payloads(v);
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

    /// A variable at the endpoint of a subtype relation. Its substitution payloads are walked separately.
    fn subtype_neighbor(&mut self, variable: Rc<InferVar>) {
        let ty = Type::Infer(Rc::clone(&variable));
        self.type_node(&ty);
        self.held(Held::Infer(variable));
        self.leave_type(&ty);
    }

    /// A name in the correspondence between two scopes. A copy must
    /// rename it even when no capability yet reads it as a key.
    fn key_binder(&mut self, _name: &Name) {}

    /// A value selecting a footprint entry or an argument to a clause family.
    fn capability_key(&mut self, _key: &Name) {}

    /// An effect's names and type, before its held type positions.
    fn effect(&mut self, _effect: &crate::ccl::capabilities::Effect) {}

    /// A trait requirement's names and binder declarations, before its types.
    fn trait_requirement(&mut self, _r: &TraitRequirement) {}

    /// The index of a trait proof read from the enclosing scheme.
    fn trait_premise(&mut self, _index: usize) {}

    /// A recorded substitution, before its payloads.
    fn substitution(&mut self, _s: &crate::ccl::subst::Subst) {}

    /// Use a projected endpoint frame when reading a recorded subtype relation's dependencies.
    fn project_bound_frame(
        &mut self,
        _s: &crate::ccl::subst::Subst,
    ) -> Option<crate::ccl::subst::Subst> {
        None
    }

    /// The type node itself, before its handles and children.
    fn type_node(&mut self, _ty: &Type) {}

    /// Finish a type after its held state and children were visited.
    fn leave_type(&mut self, _ty: &Type) {}

    /// Track positional type binders for visitors that interpret indexed names.
    fn type_binder_depth(&mut self) -> Option<&mut u32> {
        None
    }

    /// Whether to walk the parts of a capability value.
    fn enter_capabilities(&mut self, _capabilities: &Capabilities) -> bool {
        true
    }

    /// An expression node, before its type slots and children.
    fn expression_node(&mut self, _expression: &TypedExpr) {}

    /// An expression's inferred type or another type slot it carries.
    fn enter_expression_type(&mut self, _inferred: bool) {}

    fn leave_expression_type(&mut self) {}

    /// Whether to walk a read of an effect set, rather than both ports of a
    /// function type. Ordering conditions read the provided effects only.
    fn enter_effect_set(&mut self, _capabilities: &Capabilities) -> bool {
        true
    }

    /// Whether to walk the capability annotation on an already typed expression.
    fn enter_expression_capabilities(&mut self, _capabilities: &Capabilities) -> bool {
        true
    }

    /// Whether to enter an ordering requirement's operands. The requirement's handle is
    /// reported regardless.
    fn enter_ordering(&mut self, _r: &Requirement) -> bool {
        true
    }

    /// Whether to walk `term`, a term a type holds (a refinement's predicate, a projection's
    /// sum, a family's argument). A term can be shared by many types, so a walk that has seen
    /// one may skip it.
    fn enter_term(&mut self, _term: &Rc<HeldTerm>) -> bool {
        true
    }

    /// Finish a held term whose entry the visitor accepted.
    fn leave_term(&mut self, _term: &Rc<HeldTerm>) {}
}

impl<F: FnMut(Held)> HeldVisitor for F {
    fn held(&mut self, held: Held) {
        self(held)
    }
}

/// Visit handles without re-expanding a shared term after `limit` visits. This preserves
/// occurrence counts up to `limit` for observations independent of the path to a term.
pub(super) fn visit_handles(limit: usize, visit: impl FnMut(Held)) -> impl HeldVisitor {
    struct Handles<F> {
        visit: F,
        limit: usize,
        terms: HashMap<*const HeldTerm, usize>,
    }

    impl<F: FnMut(Held)> HeldVisitor for Handles<F> {
        fn held(&mut self, held: Held) {
            (self.visit)(held);
        }

        fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
            let visits = self.terms.entry(Rc::as_ptr(term)).or_default();
            if *visits == self.limit {
                return false;
            }
            *visits += 1;
            true
        }
    }

    Handles {
        visit,
        limit,
        terms: HashMap::new(),
    }
}

/// Whether the type refers to solver state, including through held terms.
pub(in crate::ccl::infer) fn has_solver_handles(ty: &Type) -> bool {
    let mut found = false;
    ty.walk_held(&mut visit_handles(1, |_| found = true));
    found
}

/// Whether substituting an argument into the result must reach live solver
/// state, not just the types and terms already stored in the result.
pub(in crate::ccl::infer) fn solver_state_can_read(
    solver: &super::Solver,
    ty: &Type,
    binder: &crate::ccl::FunBinder,
) -> bool {
    if binder.is_none() || ty.is_closed_atom() {
        return false;
    }
    let mut reads = false;
    ty.walk_held(&mut visit_handles(1, |held| {
        let scope = match &held {
            Held::Infer(v) => &v.telescope,
            Held::FunKind(k) if k.range_free_pin(solver).is_none() => &k.telescope,
            Held::Capability(c) => c.telescope(),
            _ => return,
        };
        reads |= binder.names().any(|n| scope.contains(n));
    }));
    reads
}

/// What a rewrite of held state replaces ([`HoldsSolverState::rewrite_held`]). The rewrite
/// enters every part a walk reports; at each capability value and each ordering requirement it
/// first asks the rewriter for a replacement.
pub trait HeldRewriter {
    /// The type binders and definitions in scope for a rewrite that reads them.
    fn type_scope(&mut self) -> Option<&mut HeldTypeScope> {
        None
    }

    /// Replace a whole type payload without descending into the replacement.
    fn replace_type(&mut self, _ty: &Type) -> Option<Type> {
        None
    }

    /// Rewrite a type node itself, before entering its handles and children.
    fn type_node(&mut self, _ty: &mut Type) -> bool {
        false
    }
    /// Finish a type after its children and held terms have been rewritten.
    fn finish_type(&mut self, _ty: &mut Type) -> bool {
        false
    }

    /// Repoint a parameter declaration or occurrence to rewritten metadata.
    fn type_parameter(&mut self, _parameter: &mut Rc<crate::ccl::ty::TypeParam>) -> bool {
        false
    }

    /// What `ty`, an inference variable, becomes, or `None` to keep it. The rewrite
    /// then enters what the answer holds.
    fn type_variable(&mut self, _ty: &Type) -> Option<Type> {
        None
    }

    /// What `k`, a funkind variable, becomes, or `None` to keep it.
    fn fun_kind_variable(&mut self, _k: &Rc<FunKindVar>) -> Option<Rc<FunKindVar>> {
        None
    }
    /// Replace a capability identity at any position that names it.
    fn capability_variable(&mut self, _v: &Rc<CapabilityVar>) -> Option<Rc<CapabilityVar>> {
        None
    }

    /// What `capabilities` becomes, or `None` to keep it. The rewrite then enters what the
    /// answer holds.
    fn capabilities(&mut self, _capabilities: &Capabilities) -> Option<Capabilities> {
        None
    }

    /// Replace a read of provided effects without changing other uses of
    /// that capability position.
    fn effect_set(&mut self, _capabilities: &Capabilities) -> Option<Capabilities> {
        None
    }

    /// Rewrite the item introduced by a capability containment premise.
    fn capability_fact(&mut self, _item: &mut crate::ccl::capabilities::Capability) -> bool {
        false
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

    /// Rewrite an expression node before walking its solver state.
    fn expression(&mut self, _expr: &mut TypedExpr) -> bool {
        false
    }

    /// Rewrite the term `held` holds; whether the slot changed, including a repoint at a term
    /// already rewritten. A rewriter uses [`rewrite_held_term`] to share those copies.
    fn held_term(&mut self, held: &mut dyn TermHolder) -> bool;
}

/// The lexical definitions available at a position in a type.
#[derive(Default)]
pub struct HeldTypeScope {
    depth: u32,
    /// The depth of each definition, outermost first.
    definitions: Vec<LetReadDefinition>,
}

impl HeldTypeScope {
    pub(super) fn reads(&self) -> impl Iterator<Item = (&Name, &Rc<HeldTerm>, u32)> + Clone {
        self.definitions
            .iter()
            .map(|(name, definition, depth)| (name, definition, self.depth - depth))
    }
}

fn rewrite_beneath_type_binders(ty: &mut Type, m: &mut dyn HeldRewriter, count: u32) -> bool {
    let Some(scope) = m.type_scope() else {
        return ty.rewrite_held(m);
    };
    scope.depth += count;
    let changed = ty.rewrite_held(m);
    m.type_scope().expect("one type scope per rewrite").depth -= count;
    changed
}

/// Rewrite one held-term slot, reporting a cache hit that repoints it as a change. Callers
/// rewriting a copy of a containing value need to install that copy even on such a hit.
pub(crate) fn rewrite_held_term(
    memo: &crate::ccl::ccl_utils::PredMemo,
    held: &mut dyn TermHolder,
    rewrite: impl FnOnce(&mut TypedExpr) -> bool,
) -> bool {
    rewrite_held_term_in(memo, &(), held, rewrite)
}

/// The same rewrite under a context that changes the meaning of a held term.
pub(crate) fn rewrite_held_term_in<C: Clone + PartialEq>(
    memo: &crate::ccl::ccl_utils::PredMemo<C>,
    context: &C,
    held: &mut dyn TermHolder,
    rewrite: impl FnOnce(&mut TypedExpr) -> bool,
) -> bool {
    let before = Rc::as_ptr(held.held());
    memo.rebuild(held, context, rewrite) || before != Rc::as_ptr(held.held())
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

/// Map each maximal type payload of a held value. This is the same walk
/// used to project and transport native premises, including types inside
/// capability filters and their requirements.
pub(crate) fn map_type_payloads<T: HoldsSolverState + Clone>(
    value: &T,
    f: impl FnMut(&Type) -> Type,
) -> T {
    let mut f = f;
    let mut out = value.clone();
    rewrite_type_payloads(&mut out, |ty| Some(f(ty)));
    out
}

pub(crate) fn rewrite_type_payloads(
    value: &mut impl HoldsSolverState,
    f: impl FnMut(&Type) -> Option<Type>,
) {
    struct Map<F> {
        f: F,
        memo: crate::ccl::ccl_utils::PredMemo,
    }
    impl<F: FnMut(&Type) -> Option<Type>> HeldRewriter for Map<F> {
        fn replace_type(&mut self, ty: &Type) -> Option<Type> {
            (self.f)(ty)
        }
        fn held_term(&mut self, held: &mut dyn TermHolder) -> bool {
            let memo = self.memo.clone();
            rewrite_held_term(&memo, held, |term| term.rewrite_held(self))
        }
    }
    value.rewrite_held(&mut Map {
        f,
        memo: Default::default(),
    });
}

impl crate::ccl::ty::SubtypeRequirement {
    pub(crate) fn walk_metadata(&self, v: &mut dyn HeldVisitor) {
        if let Some(context) = &self.context {
            context.lower.walk_held_metadata(v);
            context.upper.walk_held_metadata(v);
            for (_, term) in &context.lexical {
                if v.enter_term(term) {
                    term.walk_held(v);
                    v.leave_term(term);
                }
            }
        }
    }

    fn rewrite_metadata(&mut self, m: &mut dyn HeldRewriter) -> bool {
        self.context.as_mut().is_some_and(|context| {
            let mut changed =
                context.lower.rewrite_held_metadata(m) | context.upper.rewrite_held_metadata(m);
            for (_, term) in &mut context.lexical {
                changed |= m.held_term(term);
            }
            changed
        })
    }
}

impl HoldsSolverState for crate::ccl::ty::SubtypeRequirement {
    fn walk_held(&self, v: &mut dyn HeldVisitor) {
        self.walk_metadata(v);
        for ty in self.types() {
            ty.walk_held(v);
        }
    }

    fn rewrite_held(&mut self, m: &mut dyn HeldRewriter) -> bool {
        let mut changed = self.rewrite_metadata(m);
        for ty in self.types_mut() {
            changed |= ty.rewrite_held(m);
        }
        changed
    }
}

impl crate::ccl::ty::PolyType {
    /// Solver-handle declarations introduced by this lexical quantifier.
    pub(crate) fn declared_handles(&self) -> std::collections::HashSet<HeldKey> {
        self.function_kinds
            .parameters
            .iter()
            .map(|k| HeldKey::FunKind(k.uid))
            .chain(
                self.capability_scheme
                    .parameters
                    .iter()
                    .map(|v| HeldKey::Capability(v.uid)),
            )
            .chain(
                self.ordering_declarations()
                    .into_iter()
                    .map(|r| HeldKey::Ordering(r.ordering().expect("ordering declaration").id)),
            )
            .collect()
    }
}

impl crate::ccl::ty::PolyType {
    pub(super) fn walk_premises(&self, v: &mut dyn HeldVisitor) {
        self.function_kinds.walk_metadata(v);
        self.walk_premise_payloads(v);
    }

    /// Everything in the premises apart from the kind graph's own handles.
    /// The types in witness ranges and in kind frames are payloads too.
    pub(super) fn walk_premise_payloads(&self, v: &mut dyn HeldVisitor) {
        for relation in &self.subtypes {
            relation.walk_held(v);
        }
        for ty in self.parameter_types() {
            ty.walk_held(v);
        }
        for r in &self.requires {
            r.walk_held(v);
        }
        self.walk_unscoped_premises(v);
    }

    /// Premises that cannot share the function's input scope.
    pub(super) fn walk_unscoped_premises(&self, v: &mut dyn HeldVisitor) {
        self.capability_scheme.walk_metadata(v);
        for ty in self.unscoped_premise_types() {
            ty.walk_held(v);
        }
    }
}

impl HoldsSolverState for crate::ccl::ty::PolyType {
    fn walk_held(&self, v: &mut dyn HeldVisitor) {
        self.walk_premises(v);
        self.body.walk_held(v);
    }

    fn rewrite_held(&mut self, m: &mut dyn HeldRewriter) -> bool {
        let projected = self.expand_subtype_kind_bounds();
        let mut changed =
            self.function_kinds.rewrite_metadata(m) | self.capability_scheme.rewrite_metadata(m);
        for parameter in &mut self.params {
            changed |= m.type_parameter(&mut parameter.param);
        }
        for relation in &mut self.subtypes {
            changed |= relation.rewrite_metadata(m);
        }
        for r in &mut self.requires {
            let r = Rc::make_mut(r);
            if let Some(output) = &mut r.output_refinement {
                changed |= output.rewrite_held(m);
            }
            for (_, member) in &mut r.effect_assoc {
                changed |= member.rewrite_held(m);
            }
        }
        for ty in self.types_mut() {
            changed |= ty.rewrite_held(m);
        }
        if projected {
            self.compact_kind_bounds();
        }
        changed
    }
}

impl HoldsSolverState for Type {
    fn walk_held(&self, v: &mut dyn HeldVisitor) {
        fn beneath(ty: &Type, v: &mut dyn HeldVisitor, count: u32) {
            if let Some(depth) = v.type_binder_depth() {
                *depth += count;
                ty.walk_held(v);
                *v.type_binder_depth().expect("one scope per walk") -= count;
            } else {
                ty.walk_held(v);
            }
        }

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
                beneath(codomain, v, 1);
                v.leave_type(self);
                return;
            }
            Type::DepTuple(components) if v.type_binder_depth().is_some() => {
                for (i, (_, ty)) in components.iter().enumerate() {
                    beneath(ty, v, i as u32);
                }
                v.leave_type(self);
                return;
            }
            Type::Family { binders, body } if v.type_binder_depth().is_some() => {
                for (_, ty) in binders {
                    ty.walk_held(v);
                }
                beneath(body, v, binders.len() as u32);
                v.leave_type(self);
                return;
            }
            Type::Poly(p) => {
                p.walk_held(v);
                v.leave_type(self);
                return;
            }
            _ => {}
        }
        for term in held_terms_here(self) {
            if v.enter_term(term) {
                term.walk_held(v);
                v.leave_term(term);
            }
        }
        self.walk_children(|child| child.walk_held(v));
        v.leave_type(self);
    }

    fn rewrite_held(&mut self, m: &mut dyn HeldRewriter) -> bool {
        if let Some(ty) = m.replace_type(self) {
            *self = ty;
            return true;
        }
        let mut changed = m.type_node(self);
        match self {
            Type::Param(parameter) => changed |= m.type_parameter(parameter),
            Type::FamilyApp(app) => changed |= m.type_parameter(&mut app.param),
            _ => {}
        }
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
            changed |= rewrite_beneath_type_binders(codomain, m, 1);
            return m.finish_type(self) || changed;
        }
        match self {
            Type::Poly(p) => {
                changed |= Rc::make_mut(p).rewrite_held(m);
                return m.finish_type(self) || changed;
            }
            Type::Refinement(_, refinements) => {
                refinements.rewrite_each(|_, refinement| changed |= m.held_term(refinement))
            }
            Type::Let(held) if m.type_scope().is_some() => {
                let held = Rc::make_mut(held);
                changed |= m.held_term(held);
                let scope = m.type_scope().expect("one type scope per rewrite");
                scope.definitions.push((
                    held.name.clone(),
                    Rc::clone(&held.definition),
                    scope.depth,
                ));
                changed |= held.body.rewrite_held(m);
                m.type_scope()
                    .expect("one type scope per rewrite")
                    .definitions
                    .pop();
                return m.finish_type(self) || changed;
            }
            Type::DepTuple(components) if m.type_scope().is_some() => {
                for (i, (_, ty)) in components.iter_mut().enumerate() {
                    changed |= rewrite_beneath_type_binders(ty, m, i as u32);
                }
                return m.finish_type(self) || changed;
            }
            Type::Family { binders, body } if m.type_scope().is_some() => {
                for (_, ty) in binders.iter_mut() {
                    changed |= ty.rewrite_held(m);
                }
                changed |= rewrite_beneath_type_binders(body, m, binders.len() as u32);
                return m.finish_type(self) || changed;
            }
            _ => {
                for held in self.held_terms_mut() {
                    changed |= m.held_term(held);
                }
            }
        }
        self.walk_children_mut(|child| changed |= child.rewrite_held(m));
        m.finish_type(self) || changed
    }
}

impl FunctionKindScheme {
    pub(crate) fn walk_metadata(&self, v: &mut dyn HeldVisitor) {
        fn kind(k: &Rc<FunKindVar>, v: &mut dyn HeldVisitor) {
            v.held(Held::FunKind(Rc::clone(k)));
        }
        for k in &self.parameters {
            kind(k, v);
        }
        for b in &self.bindings {
            b.walk_kinds(v);
        }
        for b in &self.bounds {
            kind(&b.owner, v);
            if let FunKind::Var(k) = &b.other {
                kind(k, v);
            }
            b.frame.walk_held_metadata(v);
        }
    }

    pub(crate) fn rewrite_metadata(&mut self, m: &mut dyn HeldRewriter) -> bool {
        fn kind(k: &mut Rc<FunKindVar>, m: &mut dyn HeldRewriter) -> bool {
            if let Some(replaced) = m.fun_kind_variable(k)
                && !Rc::ptr_eq(k, &replaced)
            {
                *k = replaced;
                true
            } else {
                false
            }
        }
        let mut changed = false;
        for k in &mut self.parameters {
            changed |= kind(k, m);
        }
        for b in &mut self.bindings {
            changed |= kind(&mut b.kind, m);
            for scope in &mut b.witness_scopes {
                if let crate::ccl::infer_var::WitnessScope::Kind(k) = scope {
                    changed |= kind(k, m);
                }
            }
        }
        for b in &mut self.bounds {
            changed |= kind(&mut b.owner, m);
            if let FunKind::Var(k) = &mut b.other {
                changed |= kind(k, m);
            }
            changed |= b.frame.rewrite_held_metadata(m);
        }
        changed
    }
}

impl crate::ccl::ty::TypeParameterBinding {
    pub(super) fn walk_kinds(&self, v: &mut dyn HeldVisitor) {
        v.held(Held::FunKind(Rc::clone(&self.kind)));
        for scope in &self.witness_scopes {
            if let crate::ccl::infer_var::WitnessScope::Kind(kind) = scope {
                v.held(Held::FunKind(Rc::clone(kind)));
            }
        }
    }
}

impl HoldsSolverState for FunctionKindScheme {
    fn walk_held(&self, v: &mut dyn HeldVisitor) {
        self.walk_metadata(v);
        for ty in self.types() {
            ty.walk_held(v);
        }
    }

    fn rewrite_held(&mut self, m: &mut dyn HeldRewriter) -> bool {
        let mut changed = self.rewrite_metadata(m);
        for ty in self.types_mut() {
            changed |= ty.rewrite_held(m);
        }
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

impl HoldsSolverState for crate::ccl::ty::OutputRefinement {
    fn walk_held(&self, v: &mut dyn HeldVisitor) {
        for term in &self.operands {
            if v.enter_term(term) {
                term.walk_held(v);
                v.leave_term(term);
            }
        }
    }

    fn rewrite_held(&mut self, m: &mut dyn HeldRewriter) -> bool {
        let mut changed = false;
        for term in &mut self.operands {
            changed |= m.held_term(term);
        }
        changed
    }
}

impl HoldsSolverState for TraitRequirement {
    fn walk_held(&self, v: &mut dyn HeldVisitor) {
        v.trait_requirement(self);
        for ty in self
            .args
            .iter()
            .chain(self.assoc.iter().map(|(_, t)| t))
            .chain(self.binders.iter().map(|(_, t)| t))
        {
            ty.walk_held(v);
        }
        if let Some(output) = &self.output_refinement {
            output.walk_held(v);
        }
        for (_, member) in &self.effect_assoc {
            member.walk_held(v);
        }
    }

    fn rewrite_held(&mut self, m: &mut dyn HeldRewriter) -> bool {
        let mut changed = false;
        if let Some(output) = &mut self.output_refinement {
            changed |= output.rewrite_held(m);
        }
        for ty in self
            .args
            .iter_mut()
            .chain(self.assoc.iter_mut().map(|(_, t)| t))
            .chain(self.binders.iter_mut().map(|(_, t)| t))
        {
            changed |= ty.rewrite_held(m);
        }
        for (_, member) in &mut self.effect_assoc {
            changed |= member.rewrite_held(m);
        }
        changed
    }
}

impl HoldsSolverState for TypedExpr {
    fn walk_held(&self, v: &mut dyn HeldVisitor) {
        v.expression_node(self);
        self.walk_type_slots(|ty| {
            v.enter_expression_type(std::ptr::eq(ty, &self.ty));
            ty.walk_held(v);
            v.leave_expression_type();
        });
        v.enter_expression_type(false);
        for capabilities in [&self.capabilities, &self.own_capabilities] {
            capabilities.walk_expression_held(v);
        }
        match self.node.call_obligation() {
            Some(crate::ccl::expr::CallObligation::Placed(obligation)) => {
                v.held(Held::Obligation(Rc::clone(obligation)));
            }
            Some(crate::ccl::expr::CallObligation::Premise(index)) => v.trait_premise(*index),
            _ => {}
        }
        self.walk_children(|child| child.walk_held(v));
        v.leave_expression_type();
    }

    /// Children first: a node's capabilities can be the union of its children's, read as they
    /// were before the rewrite replaced them.
    fn rewrite_held(&mut self, m: &mut dyn HeldRewriter) -> bool {
        let mut changed = m.expression(self);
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
fn held_terms_here(ty: &Type) -> impl Iterator<Item = &Rc<HeldTerm>> {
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
    fn a_lexical_definition_discharges_its_lets_once_when_carried_by_a_type() {
        use crate::ccl::{Lit, Occurrence, TypedExprNode};

        let solver = &mut super::super::Solver::new();
        let name = Name::fresh("inner");
        let int = Type::Base(BaseType::Int);
        let definition = LexicalDefinition::source(TypedExpr::let_bind(
            name.clone(),
            Occurrence::mint(),
            TypedExpr::lit(Lit::int(1)).with_ty(int.clone()),
            TypedExpr::var(name).with_ty(int),
        ));

        assert!(matches!(definition.held().node, TypedExprNode::Let { .. }));
        let carried = Rc::clone(definition.for_type(solver));
        assert!(matches!(&carried.node, TypedExprNode::Lit(lit) if *lit == Lit::int(1)));
        assert!(Rc::ptr_eq(&carried, definition.for_type(solver)));
    }

    #[test]
    fn handle_visits_preserve_saturated_counts_through_shared_terms() {
        use crate::ccl::Refinement;
        use HeldTerm;

        let solver = &mut super::super::Solver::new();
        let shared = InferVar::fresh(solver, 1);
        let unshared = InferVar::fresh(solver, 1);
        let wrap = |ty| {
            let term = HeldTerm::new(TypedExpr::var("p").with_ty(ty));
            Type::refined_one(Type::Base(BaseType::Int), Refinement::sharing(&term))
        };
        let mut ty = wrap(Type::Infer(Rc::clone(&shared)));
        for _ in 0..4 {
            ty = wrap(Type::Tuple(vec![ty.clone(), ty]));
        }
        let unshared_root = wrap(Type::Infer(Rc::clone(&unshared)));

        for limit in [1, 2] {
            let mut counts = HashMap::new();
            let mut visit = visit_handles(limit, |held| {
                if let Held::Infer(v) = held {
                    *counts.entry(v.uid).or_insert(0) += 1;
                }
            });
            ty.walk_held(&mut visit);
            unshared_root.walk_held(&mut visit);
            drop(visit);
            assert_eq!(
                counts,
                HashMap::from([(shared.uid, limit), (unshared.uid, 1)])
            );
        }
    }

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
                Refinement::born(HeldTerm::new(pred)),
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
                vars: rendered.sources(solver, false),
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
