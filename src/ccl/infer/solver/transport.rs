//! One walk over what a type, a term or a substitution holds, for every operation that makes it
//! stand somewhere else: a copy for a use (an instantiation or a specialization clone,
//! [`super::scheme`]) and a proxy at a shallower level (extrusion, [`super::constrain`]).
//!
//! The walk is the structure: which positions a constructor has, and the side each stands on.
//! What stands for a variable, a name or a held term at a position is the mode's ([`Transport`]):
//! a copy maps each variable above its cutoff to the variable's copy and renames the binders its
//! definition binds, and an extrusion maps each variable deeper than its target to the variable's
//! proxy there and keeps every name. A position a mode would map nothing in is left as it is.

use super::{Solver, levels::LevelSummary};
use crate::ccl::capabilities::{
    Capabilities, Capability, CapabilityRef, CapabilitySet, CapabilityVar, Effect, Raised, Repr,
    Requirement,
};
use crate::ccl::nominal::Variance;
use crate::ccl::subst::{DischargeSlot, Subst};
use crate::ccl::ty::{FunKind, FunKindVar, TypeChildMapper, TypePosition, WitnessId};
use crate::ccl::{Duplicate, InferVar, Name, Refinement, Type, TypedExpr};
use std::rc::Rc;

/// The side a position stands on: what flows into it (`Pos`), what it demands (`Neg`), or both,
/// at an invariant position (`Both`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Side {
    Pos,
    Neg,
    Both,
}

impl Side {
    /// The side of a position at `positive`'s polarity.
    pub(crate) fn of(positive: bool) -> Side {
        if positive { Side::Pos } else { Side::Neg }
    }

    /// The side of a contravariant position under this one.
    pub(crate) fn flip(self) -> Side {
        match self {
            Side::Pos => Side::Neg,
            Side::Neg => Side::Pos,
            Side::Both => Side::Both,
        }
    }

    /// The side of a direct type position under this one.
    pub(super) fn at_position(
        self,
        solver: &Solver,
        parent: &Type,
        role: TypePosition,
        child: &Type,
    ) -> Side {
        if self == Self::Both {
            return Self::Both;
        }
        match role {
            TypePosition::Covariant => self,
            TypePosition::Contravariant => self.flip(),
            TypePosition::Invariant => Self::Both,
            TypePosition::FunctionDomain => {
                let Type::Fun { fun_kind, .. } = parent else {
                    unreachable!("function domain")
                };
                if fun_kind.resolved_in(solver).is_data()
                    || matches!(child, Type::Infer(v) if v.names_domain(solver))
                {
                    Self::Both
                } else {
                    self.flip()
                }
            }
            TypePosition::NominalArgument(index) => {
                let Type::Nominal(decl, _) = parent else {
                    unreachable!("nominal argument")
                };
                match (decl.body().variances[index], child) {
                    (Variance::Covariant, _) | (Variance::Bipolar, Type::Split { .. }) => self,
                    (Variance::Contravariant, _) => self.flip(),
                    (Variance::Invariant | Variance::Bipolar, _) => Self::Both,
                }
            }
        }
    }

    /// Visit a scheme's covariant and contravariant positions. A function domain is
    /// contravariant once its kind is known compute. A nested scheme has its own positions.
    pub(super) fn walk_scheme_positions(
        self,
        solver: &Solver,
        ty: &Type,
        visit: &mut impl FnMut(&Type, Side),
    ) {
        if self == Self::Both || matches!(ty, Type::Poly(_)) {
            return;
        }
        visit(ty, self);
        ty.walk_positions(&mut |role, child| {
            if let (TypePosition::FunctionDomain, Type::Fun { fun_kind, .. }) = (role, ty)
                && fun_kind.resolved_in(solver) != crate::ccl::ty::KindPin::Compute
            {
                return;
            }
            self.at_position(solver, ty, role, child)
                .walk_scheme_positions(solver, child, visit);
        });
    }

    /// The directions a proxy for this side is related to its original in.
    pub(crate) fn directions(self) -> &'static [bool] {
        match self {
            Side::Pos => &[true],
            Side::Neg => &[false],
            Side::Both => &[true, false],
        }
    }
}

/// What stands for each variable, name and held term a walk meets ([`transport`]).
pub(crate) trait Transport {
    /// Whether `ty` holds anything this mode maps: a type that holds nothing is left as it is.
    fn level_summary<'a>(&mut self, solver: &Solver, ty: &'a Type) -> LevelSummary<'a>;
    fn reaches(&mut self, ty: &Type, level: crate::ccl::Level) -> bool;
    /// Whether a held term needs a new allocation. A copy can change binders and node identities
    /// even where no variable changes.
    fn reaches_held_term(&mut self, _solver: &Solver, _term: &crate::ccl::ty::HeldTerm) -> bool {
        true
    }
    fn held_term(
        &mut self,
        solver: &mut Solver,
        term: &Rc<crate::ccl::ty::HeldTerm>,
        label: crate::ccl::provenance::RewriteLabel,
    ) -> Rc<crate::ccl::ty::HeldTerm> {
        copy_held_term(solver, term, label, self)
    }
    /// What stands for the inference variable `v` at a position on `side`.
    fn var(&mut self, solver: &mut Solver, v: &Rc<InferVar>, side: Side) -> Type;
    /// What stands for the funkind variable `k` on `side`.
    fn kind(&mut self, solver: &mut Solver, k: &Rc<FunKindVar>, side: Side) -> Rc<FunKindVar>;
    /// What stands for the capability variable `v` on `side`.
    fn capability_var(
        &mut self,
        solver: &mut Solver,
        v: &Rc<CapabilityVar>,
        side: Side,
    ) -> Rc<CapabilityVar>;
    /// A checked expression only reads the capabilities of its evaluation.
    /// It cannot contribute argument evidence to a clause parameter.
    fn expression_capabilities(
        &mut self,
        _solver: &mut Solver,
        copied: Capabilities,
    ) -> Capabilities {
        copied
    }
    fn capability_union(
        &mut self,
        solver: &mut Solver,
        value: &Capabilities,
        side: Side,
        summary: Option<&LevelSummary<'_>>,
    ) -> Capabilities {
        transport_capability_union(solver, value, side, self, summary)
    }
    /// What stands for `r`, an ordering requirement, whole: its proof state is a run's, so a mode
    /// copies it or keeps it rather than walking it ([`transport_requirement`]).
    fn ordering(&mut self, solver: &mut Solver, r: &Requirement) -> Requirement;
    /// The raised exception `raised` at `ty`, the type this walk made of its type.
    fn raised(&mut self, raised: &Raised, ty: Type) -> Raised;
    /// The name a binder a type labels takes: a function's, a dependent tuple component's.
    fn label(&mut self, name: &Name) -> Name;
    /// The binder a witness reference names.
    fn witness(&mut self, w: &WitnessId) -> WitnessId;
    /// Enter a function's own witness binders before transporting their ranges and references.
    fn bind_witness(&mut self, _w: &WitnessId) {}
    /// A channel domain introduced at `at`.
    fn chan_dom(&mut self, solver: &mut Solver, ty: &Type) -> Type;
    /// An opened type parameter.
    fn param(&mut self, solver: &mut Solver, ty: &Type) -> Type;
    /// An application of an opened family parameter.
    fn family_app(&mut self, solver: &mut Solver, ty: &Type) -> Type;
    /// A polymorphic annotation in a type slot.
    fn poly(&mut self, solver: &mut Solver, ty: &Type, summary: &LevelSummary<'_>) -> Type;
    /// A family: its binders, its body. A copy names each binder anew.
    fn family(
        &mut self,
        solver: &mut Solver,
        ty: &Type,
        side: Side,
        summary: &LevelSummary<'_>,
    ) -> Type;
    /// A dependent tuple whose components need their binders while being transported.
    fn dependent_tuple(
        &mut self,
        _solver: &mut Solver,
        _ty: &Type,
        _side: Side,
        _summary: &LevelSummary<'_>,
    ) -> Option<Type> {
        None
    }
    /// Transport a function's codomain under the destination binder. The domain is still
    /// in the source types so any terms introduced by the transport can be copied once.
    fn codomain(
        &mut self,
        solver: &mut Solver,
        binder: &crate::ccl::FunBinder,
        domain: &Type,
        c: &Type,
        side: Side,
        summary: &LevelSummary<'_>,
    ) -> Type {
        let _ = (binder, domain);
        transport_at(solver, c, side, self, summary)
    }
    /// A function this walk built, finished as the mode needs: a copy places its parts under its
    /// kind's binders and gives a written sum binders of its own.
    fn function(&mut self, _solver: &mut Solver, out: Type) -> Type {
        out
    }
    /// The trait obligation a term's call holds.
    fn call_obligation(
        &mut self,
        _solver: &mut Solver,
        _slot: &mut crate::ccl::expr::CallObligation,
    ) {
    }
    /// The names a substitution's binders and terms take ([`transport_subst`]).
    fn rename_subst(&mut self, subst: Subst) -> Subst {
        subst
    }
}

/// `ty` as `t` makes it stand: every variable, name and held term in it mapped by `t`, each at
/// the side its position stands on under `side`.
pub(crate) fn transport<T: Transport + ?Sized>(
    solver: &mut Solver,
    ty: &Type,
    side: Side,
    t: &mut T,
) -> Type {
    let summary = t.level_summary(solver, ty);
    transport_at(solver, ty, side, t, &summary)
}

struct StructuralTransport<'a, 'root, T: ?Sized> {
    solver: &'a mut Solver,
    parent: &'a Type,
    side: Side,
    mode: &'a mut T,
    summary: &'a LevelSummary<'root>,
}

impl<T: Transport + ?Sized> TypeChildMapper for StructuralTransport<'_, '_, T> {
    fn child(&mut self, role: TypePosition, child: &Type) -> Type {
        let side = self.side.at_position(self.solver, self.parent, role, child);
        transport_at(self.solver, child, side, self.mode, self.summary)
    }
    fn label(&mut self, label: &Name) -> Name {
        self.mode.label(label)
    }
}

pub(super) fn transport_at<T: Transport + ?Sized>(
    solver: &mut Solver,
    ty: &Type,
    side: Side,
    t: &mut T,
    summary: &LevelSummary<'_>,
) -> Type {
    if !t.reaches(ty, summary.level(solver, ty)) {
        return ty.clone();
    }
    if matches!(ty, Type::DepTuple(_))
        && let Some(mapped) = t.dependent_tuple(solver, ty, side, summary)
    {
        return mapped;
    }
    if let Some(mapped) = ty.map_structural_children(&mut StructuralTransport {
        solver,
        parent: ty,
        side,
        mode: t,
        summary,
    }) {
        return mapped;
    }
    match ty {
        // A pre-inference annotation marker: `normalize_annotation` erases it before any
        // constraint is emitted.
        Type::BoundedHole(_) | Type::BarrierHole(_) => {
            unreachable!("{ty:?} reached the solver; `normalize_annotation` must erase it")
        }
        Type::Base(_)
        | Type::UIntRange(_)
        | Type::DataSource(_)
        | Type::Undetermined(_)
        | Type::Txn(_)
        | Type::Hole
        | Type::SharedHole(_) => ty.clone(),
        Type::FamilyApp(app) if app.param.generalized => {
            unreachable!("a generalized family is born after inference")
        }
        // A declared family parameter, as a declared parameter is, names no solver content.
        Type::FamilyApp(app) if app.param.opened_at.is_none() => {
            Type::FamilyApp(crate::ccl::ty::FamilyApp::new(
                Rc::clone(&app.param),
                transport_family_args(solver, app, t),
            ))
        }
        Type::FamilyApp(_) => t.family_app(solver, ty),
        Type::Family { .. } => t.family(solver, ty, side, summary),
        Type::ChanDom(..) => t.chan_dom(solver, ty),
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            capabilities,
        } => {
            let label = binder.map_names(|n| t.label(n));
            let domain_side = side.at_position(solver, ty, TypePosition::FunctionDomain, domain);
            for witness in fun_kind.witnesses() {
                t.bind_witness(witness.id());
            }
            let fun_kind = transport_fun_kind_at(solver, fun_kind, side, t, Some(summary));
            let copied_domain = transport_at(solver, domain, domain_side, t, summary);
            let codomain = t.codomain(solver, &label, domain, codomain, side, summary);
            // A function's capabilities are what calling it does, so they cross at the
            // function's side.
            let capabilities =
                transport_capabilities_at(solver, capabilities, side, t, Some(summary));
            let out = Type::Fun {
                binder: label,
                fun_kind,
                domain: Box::new(copied_domain),
                codomain: Box::new(codomain),
                capabilities,
            };
            t.function(solver, out)
        }
        Type::Tuple(_)
        | Type::OpenTuple(_)
        | Type::DepTuple(_)
        | Type::Nominal(..)
        | Type::Split { .. }
        | Type::Record(_)
        | Type::Variant(..)
        | Type::History { .. } => {
            unreachable!("ordinary structural children were mapped")
        }
        // A projection holds a term as a predicate does.
        Type::CollectionProjection(p) => Type::CollectionProjection(p.with_term(
            transport_held_term(solver, &p.term, "infer.transport_projection", t),
        )),
        Type::WitnessRef(w) => Type::WitnessRef(t.witness(w)),
        // Move the definition and its binder with the body. The exit also reaches a live
        // variable whose eventual type may read the binder.
        Type::Let(l) => {
            let name = t.label(&l.name);
            let exit = Subst::let_exit(name.clone(), Rc::clone(&l.definition));
            let exit = transport_subst(solver, &exit, t);
            if name != l.name {
                for (binder, definition) in exit.let_definitions() {
                    solver.declare_type_let(binder.clone(), Rc::clone(definition));
                }
            }
            let body = transport_at(solver, &l.body, side, t, summary);
            let body = if name == l.name {
                body
            } else {
                crate::ccl::ty::TypeLet::new(l.name.clone(), Rc::clone(&l.definition), body)
                    .body_as(&name)
            };
            exit.apply_type_in(solver, &body)
        }
        Type::Refinement(inner, refinements) => Type::refined(
            transport_at(solver, inner, side, t, summary),
            refinements
                .iter()
                .map(|r| transport_refinement(solver, r, t))
                .collect(),
        ),
        // A declared parameter names no solver content.
        Type::Param(param) if param.opened_at.is_none() => ty.clone(),
        Type::Param(_) => t.param(solver, ty),
        Type::Poly(_) => t.poly(solver, ty, summary),
        Type::Infer(v) => t.var(solver, v, side),
    }
}

fn transport_in<T: Transport + ?Sized>(
    solver: &mut Solver,
    ty: &Type,
    side: Side,
    t: &mut T,
    summary: Option<&LevelSummary<'_>>,
) -> Type {
    match summary {
        Some(summary) => transport_at(solver, ty, side, t, summary),
        None => transport(solver, ty, side, t),
    }
}

/// `kind` as `t` makes it stand on `side`: a variable through `t`, and a sum's candidates, which
/// the kind premise matches by value, on both sides.
pub(crate) fn transport_fun_kind<T: Transport + ?Sized>(
    solver: &mut Solver,
    kind: &FunKind,
    side: Side,
    t: &mut T,
) -> FunKind {
    transport_fun_kind_at(solver, kind, side, t, None)
}

fn transport_fun_kind_at<T: Transport + ?Sized>(
    solver: &mut Solver,
    kind: &FunKind,
    side: Side,
    t: &mut T,
    summary: Option<&LevelSummary<'_>>,
) -> FunKind {
    match kind {
        FunKind::Compute | FunKind::Data(None) => kind.clone(),
        FunKind::Data(Some(witnesses)) => FunKind::Data(Some(Rc::new(
            witnesses
                .iter()
                .map(|w| {
                    let binder = t.witness(w.id());
                    w.map_types(|c| transport_in(solver, c, Side::Both, t, summary))
                        .renamed(binder)
                })
                .collect(),
        ))),
        FunKind::Var(k) => FunKind::Var(t.kind(solver, k, side)),
    }
}

/// The arguments of a family application under the same transport as a held predicate.
pub(crate) fn transport_family_args<T: Transport + ?Sized>(
    solver: &mut Solver,
    app: &crate::ccl::ty::FamilyApp,
    t: &mut T,
) -> Vec<Rc<crate::ccl::ty::HeldTerm>> {
    app.args
        .iter()
        .map(|arg| transport_held_term(solver, &arg.term, "infer.transport_family_arg", t))
        .collect()
}

/// A refinement whose predicate's type slots `t` maps: a predicate is a term riding a type slot,
/// and the variables its slots hold stand where the type does.
pub(crate) fn transport_refinement<T: Transport + ?Sized>(
    solver: &mut Solver,
    r: &Refinement,
    t: &mut T,
) -> Refinement {
    Refinement::born(transport_held_term(
        solver,
        &r.predicate,
        "infer.transport_predicate",
        t,
    ))
}

/// Transport one held allocation. Where the mode keeps it, every existing node and cached read
/// remains valid.
pub(crate) fn transport_held_term<T: Transport + ?Sized>(
    solver: &mut Solver,
    original: &Rc<crate::ccl::ty::HeldTerm>,
    label: crate::ccl::provenance::RewriteLabel,
    t: &mut T,
) -> Rc<crate::ccl::ty::HeldTerm> {
    t.held_term(solver, original, label)
}

pub(super) fn copy_held_term<T: Transport + ?Sized>(
    solver: &mut Solver,
    original: &Rc<crate::ccl::ty::HeldTerm>,
    label: crate::ccl::provenance::RewriteLabel,
    t: &mut T,
) -> Rc<crate::ccl::ty::HeldTerm> {
    if !t.reaches_held_term(solver, original) {
        return Rc::clone(original);
    }
    let _f = crate::ccl::provenance::copy_frame(label);
    let mut term = original.term().duplicate();
    transport_term(solver, &mut term, t);
    crate::ccl::ty::HeldTerm::derived(term, original)
}

/// Map the variables, types and exclusions of a capability value. A catch or exclusion
/// is a test of a type, so its slots are invariant.
pub(crate) fn transport_capabilities<T: Transport + ?Sized>(
    solver: &mut Solver,
    capabilities: &Capabilities,
    side: Side,
    t: &mut T,
) -> Capabilities {
    transport_capabilities_at(solver, capabilities, side, t, None)
}

fn transport_capabilities_at<T: Transport + ?Sized>(
    solver: &mut Solver,
    capabilities: &Capabilities,
    side: Side,
    t: &mut T,
    summary: Option<&LevelSummary<'_>>,
) -> Capabilities {
    match capabilities.repr() {
        Repr::Var(v) => {
            let copy = t.capability_var(solver, v, side);
            if Rc::ptr_eq(v, &copy) {
                capabilities.clone()
            } else {
                Capabilities::var(copy)
            }
        }
        Repr::Split { accepted, provided } => {
            // The port roles, not the type's covariance, determine which
            // direction a proxy must relate at a written position.
            let a = t.capability_var(solver, accepted, Side::Neg);
            let d = t.capability_var(solver, provided, Side::Pos);
            if Rc::ptr_eq(accepted, &a) && Rc::ptr_eq(provided, &d) {
                capabilities.clone()
            } else {
                Capabilities::split(a, d)
            }
        }
        Repr::Clause(clause) if clause.set.is_empty() => capabilities.clone(),
        Repr::Clause(clause) => capabilities.with_stated_set(transport_capability_set(
            solver,
            &clause.set,
            side,
            t,
            summary,
        )),
        Repr::Children(_) => t.capability_union(solver, capabilities, side, summary),
    }
}

pub(super) fn transport_capability_union<T: Transport + ?Sized>(
    solver: &mut Solver,
    value: &Capabilities,
    side: Side,
    t: &mut T,
    summary: Option<&LevelSummary<'_>>,
) -> Capabilities {
    value.map_children(|part, catches| {
        let part = transport_capabilities_at(solver, part, side, t, summary);
        let catches = catches.map(|types| {
            Rc::from(
                types
                    .iter()
                    .map(|ty| transport_in(solver, ty, Side::Both, t, summary))
                    .collect::<Vec<_>>(),
            )
        });
        (part, catches)
    })
}

fn transport_capability_set<T: Transport + ?Sized>(
    solver: &mut Solver,
    set: &CapabilitySet,
    side: Side,
    t: &mut T,
    summary: Option<&LevelSummary<'_>>,
) -> CapabilitySet {
    let mut out = set.map_items(|item| transport_capability_ref(solver, item, side, t, summary));
    out.vars.clear();
    for source in set.vars.values() {
        let var = t.capability_var(solver, &source.var, side);
        crate::ccl::capabilities::CapabilitySource::insert(&mut out.vars, &var, source.at_position);
    }
    out
}

#[expect(
    clippy::mutable_key_type,
    reason = "capability ordering does not read solver caches"
)]
fn transport_exclusions<T: Transport + ?Sized>(
    solver: &mut Solver,
    exclusions: &std::collections::BTreeSet<Capability>,
    t: &mut T,
    summary: Option<&LevelSummary<'_>>,
) -> std::collections::BTreeSet<Capability> {
    exclusions
        .iter()
        .map(|item| transport_capability_ref(solver, item.as_ref(), Side::Both, t, summary))
        .collect()
}

/// `e` as `t` makes it stand on `side`: an exception's type through `t`, its site and instance as
/// [`Transport::raised`] keeps them. Every other effect names no type.
fn transport_effect<T: Transport + ?Sized>(
    solver: &mut Solver,
    e: &Effect,
    side: Side,
    t: &mut T,
    summary: Option<&LevelSummary<'_>>,
) -> Effect {
    match e {
        Effect::Raise(raised) => {
            let ty = transport_in(solver, &raised.ty, side, t, summary);
            Effect::Raise(t.raised(raised, ty))
        }
        e => e.clone(),
    }
}

/// `item` as `t` makes it stand on `side`, as [`transport_capabilities`] makes a set's requirements
/// and effects stand.
pub(crate) fn transport_capability<T: Transport + ?Sized>(
    solver: &mut Solver,
    item: &Capability,
    side: Side,
    t: &mut T,
) -> Capability {
    transport_capability_ref(solver, item.as_ref(), side, t, None)
}

fn transport_capability_ref<T: Transport + ?Sized>(
    solver: &mut Solver,
    item: CapabilityRef<'_>,
    side: Side,
    t: &mut T,
    summary: Option<&LevelSummary<'_>>,
) -> Capability {
    match item {
        CapabilityRef::Requires(r) => {
            Capability::Requires(transport_requirement_at(solver, r, t, summary))
        }
        CapabilityRef::Causes(e) => {
            Capability::Causes(transport_effect(solver, e, side, t, summary))
        }
        CapabilityRef::Param(p) => {
            let mut p = p.clone();
            p.except = transport_exclusions(solver, &p.except, t, summary);
            p.map_catch_types(|ty| transport_in(solver, ty, Side::Both, t, summary));
            Capability::Param(p)
        }
        CapabilityRef::Every(top) => Capability::Every(crate::ccl::capabilities::Every {
            except: transport_exclusions(solver, &top.except, t, summary),
            ..top.clone()
        }),
    }
}

/// `r` as `t` makes it stand: an ordering requirement whole, through [`Transport::ordering`], and a
/// trait requirement's types on both sides, as an invariant argument's are.
pub(crate) fn transport_requirement<T: Transport + ?Sized>(
    solver: &mut Solver,
    r: &Requirement,
    t: &mut T,
) -> Requirement {
    transport_requirement_at(solver, r, t, None)
}

fn transport_requirement_at<T: Transport + ?Sized>(
    solver: &mut Solver,
    r: &Requirement,
    t: &mut T,
    summary: Option<&LevelSummary<'_>>,
) -> Requirement {
    if r.ordering().is_some() {
        t.ordering(solver, r)
    } else {
        r.map_types(|ty| transport_in(solver, ty, Side::Both, t, summary))
    }
}

/// Map, in place, every type slot, both capability slots and the call obligation of `expr` and of
/// every term under it through `t`. A term's type slots have no side of their own, so each stands
/// on both. Its capabilities are what evaluating it does, which flows out of it, as a function's
/// capabilities flow out of a call: they stand on the positive side.
pub(crate) fn transport_term<T: Transport + ?Sized>(
    solver: &mut Solver,
    expr: &mut TypedExpr,
    t: &mut T,
) {
    expr.walk_type_slots_mut(|ty| *ty = transport(solver, ty, Side::Both, t));
    for slot in [&mut expr.capabilities, &mut expr.own_capabilities] {
        let copied = transport_capabilities(solver, slot, Side::Pos, t);
        *slot = t.expression_capabilities(solver, copied);
    }
    if let Some(slot) = expr.node.call_obligation_mut() {
        t.call_obligation(solver, slot);
    }
    expr.walk_children_mut(|c| transport_term(solver, c, t));
}

/// `subst` as `t` makes it stand: its names as `t` renames them, each term it discharges a binder
/// to mapped as a term is ([`transport_term`]), and its witness half's binders, eliminated kinds
/// and discharged types through `t`.
pub(crate) fn transport_subst<T: Transport + ?Sized>(
    solver: &mut Solver,
    subst: &Subst,
    t: &mut T,
) -> Subst {
    let mut subst = t.rename_subst(subst.clone());
    subst.visit_discharge_slots(|slot| match slot {
        slot @ DischargeSlot::Template(_) => slot.edit(|term| {
            transport_term(solver, term, t);
            true
        }),
        DischargeSlot::Held(term) => {
            *term = transport_held_term(solver, term, "infer.transport_discharge", t);
        }
    });
    // Copy kinds before reading the witness renames: a kind's copy assigns the identities
    // its witnesses take. Map each name before transporting the candidate types.
    let mut kinds = std::collections::HashMap::new();
    for k in subst.eliminated_kinds() {
        kinds
            .entry(k.uid)
            .or_insert_with(|| t.kind(solver, k, Side::Both));
    }
    let mut witnesses = std::collections::HashMap::new();
    for w in subst.witness_names() {
        witnesses.entry(w).or_insert_with(|| t.witness(&w));
    }
    subst.map_witness_half(
        |w| *witnesses.get(w).unwrap_or(w),
        |k| kinds.get(&k.uid).cloned().unwrap_or_else(|| Rc::clone(k)),
        |c| transport(solver, c, Side::Both, t),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::BaseType;

    #[test]
    fn structural_walks_and_mapping_agree_on_type_positions() {
        let mut split = Type::Split {
            input: Box::new(Type::Base(BaseType::Int)),
            output: Box::new(Type::Base(BaseType::Bool)),
        };
        let mut read = Vec::new();
        split.walk_positions(&mut |role, _| read.push(role));
        let mut write = Vec::new();
        split.walk_positions_mut(&mut |role, _| write.push(role));
        assert_eq!(read, [TypePosition::Contravariant, TypePosition::Covariant]);
        assert_eq!(write, read);
        struct Mapper(Vec<TypePosition>);
        impl TypeChildMapper for Mapper {
            fn child(&mut self, role: TypePosition, child: &Type) -> Type {
                self.0.push(role);
                child.clone()
            }
            fn label(&mut self, label: &Name) -> Name {
                label.clone()
            }
        }
        let mut mapper = Mapper(Vec::new());
        assert_eq!(split.map_structural_children(&mut mapper), Some(split));
        assert_eq!(mapper.0, read);
        let function = Type::data_fun(Type::Base(BaseType::Int), Type::Base(BaseType::Bool));
        read.clear();
        function.walk_positions(&mut |role, _| read.push(role));
        assert_eq!(
            read,
            [TypePosition::FunctionDomain, TypePosition::Covariant]
        );
        let solver = &Solver::new();
        let domain = function.domain().unwrap();
        assert_eq!(
            Side::Pos.at_position(solver, &function, TypePosition::FunctionDomain, &domain),
            Side::Both
        );
    }
}
