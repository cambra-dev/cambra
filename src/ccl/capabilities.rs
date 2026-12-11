//! What a call of a function reads from its context and contributes besides its
//! result: the `requires` and `causes` clauses of a function type
//! (`docs/chl-spec.md`, "6.9 Capabilities").
//!
//! [`Capabilities`] rides every [`Type::Fun`](crate::ccl::Type::Fun). A collection is a
//! data function, and its type's capabilities are always [`Capabilities::none`].

mod admission;
mod catch_flow;
use catch_flow::CatchFlow;

use crate::ccl::infer::solver::Closed;
use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::Vars;
use crate::ccl::infer::solver::constrain::ConstrainError;
use crate::ccl::infer::solver::held::HoldsSolverState;
use crate::ccl::infer::solver::state::Home as SolverHome;
use crate::ccl::infer::solver::var::{Solved, SolverVar};
use crate::ccl::place::{EvaluatedKey, Footprint, FootprintStep};
use crate::ccl::ty::RenderCtx;
use smol_str::SmolStr;
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fmt,
    hash::{Hash, Hasher},
    rc::{Rc, Weak},
    sync::atomic::{AtomicU32, Ordering},
};

use crate::ccl::{
    Level, Name,
    infer::solver::traits::{Supplier, Trait},
    infer_var::Telescope,
    names::Home,
    provenance::NodeId,
    ty::TraitRequirement,
};

/// A requirement carried by a function's `requires` clause: a context-supplied trait or the
/// compiler's conditional `OrderableIfRequiredBy` predicate. Instance-search requirements remain on
/// the polymorphic scheme (`docs/chl-spec.md`, "Discharging requirements and effects").
///
/// A conditional requirement has a stable identity while its operands are inferred. Its
/// instantiations have separate identities; renamed and rendered views share its proof state.
#[derive(Debug, Clone)]
pub struct Requirement(Rc<TraitRequirement>, RequirementOperands);

/// The proof identity of a conditional requirement, independent of any
/// operand view. Only a run-owned identity has a solver state slot.
#[derive(Debug)]
pub struct OrderingIdentity {
    pub(crate) id: u32,
    pub(crate) home: Option<SolverHome>,
    pub(crate) quantified: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum RequirementOperands {
    Types,
    Region(Footprint),
    Ordering(Rc<OrderableIfRequiredBy>),
}

/// The operands and scope of one conditional ordering requirement. Its capability variable
/// survives discharge of the body's outward capabilities.
#[derive(Debug, Clone)]
pub struct OrderableIfRequiredBy {
    pub(crate) identity: Rc<OrderingIdentity>,
    pub positions: crate::ccl::Type,
    pub capabilities: Capabilities,
    pub(crate) node: NodeId,
    pub(crate) source: NodeId,
    /// The collection whose domain supplies the positions of this iteration.
    /// A concrete carrier can omit the collection's result type.
    pub(crate) iter: Option<crate::ccl::Type>,
    /// The assumptions in scope where the requirement was made. A run records more as uses
    /// copy it ([`OrderableIfRequiredBy::assume_more`]); closing the requirement writes them
    /// here ([`Requirement::closed`]).
    pub(crate) assumptions: Vec<Rc<TraitRequirement>>,
    /// Whether this is a use's copy, located at the use rather than at the loop
    /// ([`Requirement::at_use`]).
    pub(crate) at_use: bool,
    /// Whether the requirement is satisfied, as the run decided it once it ended
    /// ([`Requirement::closed`]): the capabilities it reads are then a known set, which
    /// no longer says whether an effect input was open. `None` while the run lasts.
    pub(crate) decided: Option<bool>,
}

impl std::ops::Deref for OrderableIfRequiredBy {
    type Target = OrderingIdentity;
    fn deref(&self) -> &Self::Target {
        &self.identity
    }
}

/// What a run has recorded on an ordering requirement it made: its decision, once it makes one,
/// and the assumptions of the uses that copied it. The run's solver holds it
/// ([`crate::ccl::infer::solver::Solver::ordering_state`]); the requirement carries only what
/// is fixed when it is made, and, once closed, the run's decision ([`Requirement::closed`]).
#[derive(Debug, Default)]
pub(crate) struct OrderingState {
    decision: Option<bool>,
    assumed: Vec<Rc<TraitRequirement>>,
}

impl OrderableIfRequiredBy {
    pub(crate) fn binders(&self) -> &[(Option<Name>, crate::ccl::Type)] {
        match &self.positions {
            crate::ccl::Type::Family { binders, .. } => binders,
            _ => &[],
        }
    }

    /// The effect operand shares the positions' binders. References to the enclosing
    /// signature cross those binders on the way out of the operand.
    pub(crate) fn effect_scope(&self, outer: &Telescope) -> Telescope {
        let binders = self.binders();
        if binders.is_empty() {
            return outer.clone();
        }
        let width = binders.len() as u32;
        let enclosing = outer.iter().filter_map(|name| {
            name.pi_bound_index()
                .map(|index| name.at_pi_index(index + width))
        });
        let local = binders
            .iter()
            .rev()
            .enumerate()
            .map(|(index, (name, _))| match name {
                Some(name) => Name::pi_bound(index as u32, name),
                None => Name::pi_bound_bare(index as u32),
            });
        outer.rescoped(
            |name| name.pi_bound_index().is_some(),
            enclosing.chain(local),
        )
    }

    /// Only the iteration's kind and domain supply the witnesses of its positions.
    fn witness_carrier(ty: crate::ccl::Type) -> crate::ccl::Type {
        use crate::ccl::{BaseType, Type, ty::TypeLet};

        let (lets, bare) = TypeLet::peel(&ty);
        let Type::Fun {
            binder,
            fun_kind,
            domain,
            ..
        } = bare.peel_refinements()
        else {
            return ty;
        };
        let carrier = Type::Fun {
            binder: binder.clone(),
            fun_kind: fun_kind.clone(),
            domain: domain.clone(),
            codomain: Box::new(Type::Base(BaseType::Unit)),
            capabilities: Capabilities::none(),
        };
        TypeLet::rewrap(&lets, carrier)
    }

    /// Whether the requirement is satisfied, where that is decided: the decision a closed
    /// requirement carries, or the one its run has made ([`Self::decide`]). `None` while it is
    /// not, when [`Requirement::is_satisfied`] answers from what its capabilities say so far.
    pub(crate) fn decision(&self, vars: &dyn Vars) -> Option<bool> {
        self.decided.or_else(|| {
            self.home?;
            vars.solver().ordering_state(self).decision
        })
    }

    /// Decide whether the requirement is satisfied: `InferCtx::check_loop_orders`, once
    /// emission is done, or a loop that is ordered as it is emitted.
    pub(crate) fn decide(&self, solver: &mut Solver, satisfied: bool) {
        solver.ordering_state_mut(self).decision = Some(satisfied);
    }

    /// The assumptions the requirement is checked under: those where it was made and those its
    /// run has recorded since.
    pub(crate) fn assumptions(&self, solver: &Solver) -> Vec<Rc<TraitRequirement>> {
        let mut out = self.assumptions.clone();
        if self.decided.is_none() && self.home.is_some() {
            out.extend(solver.ordering_state(self).assumed.iter().cloned());
        }
        out
    }

    /// Record `more` assumptions, a use's that copied the requirement.
    pub(crate) fn assume_more(
        &self,
        solver: &mut Solver,
        more: impl IntoIterator<Item = Rc<TraitRequirement>>,
    ) {
        solver.ordering_state_mut(self).assumed.extend(more);
    }

    pub(crate) fn position_type(&self, vars: &mut dyn Vars) -> crate::ccl::Type {
        use crate::ccl::{Type, ty::TypeKind};
        let resolve = |vars: &mut dyn Vars, t: &Type| {
            vars.solving(|solver| crate::ccl::infer::solve::resolve_var_type(solver, t))
                .unwrap_or_else(|_| t.clone())
        };
        let positions = resolve(vars, &self.positions);
        if matches!(positions.former(), Type::Infer(_)) {
            return self.positions.clone();
        }
        let Type::WitnessRef(id) = positions.peel_refinements() else {
            return positions;
        };
        let Some(iter) = &self.iter else {
            return positions;
        };
        let iter = resolve(vars, iter);
        let kind = match iter.lets_distributed().peel_refinements().sum() {
            Some([only]) => Some(only.type_kind()),
            Some(ws) => ws.iter().find(|w| w.id() == id).map(|w| w.type_kind()),
            None => None,
        }
        .or_else(
            || match self.positions.lets_distributed().peel_refinements() {
                Type::Infer(v) => v.witness_scope_kinds(vars.solver()).iter().find_map(|k| {
                    let k: &Rc<crate::ccl::ty::FunKindVar> = k;
                    let index = k.binder_position(vars, id)?;
                    let carrier = Type::Fun {
                        binder: crate::ccl::FunBinder::None,
                        fun_kind: crate::ccl::ty::FunKind::Var(Rc::clone(k)),
                        domain: Box::new(self.positions.clone()),
                        codomain: Box::new(Type::Base(crate::ccl::BaseType::Unit)),
                        capabilities: Capabilities::none(),
                    };
                    let carrier = resolve(vars, &carrier);
                    carrier.sum()?.get(index).map(|w| w.type_kind())
                }),
                _ => None,
            },
        );
        match kind {
            Some(TypeKind::SubtypesOf(key)) => *key,
            Some(TypeKind::UIntRanges) => Type::Base(crate::ccl::BaseType::UInt),
            Some(TypeKind::Enumerated(types)) if types.len() == 1 => types[0].clone(),
            _ => positions,
        }
    }

    /// The scope of a requirement over `Keys(c)`, with the collection bound last.
    pub(crate) fn quantified_key_binders(&self) -> Option<&[(Option<Name>, crate::ccl::Type)]> {
        use crate::ccl::{Type, TypedExprNode, ty::CollectionPart};

        let Type::Family { binders, body } = &self.positions else {
            return None;
        };
        if let Type::CollectionProjection(keys) = &**body
            && !binders.is_empty()
            && keys.part == CollectionPart::Keys
            && matches!(&keys.term.node, TypedExprNode::Var(n)
                if n.pi_bound_index() == Some(0) && n.pi_bound_component().is_none())
        {
            Some(binders)
        } else {
            None
        }
    }

    /// The collection type when the range has no other quantified values.
    pub(crate) fn quantified_key_source(&self) -> Option<&crate::ccl::Type> {
        let [(Some(_), collection)] = self.quantified_key_binders()? else {
            return None;
        };
        let crate::ccl::Type::Family { body, .. } = &self.positions else {
            return None;
        };
        let crate::ccl::Type::CollectionProjection(keys) = &**body else {
            return None;
        };
        crate::ccl::ty::alpha_eq(&keys.term.ty, collection).then_some(collection)
    }

    /// Compare ranges under the same sequence of quantified values.
    fn covers_key_family(&self, solver: &mut Solver, required: &Self, at_solution: bool) -> bool {
        use crate::ccl::{
            Type, TypedExprNode,
            subst::Subst,
            ty::{CollectionPart, alpha_eq},
        };

        let (Some(allowed), Some(actual)) = (
            self.quantified_key_binders(),
            required.quantified_key_binders(),
        ) else {
            return false;
        };
        if allowed.len() != actual.len() {
            return false;
        }
        solver.read(|solver| {
            let mut align = Subst::id();
            let mut aligned_values = BTreeSet::new();
            for ((allowed_name, allowed), (actual_name, actual)) in allowed.iter().zip(actual) {
                let same_keys = match (allowed, actual) {
                    (Type::CollectionProjection(a), Type::CollectionProjection(b))
                        if a.part == CollectionPart::Keys && b.part == CollectionPart::Keys =>
                    {
                        matches!((&a.term.node, &b.term.node), (TypedExprNode::Var(a), TypedExprNode::Var(b))
                            if align.renamed(a).unwrap_or(a) == b && aligned_values.contains(b))
                    }
                    _ => false,
                };
                if !same_keys {
                    let allowed = align.apply_type_in(solver, allowed);
                    let covered = actual.find_same_scope_bound(solver, false, |bound|
                        alpha_eq(bound, &allowed).then_some(())
                    ).is_some();
                    if !covered {
                        // A later input can widen a range. Only the final check can
                        // use the chosen value types of the two binders.
                        use crate::ccl::infer::solve::resolve_var_type;
                        if !at_solution || !matches!(
                            (resolve_var_type(solver, actual), resolve_var_type(solver, &allowed)),
                            (Ok(actual), Ok(allowed)) if alpha_eq(&actual, &allowed)
                        ) {
                            return false;
                        }
                    }
                }
                match (allowed_name, actual_name) {
                    (Some(a), Some(b)) => {
                        align = align.extended_rename(a.clone(), b.clone());
                        aligned_values.insert(b.clone());
                    }
                    (None, None) => (),
                    _ => return false,
                }
            }
            true
        })
    }

    /// Whether this requirement covers the keys that `required` demands.
    fn covers_positions(&self, vars: &mut dyn Vars, required: &Self) -> bool {
        use crate::ccl::{Type, ty::alpha_eq};

        if matches!(&self.positions, Type::Family { .. })
            && alpha_eq(&self.positions, &required.positions)
        {
            return true;
        }
        if vars
            .run_mut()
            .is_some_and(|solver| self.covers_key_family(solver, required, false))
        {
            return true;
        }
        if let Some(collection) = self.quantified_key_source()
            && let Some(solver) = vars.run()
        {
            // A requirement on each collection value also holds on values of a
            // subtype. Follow only upper bounds that preserve the value's scope.
            if required.quantified_key_source().is_some_and(|required| {
                required
                    .find_same_scope_bound(solver, false, |bound| {
                        alpha_eq(collection, bound).then_some(())
                    })
                    .is_some()
            }) {
                return true;
            }
            if let Some(iter) = &required.iter
                // A concrete witness carrier keeps the domain but discards the element type.
                // Here the quantified range must be the exact type of the iteration source.
                && !matches!(iter.former(), Type::Fun { .. })
                && alpha_eq(collection, iter)
                && crate::ccl::infer::solver::generalize::reads_collection_domain(
                    solver,
                    iter,
                    &required.positions,
                )
            {
                return true;
            }
        }
        let resolve = |vars: &mut dyn Vars, ty: &Type| {
            vars.solving(|solver| crate::ccl::infer::solve::resolve_var_type(solver, ty))
                .unwrap_or_else(|_| ty.clone())
        };
        let actual = required.position_type(vars);
        let allowed = self.position_type(vars);
        resolve(vars, &actual) == resolve(vars, &allowed)
    }

    fn covers_effects(&self, vars: &mut dyn Vars, required: &Self) -> bool {
        let required = required.capabilities.causes_set(vars);
        let stated = self.capabilities.causes_set(vars);
        required
            .items()
            .filter(|i| i.of_causes())
            .all(|i| stated.states(vars, &i))
    }

    /// The condition orders the loop independently of a use's supplied effects.
    pub(crate) fn requires_order(&self, solver: &mut Solver) -> bool {
        self.capabilities
            .known_set()
            .is_some_and(|set| set.items().any(|item| item.orders_a_loop(solver)))
    }

    /// A fixed condition supplies the ordinary judgment for positions it covers.
    pub(crate) fn supplies_order(&self, solver: &mut Solver, required: &Self) -> bool {
        self.requires_order(solver) && self.covers_positions(solver, required)
    }

    /// The source type for an ordering expressed over a collection's keys.
    pub(crate) fn projection_source(&self) -> Option<&crate::ccl::Type> {
        use crate::ccl::{
            Type,
            ty::{CollectionPart, cmp_type_for_term},
        };

        let iter = self.iter.as_ref()?;
        if matches!(
            iter.former(),
            Type::Infer(_) | Type::Param(_) | Type::FamilyApp(_)
        ) {
            return Some(iter);
        }
        // A structural carrier kept only the witnesses. The exact key projection
        // retains the full source type, including the scope of its element type.
        if let Type::CollectionProjection(keys) = &self.positions
            && keys.part == CollectionPart::Keys
            && cmp_type_for_term(&Self::witness_carrier(keys.term.ty.clone()), iter).is_eq()
        {
            return Some(&keys.term.ty);
        }
        None
    }
}

impl PartialEq for OrderableIfRequiredBy {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}
impl Eq for OrderableIfRequiredBy {}
impl Hash for OrderableIfRequiredBy {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

/// The ordering requirements the run has recorded ([`Requirement::record`]).
pub(crate) fn order_requirements(solver: &Solver, from: CapabilityCheckpoint) -> Vec<Requirement> {
    solver.capability_run().order_requirements[from.order_requirements..].to_vec()
}
pub(crate) fn registered_ordering(solver: &Solver, id: u32) -> Option<&Requirement> {
    let run = solver.capability_run();
    run.order_by_id
        .get(&id)
        .map(|index| &run.order_requirements[*index])
}

fn next_ordering_id() -> u32 {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

impl Requirement {
    fn of_types(trait_: Trait, args: Vec<crate::ccl::Type>) -> Requirement {
        debug_assert!(
            trait_.supplied_by != Supplier::Instances
                && trait_.arity() == args.len()
                && trait_.term_params.is_empty(),
            "a context requirement matches its trait arity"
        );
        Requirement(
            Rc::new(TraitRequirement {
                trait_,
                args,
                terms: Vec::new(),
                effect_assoc: Vec::new(),
                assoc: Vec::new(),
                binders: Vec::new(),
                output_refinement: None,
                at: None,
                obligation_source: None,
            }),
            RequirementOperands::Types,
        )
    }

    /// A run's ordering requirement: `solver` holds its proof state ([`OrderingState`]).
    pub(crate) fn orderable_if_required_by(
        solver: &mut Solver,
        positions: crate::ccl::Type,
        capabilities: Capabilities,
        node: NodeId,
        source: NodeId,
        iter: Option<crate::ccl::Type>,
        assumptions: Vec<Rc<TraitRequirement>>,
    ) -> Requirement {
        let home = solver.next_ordering_home();
        let r = Self::new_ordering(
            Some(home),
            positions,
            capabilities,
            node,
            source,
            iter,
            assumptions,
        );
        solver.adopt_ordering(r.ordering().expect("an ordering requirement"));
        r
    }

    /// The ordering requirement a clause writes, which no run holds yet: inference makes a
    /// run's own of it before reading it (`InferCtx::stated_capability`).
    pub(crate) fn written_orderable_if_required_by(
        positions: crate::ccl::Type,
        capabilities: Capabilities,
    ) -> Requirement {
        Self::new_ordering(
            None,
            positions,
            capabilities,
            NodeId::PLACEHOLDER,
            NodeId::PLACEHOLDER,
            None,
            Vec::new(),
        )
    }

    fn new_ordering(
        home: Option<SolverHome>,
        positions: crate::ccl::Type,
        capabilities: Capabilities,
        node: NodeId,
        source: NodeId,
        iter: Option<crate::ccl::Type>,
        assumptions: Vec<Rc<TraitRequirement>>,
    ) -> Requirement {
        Requirement(
            Rc::new(TraitRequirement {
                trait_: Trait::orderable_if_required_by(),
                args: Vec::new(),
                terms: Vec::new(),
                effect_assoc: Vec::new(),
                assoc: Vec::new(),
                binders: Vec::new(),
                output_refinement: None,
                at: None,
                obligation_source: None,
            }),
            RequirementOperands::Ordering(Rc::new(OrderableIfRequiredBy {
                identity: Rc::new(OrderingIdentity {
                    id: next_ordering_id(),
                    home,
                    quantified: false,
                }),
                positions,
                capabilities,
                node,
                source,
                iter: iter.map(OrderableIfRequiredBy::witness_carrier),
                assumptions,
                at_use: false,
                decided: None,
            })),
        )
    }

    /// Declare the proof identity of a conditional premise. Its operand views
    /// are types, and none carries a decision from the defining run.
    pub(crate) fn quantified_ordering(&self, solver: &Solver) -> Self {
        let mut order = (**self.ordering().expect("conditional ordering premise")).clone();
        order.assumptions = order.assumptions(solver);
        order.identity = Rc::new(OrderingIdentity {
            id: next_ordering_id(),
            home: None,
            quantified: true,
        });
        order.decided = None;
        order.at_use = false;
        Self(
            self.0.clone(),
            RequirementOperands::Ordering(Rc::new(order)),
        )
    }

    /// A distinct view of one quantified or instantiated proof, with the
    /// operands of this occurrence rather than those of an earlier occurrence.
    pub(crate) fn ordering_view(
        &self,
        identity: &Requirement,
        assumptions: Vec<Rc<TraitRequirement>>,
    ) -> Self {
        let mut view = (**self.ordering().expect("conditional ordering view")).clone();
        let id = identity.ordering().expect("conditional ordering identity");
        view.identity = Rc::clone(&id.identity);
        view.decided = id.decided;
        view.at_use = id.at_use;
        view.node = id.node;
        view.source = id.source;
        view.assumptions = assumptions;
        Self(self.0.clone(), RequirementOperands::Ordering(Rc::new(view)))
    }

    /// Write the domain of an abstract iteration source as a family over that source's
    /// values and the binders its type reads.
    pub(crate) fn project_ordering_positions(
        &mut self,
        solver: &mut Solver,
        collection: crate::ccl::Type,
        mut binders: Vec<(Name, crate::ccl::Type)>,
    ) {
        use crate::ccl::{
            Expr, Type,
            ty::{CollectionProjection, HeldTerm},
        };

        let RequirementOperands::Ordering(order) = &mut self.1 else {
            return;
        };
        let _frame = crate::ccl::provenance::enter(
            order.source,
            "infer.iteration_key_family",
            crate::ccl::provenance::Nature::Machinery,
        );
        let name = Name::fresh("c");
        let value = HeldTerm::new(Expr::var(name.clone()).with_ty(collection.clone()));
        let keys = Type::CollectionProjection(CollectionProjection::keys(value));
        binders.push((name, collection));
        self.bind_ordering_positions(solver, binders, keys);
    }

    /// The positions now account for their own witnesses and local indices.
    pub(crate) fn bind_ordering_positions(
        &mut self,
        solver: &mut Solver,
        binders: Vec<(Name, crate::ccl::Type)>,
        positions: crate::ccl::Type,
    ) {
        if let RequirementOperands::Ordering(order) = &mut self.1 {
            let order = Rc::make_mut(order);
            order.positions = if binders.is_empty() {
                positions
            } else {
                crate::ccl::Type::family(solver, binders, positions)
            };
            order.iter = None;
        }
    }

    pub(crate) fn instantiate_ordering_identity(
        &self,
        solver: &mut Solver,
    ) -> Rc<OrderingIdentity> {
        assert!(self.ordering().expect("ordering declaration").quantified);
        let identity = Rc::new(OrderingIdentity {
            id: next_ordering_id(),
            home: Some(solver.next_ordering_home()),
            quantified: false,
        });
        solver.adopt_ordering_identity(&identity);
        identity
    }

    pub(crate) fn instantiated_ordering_view(
        &self,
        identity: &Rc<OrderingIdentity>,
        at: NodeId,
        positions: crate::ccl::Type,
        capabilities: Capabilities,
        iter: Option<crate::ccl::Type>,
        assumptions: Vec<Rc<TraitRequirement>>,
    ) -> Self {
        let mut view = (**self.ordering().expect("ordering view")).clone();
        assert!(view.quantified && !identity.quantified);
        view.identity = Rc::clone(identity);
        view.positions = positions;
        view.capabilities = capabilities;
        view.iter = iter;
        view.assumptions = assumptions;
        view.decided = None;
        view.node = at;
        view.source = at;
        view.at_use = true;
        Self(self.0.clone(), RequirementOperands::Ordering(Rc::new(view)))
    }

    /// This ordering requirement as a use's copy, which a refusal reports at the use. The same
    /// requirement, with the same proof state: only where it is reported differs.
    pub(crate) fn at_use(mut self) -> Requirement {
        let mut order = (**self.ordering().expect("an ordering requirement")).clone();
        order.at_use = true;
        self.1 = RequirementOperands::Ordering(Rc::new(order));
        self
    }

    pub(crate) fn record(&self, solver: &mut Solver) {
        let Some(order) = self.ordering() else {
            return;
        };
        assert!(
            !order.quantified,
            "a declared proof is registered only at its instance"
        );
        let run = solver.capability_run_mut();
        if let std::collections::hash_map::Entry::Vacant(entry) = run.order_by_id.entry(order.id) {
            entry.insert(run.order_requirements.len());
            run.order_requirements.push(self.clone());
        }
    }

    pub fn ordering(&self) -> Option<&Rc<OrderableIfRequiredBy>> {
        match &self.1 {
            RequirementOperands::Ordering(order) => Some(order),
            _ => None,
        }
    }

    /// Whether stating `other` meets this requirement. Two transaction requirements meet each
    /// other when their realms are the same type once resolved.
    pub(crate) fn implied_by(&self, vars: &mut dyn Vars, other: &Requirement) -> bool {
        if self.transaction_realm().is_some() && other.transaction_realm().is_some() {
            return self == other || self.resolved_types(vars) == other.resolved_types(vars);
        }
        let (Some(required), Some(stated)) = (self.ordering(), other.ordering()) else {
            return self == other
                || Capability::Requires(other.clone())
                    .covers_access(&Capability::Requires(self.clone()));
        };
        stated.covers_positions(vars, required) && stated.covers_effects(vars, required)
    }

    /// This ordering requirement as its run leaves it: `positions` and `capabilities` closed,
    /// with nothing of the run's left in them, whether it is satisfied decided by the run, and
    /// the assumptions the run recorded on it written into it.
    pub(crate) fn closed(
        &self,
        solver: &Solver,
        positions: crate::ccl::Type,
        capabilities: Capabilities,
        satisfied: bool,
    ) -> Self {
        let mut order = (**self.ordering().expect("an ordering requirement")).clone();
        order.assumptions = order.assumptions(solver);
        order.positions = positions;
        order.capabilities = capabilities;
        order.decided = Some(satisfied);
        Self(
            Rc::clone(&self.0),
            RequirementOperands::Ordering(Rc::new(order)),
        )
    }

    /// This requirement with each type its trait requirement holds replaced by `f`'s answer;
    /// an ordering requirement's own state is its copy's ([`Self::with_ordering`]).
    pub(crate) fn map_types(&self, f: impl FnMut(&crate::ccl::Type) -> crate::ccl::Type) -> Self {
        Self(Rc::new(self.0.map_types(f)), self.1.clone())
    }

    pub(crate) fn requirement(&self) -> &TraitRequirement {
        &self.0
    }

    /// The types [`Self::map_types`] maps: a requirement's type operands.
    pub(crate) fn types(&self) -> &[crate::ccl::Type] {
        match &self.1 {
            RequirementOperands::Types => &self.0.args,
            RequirementOperands::Region(_) | RequirementOperands::Ordering(_) => &[],
        }
    }

    pub(crate) fn with_ordering(
        &self,
        positions: crate::ccl::Type,
        capabilities: Capabilities,
    ) -> Self {
        let mut order = (**self.ordering().expect("an ordering requirement")).clone();
        order.positions = positions;
        order.capabilities = capabilities;
        Self(
            Rc::clone(&self.0),
            RequirementOperands::Ordering(Rc::new(order)),
        )
    }

    #[expect(
        clippy::mutable_key_type,
        reason = "requirements hash conditional operands by stable identity"
    )]
    pub fn is_satisfied(&self, vars: &mut dyn Vars) -> bool {
        let Some(r) = self.ordering() else {
            return false;
        };
        assert!(
            !r.quantified,
            "a conditional proof must be instantiated before it is checked"
        );
        if let Some(decision) = r.decision(vars) {
            return decision;
        }
        if r.capabilities.provided_var().is_none() {
            let set = r.capabilities.set_in(vars);
            if !set.vars.is_empty() || set.params.iter().any(|p| p.of_causes) {
                return false;
            }
        }
        let capabilities = match r.capabilities.repr() {
            Repr::Var(v) | Repr::Split { provided: v, .. } => {
                if v.has_open_ordering_input(vars.solver_mut()) {
                    return false;
                }
                v.resolved_causes(vars.solver_mut())
            }
            _ => Capabilities::capabilities_of(vars, &r.capabilities)
                .into_iter()
                .collect(),
        };
        !capabilities.iter().any(|c| c.item.may_order_a_loop(vars))
    }

    /// A generated ordering requirement whose positions are orderable or whose
    /// effects cannot order the loop. The run keeps the requirement for its own checks.
    pub(crate) fn discharged_in_scheme(
        &self,
        solver: &Solver,
        cutoff: Level,
        boundary: &HashSet<CapabilityVarId>,
        keys_are_orderable: impl FnOnce(&OrderableIfRequiredBy) -> bool,
    ) -> bool {
        let Some(order) = self.ordering() else {
            return false;
        };
        order.iter.is_some()
            && !order.quantified
            && (order.capabilities.cannot_order_statically()
                || order
                    .capabilities
                    .provided_var()
                    .is_some_and(|v| v.cannot_order_at_use(solver, cutoff, boundary))
                || keys_are_orderable(order))
    }

    /// The snapshot of a transaction in the realm `realm`, which a `with begin(realm):` block
    /// supplies to its body.
    pub fn transaction_in(realm: &crate::ccl::Type) -> Requirement {
        debug_assert!(
            !realm.is_txn(),
            "a transaction requirement names its realm, not its commit domain"
        );
        Self::of_types(Trait::transaction(), vec![realm.clone()])
    }

    /// The transaction a block whose commit domain is `domain` supplies to its body.
    pub fn transaction_of_domain(domain: &crate::ccl::Type) -> Requirement {
        Self::transaction_in(
            domain
                .transaction_realm()
                .expect("a block's domain is a commit domain"),
        )
    }

    /// The realm of the transaction this requires, if it requires one.
    pub fn transaction_realm(&self) -> Option<&crate::ccl::Type> {
        (self.0.trait_ == Trait::transaction()).then(|| &self.0.args[0])
    }

    pub(crate) fn resolved_types(&self, vars: &mut dyn Vars) -> Self {
        self.map_types(|ty| {
            if !crate::ccl::subst::type_contains_infer(ty) {
                return ty.clone();
            }
            vars.solving(|solver| crate::ccl::infer::solve::resolve_var_type(solver, ty))
                .unwrap_or_else(|_| ty.clone())
        })
    }

    /// An input from outside the program: opening a source, or a reading.
    pub fn observe_world() -> Requirement {
        Requirement::of_types(Trait::observe_world(), Vec::new())
    }

    /// The history of the root cell `x` binds, which the run supplies and a read
    /// of it reads.
    pub fn read_cell(x: Name) -> Requirement {
        Self::read_cell_region(x.into())
    }

    /// Whether this reads a root cell, rather than an induction variable.
    pub fn reads_cell(&self) -> bool {
        self.0.trait_ == Trait::read_cell()
    }

    pub fn read_cell_region(region: Footprint) -> Requirement {
        Self::read_region_of(Trait::read_cell(), region)
    }

    /// A position in the history of the induction variable `x` binds, which a read of it stands
    /// at.
    pub fn read(x: Name) -> Requirement {
        Self::read_region(x.into())
    }

    pub fn read_region(region: Footprint) -> Requirement {
        Self::read_region_of(Trait::read(), region)
    }

    fn read_region_of(trait_: Trait, region: Footprint) -> Requirement {
        debug_assert!(trait_.arity() == 0 && trait_.term_params.len() == 1);
        Requirement(
            Rc::new(TraitRequirement {
                trait_,
                args: Vec::new(),
                terms: Vec::new(),
                effect_assoc: Vec::new(),
                assoc: Vec::new(),
                binders: Vec::new(),
                output_refinement: None,
                at: None,
                obligation_source: None,
            }),
            RequirementOperands::Region(region),
        )
    }

    pub fn footprint(&self) -> Option<&Footprint> {
        match &self.1 {
            RequirementOperands::Region(region) => Some(region),
            _ => None,
        }
    }

    /// This requirement with `f` applied to each term argument.
    pub fn map_terms(&self, f: &mut dyn FnMut(&Name) -> Name) -> Requirement {
        if let Some(order) = self.ordering() {
            let capabilities = match order.capabilities.repr() {
                Repr::Clause(w) => Capabilities::from_clause(w.map_names(f)),
                Repr::Var(_) | Repr::Split { .. } => order.capabilities.clone(),
                Repr::Children(_) => unreachable!("a node's union is in no type"),
            };
            return self.with_ordering(order.positions.clone(), capabilities);
        }
        match self.footprint() {
            Some(region) => Self::read_region_of(
                self.0.trait_.clone(),
                Footprint {
                    root: f(&region.root),
                    path: region.path.iter().map(|step| step.map_name(f)).collect(),
                },
            ),
            None => self.clone(),
        }
    }

    pub fn trait_(&self) -> &Trait {
        &self.0.trait_
    }
}

impl PartialOrd for Requirement {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Context requirements compare by trait and terms; conditional requirements by identity.
impl Requirement {
    fn cmp_identity(&self, other: &Self) -> std::cmp::Ordering {
        let key = |r: &Requirement| (r.0.trait_.supplied_by, r.0.trait_.clone());
        key(self)
            .cmp(&key(other))
            .then_with(|| self.footprint().cmp(&other.footprint()))
            .then_with(
                || match (self.transaction_realm(), other.transaction_realm()) {
                    (Some(a), Some(b)) if a != b => crate::ccl::ty::cmp_type_for_term(a, b),
                    _ => std::cmp::Ordering::Equal,
                },
            )
            .then_with(|| {
                self.ordering()
                    .map(|r| r.id)
                    .cmp(&other.ordering().map(|r| r.id))
            })
    }
}

impl Ord for Requirement {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if self.ordering().is_some_and(|o| o.quantified)
            && other.ordering().is_some_and(|o| o.quantified)
        {
            cmp_requirement_scheme(self, other)
        } else {
            self.cmp_identity(other)
        }
    }
}
impl PartialEq for Requirement {
    fn eq(&self, other: &Self) -> bool {
        if self.ordering().is_some_and(|o| o.quantified)
            && other.ordering().is_some_and(|o| o.quantified)
        {
            cmp_requirement_scheme(self, other).is_eq()
        } else {
            self.0 == other.0 && self.1 == other.1
        }
    }
}
impl Eq for Requirement {}
impl Hash for Requirement {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
        self.1.hash(state);
    }
}

/// An output of a call besides its result (`docs/chl-spec.md`, "6.9 Capabilities").
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Effect {
    /// A write to the induction variable the name binds.
    Write(Footprint),
    /// A write to the root cell the name binds, which belongs to the run, so no
    /// scope discharges it (`docs/chl-spec.md`, "Discharging requirements and effects").
    WriteCell(Footprint),
    /// A contribution to the feed the name binds.
    Append(Name),
    /// The transaction a `with begin():` block runs.
    RunTransaction,
    /// An output outside the program. Only a contribution to a feed a sink binds causes it
    /// today ([`Effect::contributes_to_a_feed`]).
    AffectWorld,
    /// An exception, raised at one site and of one type (`docs/chl-spec.md`, "Exceptions").
    Raise(Raised),
}

/// The exception a `raise` makes: where it is raised, and its type.
///
/// Equality, ordering and hashing read the site and the instance alone. The type may still be
/// an inference variable when the capability is recorded, and two capabilities from one site are
/// two capabilities only where they are two instances: each use of a polymorphic function copies
/// its capabilities, the type freshened with the rest of its type, and the copy is a new instance
/// ([`Raised::instantiated`]).
#[derive(Debug, Clone)]
pub struct Raised {
    pub site: NodeId,
    pub instance: ExceptionInstance,
    pub ty: crate::ccl::Type,
}

/// Which copy of a `raise`'s exception an exception is: each copy it was made by, innermost
/// first. Empty for the exception the definition holding the `raise` records.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExceptionInstance(Rc<[InstanceStep]>);

/// One copy an [`ExceptionInstance`] was made by.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum InstanceStep {
    /// A copy made for the use at this node: its instantiation's and its specialization
    /// clone's alike.
    Use(NodeId),
    /// A copy no use makes, distinct from every other.
    Unattributed(u32),
}

impl ExceptionInstance {
    fn then(&self, step: InstanceStep) -> Self {
        ExceptionInstance(self.0.iter().copied().chain([step]).collect())
    }

    /// Insert a use into the path before any of its enclosing copies that this
    /// exception already holds.
    pub(crate) fn under(&self, node: NodeId, enclosing: Option<&Self>) -> Self {
        self.with_enclosing(Some(InstanceStep::Use(node)), enclosing)
    }

    /// An exception stated in a copied annotation holds the annotation's enclosing
    /// copies, but no additional use of its own.
    pub(crate) fn in_enclosing(&self, enclosing: &Self) -> Self {
        self.with_enclosing(None, Some(enclosing))
    }

    fn with_enclosing(&self, step: Option<InstanceStep>, enclosing: Option<&Self>) -> Self {
        let outer = enclosing.map_or(&[][..], |path| path.0.as_ref());
        let common = self
            .0
            .iter()
            .rev()
            .zip(outer.iter().rev())
            .take_while(|(a, b)| a == b)
            .count();
        Self(
            self.0[..self.0.len() - common]
                .iter()
                .copied()
                .chain(step)
                .chain(outer.iter().copied())
                .collect(),
        )
    }
}

static UNATTRIBUTED_INSTANCE_COUNTER: AtomicU32 = AtomicU32::new(0);

impl Raised {
    /// The exception raised at `site`, of type `ty`, as the definition holding it records it.
    pub fn at(site: NodeId, ty: crate::ccl::Type) -> Self {
        Self {
            site,
            instance: ExceptionInstance::default(),
            ty,
        }
    }

    /// This exception as one use of its definition raises it: at the freshened type `ty`, and
    /// a capability of its own.
    ///
    /// The instance is this one copied for the use at `at`: every copy made for one use, its
    /// instantiation's and its specialization's alike, is one exception, and two uses are two.
    /// A copy no use makes is an exception of its own.
    pub fn instantiated(&self, ty: crate::ccl::Type, at: Option<NodeId>) -> Self {
        let step = match at {
            Some(at) => InstanceStep::Use(at),
            None => InstanceStep::Unattributed(
                UNATTRIBUTED_INSTANCE_COUNTER.fetch_add(1, Ordering::Relaxed),
            ),
        };
        Self {
            site: self.site,
            instance: self.instance.then(step),
            ty,
        }
    }

    /// What identifies this exception: where it is raised, and which copy it is.
    pub fn key(&self) -> (NodeId, ExceptionInstance) {
        (self.site, self.instance.clone())
    }

    /// The type this exception is raised at, once emission has resolved it. `None` while it
    /// does not resolve.
    pub fn resolved(&self, vars: &mut dyn Vars) -> Option<crate::ccl::Type> {
        vars.solving(|solver| crate::ccl::infer::solve::resolve_var_type(solver, &self.ty))
            .ok()
            .filter(|ty| !crate::ccl::subst::type_contains_infer(ty))
    }

    /// The type a `try` decides this exception by: its resolved type, and once the exceptions'
    /// types are settled ([`capability_types_settled`]), one still holding a variable too. Such a
    /// variable generalizes into a type parameter, so it is decided as one ([`covers`]).
    /// `None` while the type may still resolve.
    pub(crate) fn decided_type(&self, vars: &mut dyn Vars) -> Option<crate::ccl::Type> {
        if vars
            .run()
            .is_some_and(|solver| solver.capability_run().settled)
        {
            vars.solving(|solver| crate::ccl::infer::solve::resolve_var_type(solver, &self.ty))
                .ok()
        } else {
            self.resolved(vars)
        }
    }
}

/// The part of `ty` the compiler cannot carry as an exception, or `None` where it can: a function
/// that is not a collection (`docs/chl-spec.md`, "Exceptions"). Every type may be raised, and an
/// exception travels to its handler in the outcome of each call and iteration it leaves, which
/// holds data. A collection is data, a type parameter is whatever its instantiation is, and a
/// variable still open is decided where its type is.
pub fn uncompiled_exception_part(ty: &crate::ccl::Type) -> Option<&crate::ccl::Type> {
    use crate::ccl::Type;
    match ty {
        Type::Refinement(base, _) => uncompiled_exception_part(base),
        Type::Tuple(ts) | Type::Nominal(_, ts) => ts.iter().find_map(uncompiled_exception_part),
        Type::Record(fs) => fs.iter().find_map(|(_, t)| uncompiled_exception_part(t)),
        Type::Variant(tags, _) => tags.iter().find_map(|(_, t)| uncompiled_exception_part(t)),
        Type::Fun {
            domain, codomain, ..
        } if ty.is_collection() => {
            uncompiled_exception_part(domain).or_else(|| uncompiled_exception_part(codomain))
        }
        Type::Fun { .. } | Type::History { .. } => Some(ty),
        _ => None,
    }
}

/// Whether every exception of type `raised` is one of type `catches`: `raised <: catches`.
/// A type holding an inference variable stands for a type parameter, which only itself
/// covers; the subtype check would bound the variable instead.
pub(crate) fn covers(
    vars: &mut dyn Vars,
    raised: &crate::ccl::Type,
    catches: &crate::ccl::Type,
) -> bool {
    if crate::ccl::subst::type_contains_infer(raised) {
        return raised == catches;
    }
    vars.solving(|solver| {
        crate::ccl::infer::solver::constrain::constrain_subtype_in(
            solver,
            raised,
            catches,
            &mut crate::ccl::infer::solver::constrain::ConstrainCache::new().without_capabilities(),
            &crate::ccl::infer::solver::smt::NoScope,
        )
    })
    .is_ok()
}

/// Whether no value has both type `a` and type `b`, by the rules of `docs/chl-spec.md`,
/// "Exceptions". Two types they do not tell apart overlap: two records with no field in
/// common, say, since a record with both fields has both types.
pub(crate) fn excludes(vars: &mut dyn Vars, a: &crate::ccl::Type, b: &crate::ccl::Type) -> bool {
    use crate::ccl::{BaseType, Type};
    // An index range is a refined `UInt`, and the empty tuple is the unit.
    let unrefined = |ty: &Type| match ty.lets_distributed().peel_refinements() {
        Type::UIntRange(_) => Type::Base(BaseType::UInt),
        Type::Tuple(ts) if ts.is_empty() => Type::Base(BaseType::Unit),
        other => other.clone(),
    };
    match (unrefined(a), unrefined(b)) {
        (Type::Base(x), Type::Base(y)) if x != y => true,
        (base @ Type::Base(_), Type::Base(_)) => refinements_exclude(vars, &base, a, b),
        (Type::Tuple(xs), Type::Tuple(ys)) => {
            xs.len() != ys.len() || xs.iter().zip(&ys).any(|(x, y)| excludes(vars, x, y))
        }
        (Type::Record(xs), Type::Record(ys)) => xs
            .iter()
            .any(|(name, x)| ys.iter().any(|(n, y)| n == name && excludes(vars, x, y))),
        (Type::Variant(xs, _), Type::Variant(ys, _)) => xs
            .iter()
            .all(|(tag, x)| ys.iter().all(|(t, y)| t != tag || excludes(vars, x, y))),
        (Type::Nominal(x, _), Type::Nominal(y, _)) => x != y,
        // Functions, collections among them, are a kind of their own: two of them overlap.
        (x, y) => {
            let kinded = |ty: &Type| {
                matches!(
                    ty,
                    Type::Base(_)
                        | Type::Tuple(_)
                        | Type::Record(_)
                        | Type::Variant(..)
                        | Type::Nominal(..)
                        | Type::Fun { .. }
                )
            };
            kinded(&x) && kinded(&y) && std::mem::discriminant(&x) != std::mem::discriminant(&y)
        }
    }
}

/// Whether no value of `base` satisfies both `a`'s refinements and `b`'s.
fn refinements_exclude(
    vars: &mut dyn Vars,
    base: &crate::ccl::Type,
    a: &crate::ccl::Type,
    b: &crate::ccl::Type,
) -> bool {
    use crate::ccl::infer::solver::smt::{NoScope, smt_sub};
    use crate::ccl::{BaseType, Expr, Lit, Type, TypedExprNode, ty::Refinement};
    let (a_refinements, b_refinements) = (a.standalone_refinements(), b.standalone_refinements());
    if a_refinements.is_empty() && b_refinements.is_empty() {
        return false;
    }
    let both: Vec<Refinement> = a_refinements.into_iter().chain(b_refinements).collect();
    // Only the query reads the predicate, so it reaches no tree.
    let never = Refinement::born(crate::ccl::ty::HeldTerm::new(
        Expr::throwaway(TypedExprNode::Lit(Lit::Bool(false))).with_ty(Type::Base(BaseType::Bool)),
    ));
    // A predicate the encoder cannot read, or a query the solver leaves undecided, leaves
    // the two overlapping.
    vars.solving(|solver| smt_sub(solver, base, &both, &[never], &NoScope))
        .proven()
}

impl PartialEq for Raised {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}

impl Eq for Raised {}

impl PartialOrd for Raised {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Raised {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key().cmp(&other.key())
    }
}

impl Hash for Raised {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

impl Effect {
    /// Whether this is a contribution to a feed: `Append(𝑓)`, or `AffectWorld`, which a
    /// contribution to a feed a sink binds causes in its place (`docs/chl-spec.md`, "Output
    /// outside the program").
    ///
    /// `AffectWorld` counts because a contribution to a sink's feed is its only producer
    /// (`InferCtx::record_append`). The spec gives the effect other causes, a call of a sink
    /// function and a request sent out, which contribute to no feed. Every pass that reads
    /// `AffectWorld` as a contribution to a feed reads it through this or
    /// [`Self::contributes_to_a_sink`], so a change that adds another producer finds each reader
    /// from here and decides it.
    pub fn contributes_to_a_feed(&self) -> bool {
        matches!(self, Effect::Append(_)) || self.contributes_to_a_sink()
    }

    /// Whether this is a contribution to a feed a sink binds: `AffectWorld`, under the invariant
    /// [`Self::contributes_to_a_feed`] states.
    pub fn contributes_to_a_sink(&self) -> bool {
        matches!(self, Effect::AffectWorld)
    }

    /// The variable this names: `x` in `Write(x)`, `WriteCell(x)` and `Append(x)`.
    pub fn variable(&self) -> Option<&Name> {
        match self {
            Effect::Write(x) | Effect::WriteCell(x) => Some(&x.root),
            Effect::Append(x) => Some(x),
            Effect::RunTransaction | Effect::AffectWorld | Effect::Raise(_) => None,
        }
    }

    pub fn footprint(&self) -> Option<&Footprint> {
        match self {
            Effect::Write(p) | Effect::WriteCell(p) => Some(p),
            _ => None,
        }
    }

    fn map_names(&self, f: &mut dyn FnMut(&Name) -> Name) -> Self {
        match self {
            Effect::Write(p) => Effect::Write(p.map_names(f)),
            Effect::WriteCell(p) => Effect::WriteCell(p.map_names(f)),
            Effect::Append(name) => Effect::Append(f(name)),
            _ => self.clone(),
        }
    }

    /// This naming `to` instead of the variable it names.
    fn naming(&self, to: Name) -> Effect {
        match self {
            Effect::Write(p) => Effect::Write(p.renamed(to)),
            Effect::WriteCell(p) => Effect::WriteCell(p.renamed(to)),
            Effect::Append(_) => Effect::Append(to),
            Effect::RunTransaction | Effect::AffectWorld | Effect::Raise(_) => {
                unreachable!("an effect naming no variable is not renamed")
            }
        }
    }
}

/// Discharge from every node of `expr`, and every function type it carries, each requirement
/// and effect `discharged` holds of: what a pass that compiles a construct away no longer leaves
/// for anything to require or cause (`src/ccl/design/type-inference.md`, "Discharging
/// capabilities").
pub fn discharge(expr: &mut crate::ccl::Expr, discharged: &impl Fn(&Capability) -> bool) {
    fn less(
        capabilities: &Capabilities,
        discharged: &impl Fn(&Capability) -> bool,
    ) -> Capabilities {
        let Some(set) = capabilities.known_set() else {
            return capabilities.clone();
        };
        let mut left = set.clone();
        left.requires
            .retain(|r| !discharged(&Capability::Requires(r.clone())));
        left.causes
            .retain(|e| !discharged(&Capability::Causes(e.clone())));
        left.params
            .retain(|p| !discharged(&Capability::Param(p.clone())));
        left.tops
            .retain(|t| !discharged(&Capability::Every(t.clone())));
        Capabilities::known(left)
    }
    fn in_type(ty: &mut crate::ccl::Type, discharged: &impl Fn(&Capability) -> bool) {
        if let crate::ccl::Type::Fun { capabilities, .. } = ty {
            *capabilities = less(capabilities, discharged);
        }
        ty.walk_children_mut(|child| in_type(child, discharged));
    }
    expr.capabilities = less(&expr.capabilities, discharged);
    expr.own_capabilities = less(&expr.own_capabilities, discharged);
    expr.walk_type_slots_mut(|ty| in_type(ty, discharged));
    expr.walk_children_mut(|child| discharge(child, discharged));
}

/// Panic, naming the pass `after`, unless every node of `expr` requires and causes at least what
/// it does of its own and what each of its children does, evaluating a node evaluating its
/// children, and a write, a feed and a block each state their own effect. A lambda's body is
/// latent in the lambda's type, a `with begin():` block supplies `Transaction` to its body, a
/// `try` discharges what it catches, a node binding a variable ends that variable's history
/// ([`CapabilityVar::in_scope`]), and an exception holds one of a subtype. `sinks` are the feeds
/// a sink binds ([`crate::ccl::lower::sink_feeds`]), a contribution to which may state
/// `AffectWorld` in place of `Append`.
/// A pass that builds a node states its capabilities; this catches one that does not.
#[expect(
    clippy::mutable_key_type,
    reason = "an `Item` reaches a `Type` only through an exception's type or a requirement's \
              trait declaration, and both hash and order by what never changes"
)]
pub fn assert_monotone_in(
    vars: &mut dyn Vars,
    expr: &crate::ccl::Expr,
    sinks: &HashSet<Name>,
    after: &str,
) {
    use crate::ccl::TypedExprNode as N;
    if matches!(expr.node, N::Lambda { .. }) {
        expr.walk_children(|child| assert_monotone_in(vars, child, sinks, after));
        return;
    }
    let total = expr.capabilities.set_in(vars);
    let own = expr.own_capabilities.set_in(vars);
    // A construct with an effect of its own has it.
    let stated = match &expr.node {
        N::MutWrite { place, .. } => own.causes.iter().any(|effect| {
            effect
                .footprint()
                .is_some_and(|access| access.root == place.root)
        }),
        // Inference states a contribution to a feed a sink binds as `AffectWorld`. A pass after it
        // that builds the node (`Expr::feed_at`), or inlines a `def` that fed a borrowed
        // parameter, states `Append` of the sink's feed, which every reader after inference
        // takes alike ([`Effect::contributes_to_a_feed`]).
        N::Feed { name, .. } | N::Define { name, .. } if sinks.contains(name) => {
            own.causes.contains(&Effect::AffectWorld)
                || own.causes.contains(&Effect::Append(name.clone()))
        }
        N::Feed { name, .. } | N::Define { name, .. } => {
            own.causes.contains(&Effect::Append(name.clone()))
        }
        N::Begin { .. } => own.causes.contains(&Effect::RunTransaction),
        _ => true,
    };
    assert!(
        stated,
        "after {after}: `{}` does not state its own effect",
        crate::ccl::symbolic::symbolic(expr)
    );
    // A top of the node's holds what it holds, which a normalized set keeps no copy of, and an
    // exception of the node's holds one of a subtype.
    let raises: BTreeSet<Capability> = total
        .causes
        .iter()
        .filter(|e| matches!(e, Effect::Raise(_)))
        .map(|e| Capability::Causes(e.clone()))
        .collect();
    let held = |vars: &mut dyn Vars, item: Capability| {
        total.states(vars, &item)
            || (matches!(item, Capability::Causes(Effect::Raise(_)))
                && taken_away(vars, &item, &raises))
    };
    let check = |vars: &mut dyn Vars, part: CapabilitySet, of: &dyn Fn() -> String| {
        let missing = CapabilitySet {
            requires: part
                .requires
                .difference(&total.requires)
                .filter(|r| !held(vars, Capability::Requires((*r).clone())))
                .cloned()
                .collect(),
            causes: part
                .causes
                .difference(&total.causes)
                .filter(|e| !held(vars, Capability::Causes((*e).clone())))
                .cloned()
                .collect(),
            ..CapabilitySet::default()
        };
        if !missing.is_empty() {
            panic!(
                "after {after}: `{}` lacks `{missing:?}`, which {} has; it has `{total:?}`",
                crate::ccl::symbolic::symbolic(expr),
                of()
            );
        }
    };
    check(vars, own.clone(), &|| "the node of its own".to_string());
    let mut bound: Vec<&Name> = Vec::new();
    expr.walk_binders(|b| bound.push(&b.name));
    let names_bound = |item: Capability| item.variable().is_some_and(|x| bound.contains(&x));
    expr.walk_children(|child| {
        let mut theirs = child.capabilities.set_in(vars);
        theirs
            .requires
            .retain(|r| !names_bound(Capability::Requires(r.clone())));
        theirs
            .causes
            .retain(|e| !names_bound(Capability::Causes(e.clone())));
        if let N::Begin { domain, .. } = &expr.node {
            theirs
                .requires
                .remove(&Requirement::transaction_of_domain(domain));
        }
        if let N::Try { body, handlers } = &expr.node
            && std::ptr::eq(child, &**body)
        {
            let clauses: Vec<crate::ccl::Type> =
                handlers.iter().map(|h| h.catches.clone()).collect();
            theirs.causes.retain(|e| !caught_by(vars, &clauses, e));
        }
        check(vars, theirs, &|| {
            format!("its child `{}`", crate::ccl::symbolic::symbolic(child))
        });
        assert_monotone_in(vars, child, sinks, after);
    });
}

/// [`assert_monotone_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub fn assert_monotone(expr: &crate::ccl::Expr, sinks: &HashSet<Name>, after: &str) {
    assert_monotone_in(&mut Closed::default(), expr, sinks, after)
}

/// Panic unless `expr` is pure-functional: no node and no function type it carries requires or
/// causes anything but opening a source's input, which the run supplies. The passes that
/// discharge capabilities, `transact_phase`, `mut_elim` and `channelize`, leave a program this holds
/// of, which `lambda_elim` and every pass after it rely on
/// (`src/ccl/design/type-inference.md`, "Discharging capabilities").
pub fn assert_discharged(vars: &mut dyn Vars, expr: &crate::ccl::Expr) {
    fn residue(vars: &mut dyn Vars, capabilities: &Capabilities) -> Option<CapabilitySet> {
        let mut set = capabilities.set_in(vars);
        set.requires.remove(&Requirement::observe_world());
        (!set.is_empty()).then_some(set)
    }
    fn in_type(vars: &mut dyn Vars, ty: &crate::ccl::Type, at: &crate::ccl::Expr) {
        if let crate::ccl::Type::Fun { capabilities, .. } = ty
            && let Some(left) = residue(vars, capabilities)
        {
            panic!(
                "a function type at `{}` states `{left:?}` after the passes that discharge \
                 capabilities",
                crate::ccl::symbolic::symbolic(at)
            );
        }
        ty.walk_children(|child| in_type(vars, child, at));
    }
    if let Some(left) = residue(vars, &expr.capabilities) {
        panic!(
            "`{}` requires or causes `{left:?}` after the passes that discharge capabilities",
            crate::ccl::symbolic::symbolic(expr)
        );
    }
    expr.walk_type_slots(|ty| in_type(vars, ty, expr));
    expr.walk_children(|child| assert_discharged(vars, child));
}

/// Whether `name` is named by the capabilities of a node in `expr` or of a function type it carries:
/// a name a term substitution renames even where no term mentions it, as in a call of a
/// closure that writes it.
pub fn names_in_tree(name: &Name, expr: &crate::ccl::Expr) -> bool {
    fn in_type(name: &Name, ty: &crate::ccl::Type) -> bool {
        let here =
            matches!(ty, crate::ccl::Type::Fun { capabilities, .. } if capabilities.names(name));
        let mut below = false;
        ty.walk_children(|child| below |= in_type(name, child));
        here || below
    }
    if expr.capabilities.names(name) || expr.own_capabilities.names(name) {
        return true;
    }
    let mut found = false;
    expr.walk_type_slots(|ty| found |= in_type(name, ty));
    found || expr.any_child(|child| names_in_tree(name, child))
}

impl Capabilities {
    /// Whether a written or known capability names `name`, including exclusions from tops.
    pub fn names(&self, name: &Name) -> bool {
        let set = match self.repr() {
            Repr::Children(children) => {
                return children.parts.iter().any(|(part, _)| part.names(name));
            }
            Repr::Clause(clause) if clause.is_materialized() => &clause.set,
            _ => return false,
        };
        set.names_place(name) || set.any_key(|key| key == name)
    }

    /// This with the induction-family capabilities on each variable in `cells` restated in the
    /// family of a root cell: `Write(x)` as `WriteCell(x)` and a read of `x` as a read of its
    /// history.
    pub fn in_cell_family(&self, cells: &dyn Fn(&Name) -> bool) -> Capabilities {
        let set = match self.repr() {
            Repr::Children(children) => {
                return Capabilities(Rc::new(Repr::Children(
                    children.map_parts(&mut |part| part.in_cell_family(cells)),
                )));
            }
            Repr::Clause(clause) if clause.is_materialized() => &clause.set,
            _ => return self.clone(),
        };
        Capabilities::known(CapabilitySet {
            requires: set
                .requires
                .iter()
                .map(|r| match r.footprint() {
                    Some(region) if r.0.trait_ == Trait::read() && cells(&region.root) => {
                        Requirement::read_cell_region(region.clone())
                    }
                    _ => r.clone(),
                })
                .collect(),
            causes: set
                .causes
                .iter()
                .map(|e| match e {
                    Effect::Write(region) if cells(&region.root) => {
                        Effect::WriteCell(region.clone())
                    }
                    e => e.clone(),
                })
                .collect(),
            ..set.clone()
        })
    }

    /// Restate a capability at the place substituted for its root. A plain name
    /// is a whole-place prefix. An erased root drops what names it.
    pub fn mapped(
        &self,
        map: &impl Fn(&Name) -> Option<Footprint>,
        map_key: &impl Fn(&Name) -> Option<EvaluatedKey>,
    ) -> Capabilities {
        self.mapped_key_terms(map, &|key| key.mapped_names(map_key))
    }

    fn mapped_key_terms(
        &self,
        map: &impl Fn(&Name) -> Option<Footprint>,
        map_key: &dyn Fn(&EvaluatedKey) -> Option<EvaluatedKey>,
    ) -> Capabilities {
        let set = match self.repr() {
            Repr::Children(children) => {
                return Capabilities(Rc::new(Repr::Children(
                    children.map_parts(&mut |part| part.mapped_key_terms(map, map_key)),
                )));
            }
            Repr::Clause(clause) => &clause.set,
            Repr::Var(_) | Repr::Split { .. } => return self.clone(),
        };
        let mut mapped = CapabilitySet {
            requires: BTreeSet::new(),
            causes: BTreeSet::new(),
            params: BTreeSet::new(),
            tops: BTreeSet::new(),
            ..set.clone()
        };
        for item in set
            .items()
            .filter_map(|item| item.mapped_place(map, map_key, true))
        {
            match item {
                Capability::Requires(r) => {
                    mapped.requires.insert(r);
                }
                Capability::Causes(e) => {
                    mapped.causes.insert(e);
                }
                Capability::Param(p) => {
                    mapped.params.insert(p);
                }
                Capability::Every(t) => {
                    mapped.tops.insert(t);
                }
            }
        }
        match self.repr() {
            Repr::Clause(written) => Capabilities::from_clause(CapabilityClause {
                set: mapped,
                ..(**written).clone()
            }),
            _ => unreachable!("only a clause is mapped directly"),
        }
    }

    pub(crate) fn restate_keys(&self, map: &impl Fn(&Name) -> Option<EvaluatedKey>) -> Self {
        if !self.stated_set().is_some_and(|set| set.any_key(|_| true)) {
            return self.clone();
        }
        self.mapped(&|name| Some(name.clone().into()), map)
    }

    fn restate_key_terms(&self, map: &impl Fn(&EvaluatedKey) -> Option<EvaluatedKey>) -> Self {
        self.mapped_key_terms(&|name| Some(name.clone().into()), map)
    }

    /// Close a written key that names one of the signature's parameters. `binder` names the
    /// parameters as the clauses spell them, so a key closes only to the parameter it names.
    pub(crate) fn close_written_keys(&self, binder: &crate::ccl::FunBinder) -> Self {
        self.restate_keys(&|name| {
            Some(EvaluatedKey::Value(
                binder.reference(name, 0).unwrap_or_else(|| name.clone()),
            ))
        })
    }

    /// A key in this clause names an argument of the immediately enclosing function.
    pub(crate) fn has_argument_key(&self) -> bool {
        self.stated_set()
            .is_some_and(|set| set.any_key(|name| name.pi_bound_index() == Some(0)))
    }

    /// Restate the function's parameter-relative keys at its actual arguments.
    pub(crate) fn at_argument(&self, argument: &crate::ccl::Expr) -> Self {
        if !self
            .known_set()
            .is_some_and(|set| set.any_key(|n| n.pi_bound_index() == Some(0)))
        {
            return self.clone();
        }
        self.restate_keys(&|name| {
            if name.pi_bound_index() == Some(0) {
                // The slot distinguishes a tuple passed whole from an
                // argument list, including after arity checking.
                let value = match name.pi_bound_component() {
                    Some(i) => argument.argument_parts()?.get(i as usize)?,
                    None => argument,
                };
                EvaluatedKey::of(value)
            } else {
                Some(EvaluatedKey::Value(name.clone()))
            }
        })
    }

    /// Whether a concrete read/write capability may reach the region of a root cell (`cell`) or
    /// of an induction variable. Tops and clause parameters are handled conservatively at the
    /// root.
    pub(crate) fn accesses(
        &self,
        region: &Footprint,
        cell: bool,
        scope: &crate::ccl::infer::solver::smt::BinderScope,
    ) -> bool {
        self.set()
            .items()
            .any(|item| item.accesses(region, cell, scope))
    }
}

/// Whether a `try` with `handlers` catches `effect`: an exception whose type, resolved, a clause
/// takes, whole or, in error, in part ([`sent`]).
fn caught_by(vars: &mut dyn Vars, clauses: &[crate::ccl::Type], effect: &Effect) -> bool {
    let Effect::Raise(raised) = effect else {
        return false;
    };
    raised
        .resolved(vars)
        .is_some_and(|ty| sent(vars, clauses, &ty) != Sent::On)
}

/// What `expr` requires and causes for what its children do: all of it, but nothing for a
/// lambda, whose body is latent in its type, and no `Transaction` for a `with begin():`
/// block, which supplies it. A node with capabilities of its own, a read, a call, a write, a
/// feed or a block's transaction, adds them to this.
///
/// A child whose capabilities are still a variable leaves the result a [`Repr::Children`], read
/// as the variable is, so building a node reads no variable.
pub fn of_children(vars: &mut dyn Vars, expr: &crate::ccl::Expr) -> Capabilities {
    use crate::ccl::TypedExprNode as N;
    if matches!(expr.node, N::Lambda { .. }) {
        return Capabilities::none();
    }
    // A `try` lets out of its body what its clauses do not catch.
    let clauses: Option<Rc<[crate::ccl::Type]>> = match &expr.node {
        N::Try { handlers, .. } => Some(handlers.iter().map(|h| h.catches.clone()).collect()),
        _ => None,
    };
    let mut parts = Vec::new();
    expr.walk_children(|child| {
        let catches = match &expr.node {
            N::Try { body, .. } if std::ptr::eq(child, &**body) => clauses.clone(),
            _ => None,
        };
        parts.push((child.capabilities.clone(), catches));
    });
    let transaction = match &expr.node {
        N::Begin { domain, .. } => Some(Rc::new(Requirement::transaction_of_domain(domain))),
        _ => None,
    };
    Capabilities::of(
        vars,
        Children::new(parts.into_iter().collect(), transaction),
    )
}

/// What a node whose children's capabilities are `parts` requires and causes, when the node itself
/// neither adds nor discharges anything: a statement sequence, say.
pub fn of_parts_in(vars: &mut dyn Vars, parts: &[&Capabilities]) -> Capabilities {
    let children = Children::new(
        parts.iter().map(|part| ((*part).clone(), None)).collect(),
        None,
    );
    if children.is_pending() {
        Capabilities(Rc::new(Repr::Children(children)))
    } else {
        Capabilities::known(children.union(vars, &mut |vars, part| part.set_in(vars)))
    }
}

/// [`of_parts_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub fn of_parts(parts: &[&Capabilities]) -> Capabilities {
    of_parts_in(&mut Closed::default(), parts)
}

/// What a feed into `target` of a value whose capabilities are `value` requires and causes: an
/// append to `target`, and what computing the value does.
pub fn of_feed_in(vars: &mut dyn Vars, target: &Name, value: &Capabilities) -> Capabilities {
    let mut set = value.set_in(vars);
    set.causes.insert(Effect::Append(target.clone()));
    Capabilities::known(set)
}

/// [`of_feed_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub fn of_feed(target: &Name, value: &Capabilities) -> Capabilities {
    of_feed_in(&mut Closed::default(), target, value)
}

/// A declared type parameter standing for a clause (`docs/chl-spec.md`, "Kinds and bounds"):
/// `E <: Effect` in a `causes` clause, `R <: Context` in a `requires` clause.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClauseParam {
    pub(crate) catches: Option<Rc<CatchFlow>>,
    pub param: Rc<crate::ccl::ty::TypeParam>,
    pub(crate) arguments: Vec<Option<EvaluatedKey>>,
    /// Whether it is bounded by `Effect` and stands in a `causes` clause.
    pub of_causes: bool,
    /// What `except` takes out of it here, `E except Raise(Int)`: its clause's `except`, or its
    /// own in parentheses, or what an edge it crossed takes away (`Filter::pass`).
    pub except: BTreeSet<Capability>,
}

impl ClauseParam {
    pub(crate) fn family(
        spelling: impl Into<SmolStr>,
        of_causes: bool,
        domains: Vec<crate::ccl::Type>,
    ) -> crate::ccl::ty::PolyParam {
        use crate::ccl::{
            Type,
            ty::{PolyParam, TypeKind, TypeParam},
        };
        let names = domains.iter().map(|_| Name::clause_index());
        let param = TypeParam::declared_family(spelling, domains.len())
            .with_index_names(names)
            .with_index_domains(domains.clone());
        let lattice = if of_causes {
            crate::ccl::nominal::effect()
        } else {
            crate::ccl::nominal::context()
        };
        let bound = Type::Family {
            binders: domains
                .iter()
                .cloned()
                .map(|domain| (None, domain))
                .collect(),
            body: Box::new(Type::Nominal(lattice, Vec::new())),
        };
        PolyParam {
            param,
            kind: TypeKind::family(domains, Some(bound)),
            bound_at: None,
            lower: Vec::new(),
            upper: Vec::new(),
        }
    }

    pub(crate) fn name_with_arguments(&self) -> String {
        self.applied_name(&self.param.spelling)
    }

    pub(crate) fn applied_name(&self, name: &str) -> String {
        if self.arguments.is_empty() {
            return name.to_owned();
        }
        let arguments = self
            .arguments
            .iter()
            .map(|key| {
                key.as_ref()
                    .map_or_else(|| "_".to_owned(), ToString::to_string)
            })
            .collect::<Vec<_>>();
        format!("{name}({})", arguments.join(", "))
    }

    /// `param`, standing in the clause `of_causes` gives, whole.
    pub fn whole(param: Rc<crate::ccl::ty::TypeParam>, of_causes: bool) -> ClauseParam {
        ClauseParam {
            catches: None,
            arguments: param
                .index_names()
                .iter()
                .cloned()
                .map(EvaluatedKey::Value)
                .map(Some)
                .collect(),
            param,
            of_causes,
            except: BTreeSet::new(),
        }
    }

    pub(crate) fn crossing_catches(
        mut self,
        solver: &mut Solver,
        sources: &HashSet<CapabilityVarId>,
        targets: &[Rc<CapabilityVar>],
    ) -> Option<Self> {
        self.catches = CatchFlow::between(solver, sources, targets).ok()?;
        Some(self)
    }

    pub(crate) fn map_catch_types(
        &mut self,
        mut f: impl FnMut(&crate::ccl::Type) -> crate::ccl::Type,
    ) {
        if let Some(flow) = &mut self.catches {
            for ty in Rc::make_mut(flow).types_mut() {
                *ty = f(ty);
            }
        }
    }

    fn rendered_exclusions(&self, vars: &mut dyn Vars) -> String {
        let Some(flow) = &self.catches else {
            return except_text(vars, &self.except);
        };
        let mut exclusions: Vec<_> = self.except.iter().map(|item| item.rendered(vars)).collect();
        for ty in flow.excluded_types(vars) {
            let item = render_raise(vars, ty);
            if !exclusions.contains(&item) {
                exclusions.push(item);
            }
        }
        format_exclusions(&exclusions)
    }

    pub(crate) fn includes(&self, vars: &mut dyn Vars, other: &Self) -> bool {
        if self.of_causes != other.of_causes
            || self.catches != other.catches
            || !Self::covers_arguments(&self.arguments, &other.arguments)
        {
            return false;
        }
        let upper = &self.param;
        let lower = &other.param;
        let stated = || {
            vars.run()
                .is_some_and(|solver| solver.stated_param_supertypes(lower).contains(&upper.id))
        };
        let below = upper.id == lower.id
            || (upper.opened_at.is_some()
                && lower.opened_at.is_some()
                && (stated()
                    || ((!lower.upper.is_empty() || !upper.lower.is_empty())
                        && covers(
                            vars,
                            &crate::ccl::Type::Param(Rc::clone(lower)),
                            &crate::ccl::Type::Param(Rc::clone(upper)),
                        ))));
        below
            && self.except.iter().all(|e| {
                taken_away(vars, e, &other.except)
                    || taken_away(vars, e, &lower.clause_except)
                    || taken_away(vars, e, &upper.clause_except)
            })
    }

    pub(super) fn covers_arguments(
        outer: &[Option<EvaluatedKey>],
        inner: &[Option<EvaluatedKey>],
    ) -> bool {
        outer.len() == inner.len()
            && outer
                .iter()
                .zip(inner)
                .all(|(outer, inner)| outer.is_none() || outer == inner)
    }

    /// Deliver the part of a parameter this occurrence reads.
    pub(crate) fn link_to(
        &self,
        solver: &mut Solver,
        source: &Rc<CapabilityVar>,
        target: &Rc<CapabilityVar>,
    ) {
        self.read_flows(solver, source, target, |solver, flow| {
            flow.target.flows_from(solver, &flow.source, flow.filter);
        });
    }

    pub(crate) fn read_flows(
        &self,
        solver: &mut Solver,
        source: &Rc<CapabilityVar>,
        target: &Rc<CapabilityVar>,
        mut emit: impl FnMut(&mut Solver, CapabilityFlow),
    ) {
        let mut keys = self.argument_transport(false);
        // The occurrence's exclusions and catches read the substituted clause.
        let applied;
        let source = if (self.catches.is_some() || !self.except.is_empty())
            && let Some(keys) = keys.take()
        {
            applied = CapabilityVar::fresh(solver, target.level(solver), target.telescope());
            emit(
                solver,
                CapabilityFlow {
                    source: Rc::clone(source),
                    target: Rc::clone(&applied),
                    filter: Filter {
                        keys: Some(keys),
                        of_causes: Some(self.of_causes),
                        ..Default::default()
                    },
                },
            );
            &applied
        } else {
            source
        };
        if let Some(flow) = &self.catches {
            for flow in flow.relations(solver, source, target, self) {
                emit(solver, flow);
            }
        } else {
            emit(
                solver,
                CapabilityFlow {
                    source: Rc::clone(source),
                    target: Rc::clone(target),
                    filter: Filter {
                        keys,
                        of_causes: Some(self.of_causes),
                        except: self.except.clone(),
                        ..Default::default()
                    },
                },
            );
        }
    }

    pub(crate) fn argument_transport(&self, inverse: bool) -> Option<Rc<KeyTransport>> {
        let mut keys = BTreeMap::new();
        for (formal, argument) in self.param.index_names().iter().zip(&self.arguments) {
            let formal = EvaluatedKey::Value(formal.clone());
            if inverse {
                let Some(EvaluatedKey::Value(name)) = argument else {
                    return None;
                };
                if name.pi_bound_index() != Some(0)
                    || keys
                        .insert(EvaluatedKey::Value(name.clone()), Some(formal))
                        .is_some()
                {
                    return None;
                }
            } else if argument.as_ref() != Some(&formal) {
                keys.insert(formal, argument.clone());
            }
        }
        KeyTransport::from_keys(keys)
    }

    /// Record the declaration's bound on a variable standing for this parameter. Exclusions
    /// on an occurrence of the parameter instead act on the edge reading that occurrence.
    pub(crate) fn bound_variable(&self, solver: &mut Solver, variable: &Rc<CapabilityVar>) {
        if self.param.clause_except.is_empty() {
            return;
        }
        let mut set = CapabilitySet::default();
        let every =
            Every::of_direction(self.of_causes).less(solver, self.param.clause_except.clone());
        set.add_every_in(solver, every);
        variable.bound_above(
            solver,
            Upper {
                allowed: Capabilities::known(set),
                of_requires: !self.of_causes,
                of_causes: self.of_causes,
                forbidden: Default::default(),
                blame: Blame::Bound(
                    self.param
                        .bound_at
                        .expect("a bound taking except is written"),
                ),
            },
        );
    }

    pub(crate) fn raises_anything(&self, solver: &mut Solver) -> bool {
        self.of_causes
            && Every::of_direction(true)
                .less(
                    solver,
                    self.except.iter().chain(&self.param.clause_except).cloned(),
                )
                .raises_anything(solver)
    }
}

/// A variable of a compact function position. A variable flowing into the position
/// contributes effects; only the position's own variable supplies its written limits.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CapabilitySource {
    pub var: Rc<CapabilityVar>,
    pub at_position: bool,
}

impl CapabilitySource {
    pub(crate) fn insert(
        sources: &mut BTreeMap<CapabilityVarId, Self>,
        var: &Rc<CapabilityVar>,
        at_position: bool,
    ) {
        sources
            .entry(var.uid)
            .and_modify(|source| source.at_position |= at_position)
            .or_insert_with(|| Self {
                var: Rc::clone(var),
                at_position,
            });
    }
}

/// The requirements and effects a function type states.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct CapabilitySet {
    pub requires: BTreeSet<Requirement>,
    pub causes: BTreeSet<Effect>,
    /// The declared parameters the clauses name, `E` in `causes E`.
    pub params: BTreeSet<ClauseParam>,
    /// Capability variables collected during generalization: at an input, the
    /// position's own variable; at an output, every variable flowing into it.
    pub vars: BTreeMap<CapabilityVarId, CapabilitySource>,
    /// The tops the clauses hold, `Effect`, `Context` and a family's such as `Write(*)`, each
    /// less what `except` takes from it (`docs/chl-spec.md`, "Writing requirements and
    /// effects"). [`CapabilitySet::normalized`] keeps none another holds.
    pub tops: BTreeSet<Every>,
}

impl CapabilitySet {
    /// Whether a requirement or effect applies to this place.
    pub(crate) fn names_place(&self, name: &Name) -> bool {
        self.requires
            .iter()
            .any(|r| r.requirement().terms.contains(name))
            || self.causes.iter().any(|e| e.variable() == Some(name))
    }

    /// The clauses in storage order, without copying their operands or exclusions.
    pub(crate) fn item_refs(&self) -> impl Iterator<Item = CapabilityRef<'_>> {
        self.requires
            .iter()
            .map(CapabilityRef::Requires)
            .chain(self.causes.iter().map(CapabilityRef::Causes))
            .chain(self.params.iter().map(CapabilityRef::Param))
            .chain(self.tops.iter().map(CapabilityRef::Every))
    }

    /// Each requirement, effect, clause parameter and top.
    pub fn items(&self) -> impl Iterator<Item = Capability> + '_ {
        self.item_refs().map(CapabilityRef::owned)
    }

    /// Replace the stored items without simplifying the set. Names and variable positions are
    /// separate from the items and stay as they are.
    pub(crate) fn map_items(&self, mut f: impl FnMut(CapabilityRef<'_>) -> Capability) -> Self {
        let mut out = Self {
            vars: self.vars.clone(),
            ..Self::default()
        };
        for item in self.item_refs() {
            match f(item) {
                Capability::Requires(r) => {
                    out.requires.insert(r);
                }
                Capability::Causes(e) => {
                    out.causes.insert(e);
                }
                Capability::Param(p) => {
                    out.params.insert(p);
                }
                Capability::Every(top) => {
                    out.tops.insert(top);
                }
            }
        }
        out
    }

    /// The tops of one direction: the `causes` clause's (`of_causes`) or the `requires`
    /// clause's.
    pub fn tops_of(&self, of_causes: bool) -> impl Iterator<Item = &Every> + '_ {
        self.tops.iter().filter(move |t| t.of_causes == of_causes)
    }

    /// Whether this set lists `item`, or holds it through one of its tops.
    pub fn states(&self, vars: &mut dyn Vars, item: &Capability) -> bool {
        let listed = match item {
            Capability::Requires(r) => {
                self.requires.contains(r) || self.requires.iter().any(|s| r.implied_by(vars, s))
            }
            Capability::Causes(e) => {
                self.causes.contains(e)
                    || self
                        .causes
                        .iter()
                        .any(|stated| Capability::Causes(stated.clone()).covers_access(item))
            }

            Capability::Param(q) => self.params.iter().any(|p| p.includes(vars, q)),
            Capability::Every(_) => false,
        };
        listed || self.tops.iter().any(|top| top.holds(vars, item))
    }

    /// Whether any item in this set may overlap `item`, including tops and clause parameters.
    pub fn may_include(&self, item: &Capability) -> bool {
        self.items()
            .any(|stated| stated.may_include(&mut Closed::default(), item))
    }

    /// Whether this causes nothing: it lists no effect, and holds no top or clause variable of
    /// the `causes` clause, which stand for effects as a listed one does.
    pub fn causes_nothing(&self) -> bool {
        self.causes.is_empty()
            && self.tops_of(true).next().is_none()
            && !self.params.iter().any(|p| p.of_causes)
    }

    /// Whether this may raise: it lists a `Raise`, holds a top meeting `Raise(*)`, or holds a
    /// clause variable of the `causes` clause whose bound does not take `Raise(*)` away.
    pub fn may_raise(&self, vars: &mut dyn Vars) -> bool {
        let raise = Capability::Every(Family::Raise.top());
        self.causes.iter().any(|e| matches!(e, Effect::Raise(_)))
            || self.tops.iter().any(|top| top.overlaps_in(vars, &raise))
            || self.params.iter().any(|p| {
                p.of_causes
                    && !taken_away(vars, &raise, &p.param.clause_except)
                    && !taken_away(vars, &raise, &p.except)
            })
    }

    /// This set with its typed requirements and exceptions at the types their bounds resolve to.
    pub fn with_types_resolved(mut self, solver: &mut Solver) -> CapabilitySet {
        self.requires = std::mem::take(&mut self.requires)
            .into_iter()
            .map(|r| r.resolved_types(solver))
            .collect();
        self.causes = std::mem::take(&mut self.causes)
            .into_iter()
            .map(|e| match e {
                Effect::Raise(raised) => {
                    let ty = crate::ccl::infer::solve::resolve_var_type(solver, &raised.ty)
                        .unwrap_or_else(|_| raised.ty.clone());
                    Effect::Raise(Raised { ty, ..raised })
                }
                e => e,
            })
            .collect();
        self
    }

    /// This set as a clause writes it: a capability it lists is not taken away from a top
    /// holding its family, which then holds it, so the list leaves it out; and no top holds
    /// another, or takes away what it does not hold.
    #[expect(
        clippy::mutable_key_type,
        reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
                  and a trait hashes and orders by its module path and name"
    )]
    pub fn normalized(mut self, vars: &mut dyn Vars) -> CapabilitySet {
        // Normalization can also be applied to an abstract clause. Its
        // conditional proofs are not unchecked live proofs: retain them for
        // the use at which their operands and effects are instantiated.
        self.requires.retain(|r| {
            if let Some(order) = r.ordering().filter(|order| order.quantified) {
                !order.capabilities.cannot_order_statically()
            } else {
                !r.is_satisfied(vars)
            }
        });
        let listed: Vec<Capability> = self
            .items()
            .filter(|i| !matches!(i, Capability::Every(_)))
            .collect();
        // What a top takes away and the set holds otherwise, it holds: a listed capability, one
        // another top holds, and of a family it takes away, what another top holds of it. Each
        // step drops an entry, or replaces a family's top with capabilities of the family, which
        // no later step replaces, so this ends.
        let mut tops: Vec<Every> = std::mem::take(&mut self.tops).into_iter().collect();
        'filled: loop {
            for (i, a) in tops.iter().enumerate() {
                let others: Vec<&Every> = tops
                    .iter()
                    .enumerate()
                    .filter(|&(j, _)| j != i)
                    .map(|(_, b)| b)
                    .collect();
                let mut except = BTreeSet::new();
                let mut filled = false;
                for e in &a.except {
                    if listed.iter().any(|item| item.holds(vars, e))
                        || others.iter().any(|b| b.holds(vars, e))
                    {
                        filled = true;
                        continue;
                    }
                    if let Capability::Every(family) = e
                        && let Some(b) = others.iter().find(|b| b.overlaps_in(vars, e))
                    {
                        except.extend(b.except.iter().filter(|x| family.holds(vars, x)).cloned());
                        filled = true;
                        continue;
                    }
                    except.insert(e.clone());
                }
                if filled {
                    tops[i] = a.with_except(vars, except);
                    continue 'filled;
                }
            }
            break;
        }
        for top in tops {
            self.add_every_in(vars, top);
        }
        let tops = self.tops.clone();
        let mut held = |item: Capability| tops.iter().any(|top| top.holds(vars, &item));
        self.requires
            .retain(|r| !held(Capability::Requires(r.clone())));
        self.causes.retain(|e| !held(Capability::Causes(e.clone())));
        // A top can cover every escaping effect while a catch still needs its input checked.
        self.params
            .retain(|p| p.catches.is_some() || !held(Capability::Param(p.clone())));
        // A listed capability another listed one holds, a `Raise` of a subtype, is left out.
        let kept = pruned(
            vars,
            self.requires.iter().cloned().map(Capability::Requires),
        );
        self.requires
            .retain(|r| kept.contains(&Capability::Requires(r.clone())));
        let kept = pruned(vars, self.causes.iter().cloned().map(Capability::Causes));
        self.causes
            .retain(|e| kept.contains(&Capability::Causes(e.clone())));
        let kept = pruned(vars, self.params.iter().cloned().map(Capability::Param));
        self.params
            .retain(|p| kept.contains(&Capability::Param(p.clone())));
        self
    }

    /// Hold `every`, beside the tops this holds already: a top of its family and direction
    /// joins it, and a top one of them holds is dropped.
    pub fn add_every_in(&mut self, vars: &mut dyn Vars, every: Every) {
        let mut every = every;
        let same: Vec<Every> = self
            .tops
            .iter()
            .filter(|t| {
                t.of_causes == every.of_causes && t.family == every.family && t.owner == every.owner
            })
            .cloned()
            .collect();
        for t in same {
            self.tops.remove(&t);
            every = every.join(vars, &t);
        }
        if self
            .tops
            .iter()
            .any(|t| t.holds(vars, &Capability::Every(every.clone())))
        {
            return;
        }
        self.tops
            .retain(|t| !every.holds(vars, &Capability::Every(t.clone())));
        self.tops.insert(every);
    }

    /// [`Self::add_every_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn add_every(&mut self, every: Every) {
        self.add_every_in(&mut Closed::default(), every)
    }

    pub fn is_empty(&self) -> bool {
        self.requires.is_empty()
            && self.causes.is_empty()
            && self.params.is_empty()
            && self.vars.is_empty()
            && self.tops.is_empty()
    }

    pub(crate) fn combined_sources(
        &self,
        other: &Self,
    ) -> BTreeMap<CapabilityVarId, CapabilitySource> {
        let mut sources = self.vars.clone();
        for source in other.vars.values() {
            CapabilitySource::insert(&mut sources, &source.var, source.at_position);
        }
        sources
    }

    pub fn union(&self, vars: &mut dyn Vars, other: &CapabilitySet) -> CapabilitySet {
        let mut out = CapabilitySet {
            requires: self.requires.union(&other.requires).cloned().collect(),
            causes: self.causes.union(&other.causes).cloned().collect(),
            params: self.params.union(&other.params).cloned().collect(),
            vars: self.combined_sources(other),
            tops: self.tops.clone(),
        };
        for top in &other.tops {
            out.add_every_in(vars, top.clone());
        }
        out
    }

    /// This set less each requirement and effect `other` states, and each top and clause
    /// variable it lists.
    pub fn without(&self, vars: &mut dyn Vars, other: &CapabilitySet) -> CapabilitySet {
        let mut out = self.clone();
        out.requires
            .retain(|r| !other.states(vars, &Capability::Requires(r.clone())));
        out.causes
            .retain(|e| !other.states(vars, &Capability::Causes(e.clone())));
        out.params.retain(|p| !other.params.contains(p));
        out.tops.retain(|top| !other.tops.contains(top));
        out
    }

    /// What both sets hold: the items both list, each item one lists that a top of the other
    /// holds, and where two tops meet, what both hold.
    pub fn intersection(&self, solver: &mut Solver, other: &CapabilitySet) -> CapabilitySet {
        let mut both = |a: &CapabilitySet, b: &CapabilitySet, item: &Capability| {
            a.states(solver, item) && b.states(solver, item)
        };
        let mut out = CapabilitySet {
            requires: self
                .requires
                .union(&other.requires)
                .filter(|r| both(self, other, &Capability::Requires((*r).clone())))
                .cloned()
                .collect(),
            causes: self
                .causes
                .union(&other.causes)
                .filter(|e| both(self, other, &Capability::Causes((*e).clone())))
                .cloned()
                .collect(),
            params: self
                .params
                .union(&other.params)
                .filter(|p| both(self, other, &Capability::Param((*p).clone())))
                .cloned()
                .collect(),
            vars: self
                .vars
                .iter()
                .filter(|(k, _)| other.vars.contains_key(k))
                .map(|(k, v)| (*k, v.clone()))
                .collect(),
            tops: BTreeSet::new(),
        };
        // Two overlapping access regions need not contain one another:
        // e.g. m[*].a and m[1] meet at m[1].a.
        for a in self.requires.iter().cloned().map(Capability::Requires) {
            for b in other.requires.iter().cloned().map(Capability::Requires) {
                if let Some(Capability::Requires(r)) = a.intersect_access(&b) {
                    out.requires.insert(r);
                }
            }
        }
        for a in self.causes.iter().cloned().map(Capability::Causes) {
            for b in other.causes.iter().cloned().map(Capability::Causes) {
                if let Some(Capability::Causes(e)) = a.intersect_access(&b) {
                    out.causes.insert(e);
                }
            }
        }
        for a in &self.tops {
            for b in &other.tops {
                if let Some(meet) = a.meet(solver, b) {
                    out.add_every_in(solver, meet);
                }
            }
        }
        out
    }
}

/// A family of capabilities its top, `Write(*)` for writes, holds every one of
/// (`docs/chl-spec.md`, "Writing requirements and effects").
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Family {
    /// `Read(x)` for every induction variable `x`.
    Read,
    /// `Write(x)` for every induction variable `x`.
    Write,
    /// `ReadCell(x)` for every root cell `x`.
    ReadCell,
    /// `WriteCell(x)` for every root cell `x`.
    WriteCell,
    /// `Append(f)` for every feed `f`.
    Append,
    /// `Raise(T)` for every type `T`.
    Raise,
    /// `Transaction(R)` for every realm `R`.
    Transaction,
}

impl Family {
    /// Whether this family's capabilities are effects rather than requirements.
    pub fn of_causes(self) -> bool {
        !matches!(self, Family::Read | Family::ReadCell | Family::Transaction)
    }

    /// This family's top, `Write(*)`.
    pub fn top(self) -> Every {
        Every {
            of_causes: self.of_causes(),
            family: Some(self),
            owner: None,
            except: BTreeSet::new(),
        }
    }

    /// This family's top over the state of one run, `WriteCell(inv::*)`.
    pub fn owned_top(self, owner: Owner) -> Every {
        debug_assert!(
            matches!(self, Family::ReadCell | Family::WriteCell),
            "only a transactional family's top is a run's"
        );
        Every {
            owner: Some(owner),
            ..self.top()
        }
    }

    /// Whether `item`, a requirement or an effect, is of this family.
    fn has(self, item: &Capability) -> bool {
        match (self, item) {
            (Family::Read, Capability::Requires(r)) => *r.trait_() == Trait::read(),
            (Family::ReadCell, Capability::Requires(r)) => *r.trait_() == Trait::read_cell(),
            (Family::Transaction, Capability::Requires(r)) => r.transaction_realm().is_some(),
            (Family::Write, Capability::Causes(Effect::Write(_)))
            | (Family::WriteCell, Capability::Causes(Effect::WriteCell(_)))
            | (Family::Append, Capability::Causes(Effect::Append(_)))
            | (Family::Raise, Capability::Causes(Effect::Raise(_))) => true,
            _ => false,
        }
    }
}

impl Family {
    /// The name its capabilities are written with, `Write` in `Write(x)`.
    fn name(self) -> &'static str {
        match self {
            Family::Read => "Read",
            Family::Write => "Write",
            Family::ReadCell => "ReadCell",
            Family::WriteCell => "WriteCell",
            Family::Append => "Append",
            Family::Raise => "Raise",
            Family::Transaction => "Transaction",
        }
    }
}

impl fmt::Display for Family {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}(*)", self.name())
    }
}

/// The run whose transactional state a top of `ReadCell` or `WriteCell` holds, `inv` in
/// `WriteCell(inv::*)`: every root cell of the run and of the runs it declares
/// (`docs/chl-spec.md`, "Writing requirements and effects").
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Owner {
    /// A run, by its home. A shared import holds no root cell.
    Home(Home),
    /// The run a qualifier of the module being lowered reaches, a run it declares or a
    /// Module-typed parameter, until creating a run of the module puts that run's home in its
    /// place. Where the module is checked on its own a parameter's stays, and holds only
    /// itself.
    Qualifier(SmolStr),
    /// `Module::*`: the module a Module type describes, until a parameter of that type puts
    /// itself in its place.
    Module,
}

impl Owner {
    /// Whether this holds every variable `other` does.
    fn contains(&self, other: &Owner) -> bool {
        match (self, other) {
            (Owner::Home(Home::Run(outer)), Owner::Home(Home::Run(inner))) => {
                inner.is_within(outer)
            }
            (a, b) => a == b,
        }
    }

    /// Whether `x`, a root cell, is this run's or one it declares.
    fn holds_variable(&self, x: &Name) -> bool {
        match (self, x.home()) {
            (Owner::Home(Home::Run(outer)), Some(Home::Run(inner))) => inner.is_within(outer),
            _ => false,
        }
    }
}

impl fmt::Display for Owner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Owner::Home(home) => home.fmt(f),
            Owner::Qualifier(q) => f.write_str(q),
            Owner::Module => f.write_str("Module"),
        }
    }
}

/// A top written in a clause: `Effect` or `Context`, every capability of one direction, or a
/// family's, `Write(*)`, every write; less what `except` takes away (`docs/chl-spec.md`,
/// "Writing requirements and effects").
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Every {
    /// Of effects rather than requirements.
    pub of_causes: bool,
    /// The family it holds, or `None` for every capability of its direction.
    pub family: Option<Family>,
    /// The run whose variables it holds, `inv` in `WriteCell(inv::*)`, or `None` for every
    /// variable's.
    pub owner: Option<Owner>,
    /// What it holds less: each a capability of its own, or a top of a family within it.
    pub except: BTreeSet<Capability>,
}

impl Every {
    /// `Effect` (`of_causes`) or `Context`, taking nothing away.
    pub fn of_direction(of_causes: bool) -> Every {
        Every {
            of_causes,
            family: None,
            owner: None,
            except: BTreeSet::new(),
        }
    }

    /// How a clause writes this, less its `except`: `Effect`, `Write(*)` or `WriteCell(inv::*)`.
    pub(crate) fn head(&self) -> String {
        match (self.family, &self.owner) {
            (Some(family), Some(owner)) => format!("{}({owner}::*)", family.name()),
            (Some(family), None) => family.to_string(),
            (None, _) => (if self.of_causes { "Effect" } else { "Context" }).to_string(),
        }
    }

    /// Whether this holds every variable `other`'s owner does.
    fn owns(&self, other: &Option<Owner>) -> bool {
        match (&self.owner, other) {
            (None, _) => true,
            (Some(a), Some(b)) => a.contains(b),
            (Some(_), None) => false,
        }
    }

    /// Whether a concrete capability belongs to this top before exclusions.
    fn includes_concrete(&self, item: &Capability) -> bool {
        item.of_causes() == self.of_causes
            && self.family.is_none_or(|f| f.has(item))
            && self
                .owner
                .as_ref()
                .is_none_or(|o| item.variable().is_some_and(|x| o.holds_variable(x)))
    }

    /// Whether this top's direction, family and owner contain all of the
    /// other's, before exclusions.
    fn contains_top(&self, other: &Every) -> bool {
        self.of_causes == other.of_causes
            && (self.family.is_none() || self.family == other.family)
            && self.owns(&other.owner)
    }

    /// A complete exclusion holds without inspecting the types of individual
    /// items. An exclusion that itself takes something away is not such a proof.
    fn excluded_by_top<'a>(&self, except: impl IntoIterator<Item = &'a Capability>) -> bool {
        except.into_iter().any(|item| {
            matches!(item, Capability::Every(top) if top.except.is_empty() && top.contains_top(self))
        })
    }

    /// Whether this holds `item`: one of its direction and family that `except` does not take
    /// away, or, for another top, one that holds nothing this does not.
    pub fn holds(&self, vars: &mut dyn Vars, item: &Capability) -> bool {
        if item.of_causes() != self.of_causes {
            return false;
        }
        match item {
            Capability::Every(other) => {
                self.contains_top(other) && self.except.iter().all(|e| !other.overlaps_in(vars, e))
            }
            // A clause variable stands for whatever its bound admits, so a top holds it only
            // where the bound takes away all the top does.
            Capability::Param(p) => {
                self.family.is_none()
                    && self.except.iter().all(|e| {
                        taken_away(vars, e, &p.param.clause_except)
                            || taken_away(vars, e, &p.except)
                    })
            }
            item => {
                self.includes_concrete(item)
                    && !taken_away(vars, item, &self.except)
                    && !self
                        .except
                        .iter()
                        .any(|excluded| excluded.overlaps_access(item))
            }
        }
    }

    /// Whether this and `item` hold a capability in common: a top meets a family top unless
    /// it takes the family away, since no list of capabilities exhausts a family.
    pub fn overlaps_in(&self, vars: &mut dyn Vars, item: &Capability) -> bool {
        match item {
            Capability::Every(other) => self.meet(vars, other).is_some(),
            item if item.footprint().is_some() => {
                self.includes_concrete(item) && !taken_away(vars, item, &self.except)
            }
            item => self.holds(vars, item),
        }
    }

    /// [`Self::overlaps_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn overlaps(&self, item: &Capability) -> bool {
        self.overlaps_in(&mut Closed::default(), item)
    }

    /// Whether this holds a capability naming a mutable variable: a write or a read.
    pub fn names_mutable_variables(&self, solver: &mut Solver) -> bool {
        [Family::Read, Family::Write]
            .into_iter()
            .any(|f| self.overlaps_in(solver, &Capability::Every(f.top())))
    }

    /// Whether this holds a capability naming a feed: an append.
    pub fn names_feeds(&self, solver: &mut Solver) -> bool {
        self.overlaps_in(solver, &Capability::Every(Family::Append.top()))
    }

    /// Whether this raises every type: it holds `Raise(*)`.
    pub fn raises_anything(&self, solver: &mut Solver) -> bool {
        self.holds(solver, &Capability::Every(Family::Raise.top()))
    }

    /// This, taking away `except` instead, less what lies outside it.
    #[expect(
        clippy::mutable_key_type,
        reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
                  and a trait hashes and orders by its module path and name"
    )]
    fn with_except(&self, vars: &mut dyn Vars, except: BTreeSet<Capability>) -> Every {
        let bare = Every {
            except: BTreeSet::new(),
            ..self.clone()
        };
        let overlapping: Vec<Capability> = except
            .into_iter()
            .filter(|e| bare.overlaps_in(vars, e))
            .collect();
        Every {
            except: pruned(vars, overlapping),
            ..bare
        }
    }

    /// This with `items` taken away too.
    #[expect(
        clippy::mutable_key_type,
        reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
                  and a trait hashes and orders by its module path and name"
    )]
    pub fn less(&self, vars: &mut dyn Vars, items: impl IntoIterator<Item = Capability>) -> Every {
        let mut except = self.except.clone();
        except.extend(items);
        self.with_except(vars, except)
    }

    /// Whether `except` takes all of this away.
    pub fn is_taken(&self, vars: &mut dyn Vars) -> bool {
        let bare = Every {
            except: BTreeSet::new(),
            ..self.clone()
        };
        taken_away(vars, &Capability::Every(bare), &self.except)
    }

    /// The top holding what this or `other`, of its direction and family, holds: what both
    /// take away.
    fn join(&self, vars: &mut dyn Vars, other: &Every) -> Every {
        let mut kept = |a: &Every, b: &Every| {
            a.except
                .iter()
                .filter(|e| taken_away(vars, e, &b.except))
                .cloned()
                .collect::<Vec<_>>()
        };
        let mut except = kept(self, other);
        except.extend(kept(other, self));
        for a in &self.except {
            for b in &other.except {
                except.extend(a.intersect_access(b));
            }
        }
        self.with_except(vars, except.into_iter().collect())
    }

    /// The top holding what both this and `other` hold, `None` when they hold nothing in
    /// common: the narrower family, less what either takes away.
    pub fn meet(&self, vars: &mut dyn Vars, other: &Every) -> Option<Every> {
        if self.of_causes != other.of_causes {
            return None;
        }
        let family = match (self.family, other.family) {
            (None, f) | (f, None) => f,
            (Some(f), Some(g)) if f == g => Some(f),
            _ => return None,
        };
        let owner = if self.owns(&other.owner) {
            other.owner.clone()
        } else if other.owns(&self.owner) {
            self.owner.clone()
        } else {
            return None;
        };
        let met = Every {
            of_causes: self.of_causes,
            family,
            owner,
            except: BTreeSet::new(),
        }
        .less(vars, self.except.iter().chain(&other.except).cloned());
        (!met.is_taken(vars)).then_some(met)
    }
}

/// `items` less each that another holds: one of two that hold each other, the first, stays.
#[expect(
    clippy::mutable_key_type,
    reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
              and a trait hashes and orders by its module path and name"
)]
pub fn pruned(
    vars: &mut dyn Vars,
    items: impl IntoIterator<Item = Capability>,
) -> BTreeSet<Capability> {
    let items: BTreeSet<Capability> = items.into_iter().collect();
    items
        .iter()
        .filter(|e| {
            !items
                .iter()
                .any(|f| f != *e && f.holds(vars, e) && (!e.holds(vars, f) || f < *e))
        })
        .cloned()
        .collect()
}

/// ` except x` or ` except (x, y)` for what `except` takes away, and nothing when it takes
/// nothing (`docs/chl-spec.md`, "Writing requirements and effects").
#[expect(
    clippy::mutable_key_type,
    reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
              and a trait hashes and orders by its module path and name"
)]
pub fn except_text(vars: &mut dyn Vars, except: &BTreeSet<Capability>) -> String {
    let taken: Vec<String> = except.iter().map(|c| c.rendered(vars)).collect();
    format_exclusions(&taken)
}

fn format_exclusions(taken: &[String]) -> String {
    match taken {
        [] => String::new(),
        [one] => format!(" except {one}"),
        many => format!(" except ({})", many.join(", ")),
    }
}

/// Whether `except` takes `item` away: it lists it, or a top it lists holds it, or it lists a
/// `Raise(T)` and the item raises a subtype of `T` (`docs/chl-spec.md`, "Writing requirements
/// and effects").
#[expect(
    clippy::mutable_key_type,
    reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
              and a trait hashes and orders by its module path and name"
)]
pub fn taken_away(vars: &mut dyn Vars, item: &Capability, except: &BTreeSet<Capability>) -> bool {
    except.iter().any(|e| e.holds(vars, item))
}

/// The `requires` and `causes` clauses of a [`Type::Fun`](crate::ccl::Type::Fun).
///
/// One pointer, because every function type carries one. A clause allocates its full set.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Capabilities(Rc<Repr>);

/// What a [`Capabilities`] is.
#[derive(Debug, PartialEq, Eq, Hash)]
pub enum Repr {
    /// A set the type states.
    Clause(Box<CapabilityClause>),
    /// A set inference is still collecting (`src/ccl/design/type-inference.md`,
    /// "Capability variables").
    Var(Rc<CapabilityVar>),
    /// A written type receives the actual value at one position and provides
    /// its declared capabilities at another.
    Split {
        accepted: Rc<CapabilityVar>,
        provided: Rc<CapabilityVar>,
    },
    /// What a node's children do, built while one of them is still a variable: [`of_children`]
    /// and [`of_parts`] leave it to be read as each variable is, by the run that holds them,
    /// and coalesce settles it (`src/ccl/design/type-inference.md`, "Capabilities on every
    /// expression").
    Children(Children),
}

/// The values [`Capabilities::set_reading`] has read, by allocation. Each entry holds its value,
/// so a walk that replaces the slots it reads cannot free an allocation and see its address
/// reused while the map stands.
pub(crate) type ReadValues = HashMap<*const Repr, (Capabilities, CapabilitySet)>;

/// The live copies of capability unions in one freshening.
#[derive(Default)]
pub(crate) struct CopiedCapabilityUnions(HashMap<*const Repr, CopiedCapabilityUnion>);

struct CopiedCapabilityUnion {
    // Keep the source address from being reused, without retaining its children.
    _source: Weak<Repr>,
    copy: Weak<Repr>,
}

impl CopiedCapabilityUnions {
    pub(crate) fn get(&self, original: &Capabilities) -> Option<Capabilities> {
        let entry = self.0.get(&Rc::as_ptr(&original.0))?;
        entry.copy.upgrade().map(Capabilities)
    }

    pub(crate) fn record(&mut self, original: &Capabilities, copy: &Capabilities) {
        self.0.insert(
            Rc::as_ptr(&original.0),
            CopiedCapabilityUnion {
                _source: Rc::downgrade(&original.0),
                copy: Rc::downgrade(&copy.0),
            },
        );
    }
}

type ChildRead = crate::ccl::infer::solver::state::Stamped<
    (
        crate::ccl::infer::solver::state::SolverId,
        crate::ccl::infer::solver::state::CapabilityRevision,
    ),
    CapabilitySet,
>;

/// The parts a [`Repr::Children`] unions.
#[derive(Debug)]
pub struct Children {
    parts: ChildParts,
    /// The transaction requirement the block supplies to its body.
    transaction: Option<Rc<Requirement>>,
    /// Whether copying this union only changes variable handles.
    only_variables: bool,
    quantified: bool,
    /// The set the parts union, at the solver and its revision it was read at, as for
    /// [`CapabilityVar::resolved`]. The node holding the union can be shared, and each solver
    /// counts its own facts, so the revision alone names no reading. The cache occupies no set
    /// storage until the union is read.
    read_at: std::cell::OnceCell<Box<ChildRead>>,
}

type ChildPart = (Capabilities, Option<Rc<[crate::ccl::Type]>>);

/// Up to two uncaught parts fit in the union's allocation. A part can carry the clauses of the
/// `try` whose body it is.
#[derive(Debug, PartialEq, Eq, Hash)]
enum ChildParts {
    Inline([Option<Capabilities>; 2]),
    Boxed(Box<[ChildPart]>),
}

impl FromIterator<ChildPart> for ChildParts {
    fn from_iter<I: IntoIterator<Item = ChildPart>>(parts: I) -> Self {
        let mut parts = parts.into_iter().fuse();
        let first = parts.next();
        let second = parts.next();
        let third = parts.next();
        if third.is_none()
            && first.as_ref().is_none_or(|(_, catches)| catches.is_none())
            && second.as_ref().is_none_or(|(_, catches)| catches.is_none())
        {
            Self::Inline([first.map(|(part, _)| part), second.map(|(part, _)| part)])
        } else {
            Self::Boxed(
                first
                    .into_iter()
                    .chain(second)
                    .chain(third)
                    .chain(parts)
                    .collect(),
            )
        }
    }
}

impl ChildParts {
    fn iter(&self) -> impl Iterator<Item = (&Capabilities, Option<&Rc<[crate::ccl::Type]>>)> {
        use itertools::Either;
        match self {
            Self::Inline(parts) => Either::Left(parts.iter().flatten().map(|part| (part, None))),
            Self::Boxed(parts) => {
                Either::Right(parts.iter().map(|(part, catches)| (part, catches.as_ref())))
            }
        }
    }
}

/// Equality and hashing read the parts, not what reading them answered.
impl PartialEq for Children {
    fn eq(&self, other: &Self) -> bool {
        self.parts == other.parts && self.transaction == other.transaction
    }
}

impl Eq for Children {}

impl Hash for Children {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.parts.hash(state);
        self.transaction.hash(state);
    }
}

impl Children {
    /// The union's operands and transaction discharge, independent of its cached value.
    pub(crate) fn structure(
        &self,
    ) -> (
        impl Iterator<Item = (&Capabilities, Option<&[crate::ccl::Type]>)>,
        bool,
    ) {
        (
            self.parts
                .iter()
                .map(|(part, catches)| (part, catches.map(Rc::as_ref))),
            self.transaction.is_some(),
        )
    }

    /// Structural order of a held term's union, without reading its cached answer.
    pub(crate) fn cmp_for_term(&self, other: &Self) -> std::cmp::Ordering {
        use crate::ccl::ty::{cmp_capabilities_for_term, cmp_type_lists_for_term};
        let mut a = self.parts.iter();
        let mut b = other.parts.iter();
        self.transaction.cmp(&other.transaction).then_with(|| {
            loop {
                match (a.next(), b.next()) {
                    (None, None) => break std::cmp::Ordering::Equal,
                    (None, Some(_)) => break std::cmp::Ordering::Less,
                    (Some(_), None) => break std::cmp::Ordering::Greater,
                    (Some((x, xc)), Some((y, yc))) => {
                        let order = cmp_capabilities_for_term(x, y).then_with(|| match (xc, yc) {
                            (Some(x), Some(y)) => cmp_type_lists_for_term(x, y),
                            (Some(_), None) => std::cmp::Ordering::Greater,
                            (None, Some(_)) => std::cmp::Ordering::Less,
                            (None, None) => std::cmp::Ordering::Equal,
                        });
                        if !order.is_eq() {
                            break order;
                        }
                    }
                }
            }
        })
    }

    /// Whether a part is still a variable, or a union holding one.
    fn is_pending(&self) -> bool {
        self.parts.iter().any(|(part, _)| part.is_pending())
    }

    /// The set the parts union, each read through `read`.
    fn union(
        &self,
        vars: &mut dyn Vars,
        read: &mut dyn FnMut(&mut dyn Vars, &Capabilities) -> CapabilitySet,
    ) -> CapabilitySet {
        let mut set = CapabilitySet::default();
        for (part, catches) in self.parts.iter() {
            let mut theirs = read(vars, part);
            if let Some(clauses) = catches {
                theirs.causes.retain(|e| !caught_by(vars, clauses, e));
            }
            if !theirs.is_empty() {
                set = set.union(vars, &theirs);
            }
        }
        if let Some(required) = &self.transaction {
            set.requires.remove(required.as_ref());
            let taken = taken_from_tops(required);
            for top in std::mem::take(&mut set.tops) {
                let passed = top.less(vars, [taken.clone()]);
                if !passed.is_taken(vars) {
                    set.add_every_in(vars, passed);
                }
            }
        }
        set
    }

    /// These parts with `f` applied to each.
    fn map_parts(&self, f: &mut dyn FnMut(&Capabilities) -> Capabilities) -> Children {
        Children::new(
            self.parts
                .iter()
                .map(|(part, catches)| (f(part), catches.cloned()))
                .collect(),
            self.transaction.clone(),
        )
    }

    /// These parts with what each holds rewritten, the types a part's `try` catches and the
    /// transaction requirement included
    /// ([`crate::ccl::infer::solver::held::HoldsSolverState::rewrite_held`]); `None` where none changed.
    fn rewrite_parts(
        &self,
        m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter,
    ) -> Option<Children> {
        use crate::ccl::infer::solver::held::HoldsSolverState;
        let mut changed = false;
        let parts = self
            .parts
            .iter()
            .map(|(part, catches)| {
                let mut part = part.clone();
                changed |= part.rewrite_held(m);
                let catches = catches.map(|catches| {
                    let mut rewritten: Vec<crate::ccl::Type> = catches.to_vec();
                    for ty in &mut rewritten {
                        changed |= ty.rewrite_held(m);
                    }
                    Rc::from(rewritten)
                });
                (part, catches)
            })
            .collect();
        let transaction = self.transaction.as_ref().map(|required| {
            let mut rewritten = (**required).clone();
            changed |= rewritten.rewrite_held(m);
            Rc::new(rewritten)
        });
        changed.then(|| Children::new(parts, transaction))
    }

    fn new(parts: ChildParts, transaction: Option<Rc<Requirement>>) -> Self {
        let (only_variables, quantified) = parts.iter().fold(
            (true, false),
            |(only_variables, quantified), (part, catches)| {
                (
                    only_variables && catches.is_none() && part.copies_only_variables(),
                    quantified || part.has_quantified_parts(),
                )
            },
        );
        Children {
            parts,
            transaction,
            only_variables,
            quantified,
            read_at: Default::default(),
        }
    }

    /// The set the parts union, read through [`Capabilities::set`].
    fn set(&self, vars: &mut dyn Vars) -> CapabilitySet {
        let Some(now) = vars
            .run()
            .map(|solver| (solver.id(), solver.capability_revision()))
        else {
            // Closed types hold no capability variable, so their union needs no cache.
            return self.union(vars, &mut |vars, part| part.set_in(vars));
        };
        let read_at = self.read_at.get_or_init(Box::default);
        if let Some(set) = read_at.at(&now) {
            return set;
        }
        let set = self.union(vars, &mut |vars, part| part.set_in(vars));
        read_at.store(now, set.clone());
        set
    }
}

/// The capabilities a function type or a `def` states.
#[derive(Debug, Clone, Default)]
pub struct CapabilityClause {
    /// The requirements and effects the clauses list.
    pub set: CapabilitySet,
    /// Whether the `requires` clause, and the `causes` clause, admit what inference adds: a
    /// written `_`, or a `def`'s clause without `only`.
    pub open_requires: bool,
    pub open_causes: bool,
    /// The source span for checking the annotation and reporting a mismatch.
    pub at: Option<chl_parser::ast::Span>,
    /// An exact contract recovered from normalized capability constraints.
    pub check_input: bool,
    /// A `def`'s clauses, which the stamp on its body's lambda carries to the body's effect
    /// variable (`Typing::function_body`). As an annotation the stamp states nothing.
    pub of_def: bool,
    /// An instance's function's clauses, its signature's: the parameters they name are the
    /// instance's associated effect types, which the body defines rather than is bounded by
    /// (`docs/chl-spec.md`, "Effects in traits"). It says whose signature they are.
    pub of_instance: Option<Signature>,
}

impl CapabilityClause {
    pub(crate) fn form(&self) -> (bool, bool, bool, Option<Signature>) {
        (
            self.open_requires,
            self.open_causes,
            self.of_def,
            self.of_instance,
        )
    }

    pub(crate) fn is_materialized(&self) -> bool {
        self.at.is_none() && !self.check_input && self.form() == (false, false, false, None)
    }

    fn with_set(&self, set: CapabilitySet) -> Self {
        Self {
            set,
            at: self.at,
            check_input: self.check_input,
            open_requires: self.open_requires,
            open_causes: self.open_causes,
            of_def: self.of_def,
            of_instance: self.of_instance,
        }
    }
}

impl PartialEq for CapabilityClause {
    fn eq(&self, other: &Self) -> bool {
        self.form() == other.form() && self.set == other.set
    }
}

impl Eq for CapabilityClause {}

impl Hash for CapabilityClause {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.form().hash(state);
        self.set.hash(state);
    }
}

/// Whose signature bounds an instance's function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Signature {
    /// A trait a program declares, whose signature is written in it.
    Written,
    /// One of the compiler's traits, an operator's or `Iterable`, written nowhere in a program.
    Compiler,
}

/// One requirement or effect, as a [`CapabilityVar`] records it.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Capability {
    Requires(Requirement),
    Causes(Effect),
    /// A declared parameter of a definition being emitted, which stands rigidly for what
    /// each use passes (`InferCtx::open_poly`).
    Param(ClauseParam),
    /// A top: `Effect` or `Context`, every capability of one direction, or a family's, less
    /// what `except` takes away.
    Every(Every),
}

/// One stored capability item, borrowed either from a set or a single-item value.
#[derive(Clone, Copy)]
pub(crate) enum CapabilityRef<'a> {
    Requires(&'a Requirement),
    Causes(&'a Effect),
    Param(&'a ClauseParam),
    Every(&'a Every),
}

impl<'a> CapabilityRef<'a> {
    pub(crate) fn of_causes(self) -> bool {
        match self {
            Self::Requires(_) => false,
            Self::Causes(_) => true,
            Self::Param(p) => p.of_causes,
            Self::Every(e) => e.of_causes,
        }
    }

    pub(crate) fn owned(self) -> Capability {
        match self {
            Self::Requires(r) => Capability::Requires(r.clone()),
            Self::Causes(e) => Capability::Causes(e.clone()),
            Self::Param(p) => Capability::Param(p.clone()),
            Self::Every(top) => Capability::Every(top.clone()),
        }
    }

    fn footprint(self) -> Option<&'a Footprint> {
        match self {
            Self::Requires(requirement) => requirement.footprint(),
            Self::Causes(effect) => effect.footprint(),
            Self::Param(_) | Self::Every(_) => None,
        }
    }

    fn variable(self) -> Option<&'a Name> {
        match self {
            Self::Requires(requirement) => requirement.footprint().map(|region| &region.root),
            Self::Causes(effect) => effect.variable(),
            Self::Param(_) | Self::Every(_) => None,
        }
    }

    fn keys(self) -> impl Iterator<Item = &'a EvaluatedKey> {
        let arguments = match self {
            Self::Param(p) => p.arguments.as_slice(),
            _ => &[],
        };
        self.footprint()
            .into_iter()
            .flat_map(|region| &region.path)
            .filter_map(|step| match step {
                FootprintStep::Index(Some(key)) => Some(key),
                _ => None,
            })
            .chain(arguments.iter().flatten())
    }

    fn key_names(self) -> impl Iterator<Item = &'a Name> {
        self.keys().filter_map(|key| match key {
            EvaluatedKey::Value(name) => Some(name),
            EvaluatedKey::Literal(_) => None,
        })
    }

    fn exclusions(self) -> impl Iterator<Item = Self> {
        match self {
            Self::Every(top) => top.except.iter(),
            Self::Param(p) => p.except.iter(),
            Self::Requires(_) | Self::Causes(_) => Default::default(),
        }
        .map(Capability::as_ref)
    }

    fn any_key(self, pred: &mut dyn FnMut(&Name) -> bool) -> bool {
        self.key_names().any(&mut *pred)
            || match self {
                Self::Every(_) | Self::Param(_) => self.exclusions().any(|item| item.any_key(pred)),
                Self::Requires(r) => r.ordering().is_some_and(|order| {
                    let width = order.binders().len() as u32;
                    order.capabilities.stated_set().is_some_and(|set| {
                        set.item_refs().any(|item| {
                            item.any_key(&mut |name| match name.pi_bound_index() {
                                Some(index) if index < width => false,
                                Some(index) => pred(&name.at_pi_index(index - width)),
                                None => pred(name),
                            })
                        })
                    })
                }),
                Self::Causes(_) => false,
            }
    }

    fn walk_held(self, v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor) {
        use crate::ccl::infer::solver::held::HoldsSolverState;
        for key in self.key_names() {
            v.capability_key(key);
        }
        match self {
            Self::Requires(r) => r.walk_held(v),
            Self::Causes(effect) => {
                v.effect(effect);
                if let Effect::Raise(raised) = effect {
                    raised.ty.walk_held(v);
                }
            }
            Self::Every(e) => e.except.walk_held(v),
            Self::Param(p) => p.walk_held(v),
        }
    }
}

impl Capability {
    pub(crate) fn as_ref(&self) -> CapabilityRef<'_> {
        match self {
            Self::Requires(r) => CapabilityRef::Requires(r),
            Self::Causes(e) => CapabilityRef::Causes(e),
            Self::Param(p) => CapabilityRef::Param(p),
            Self::Every(top) => CapabilityRef::Every(top),
        }
    }

    /// This with each variable it names mapped by `map`: a requirement's terms, and the
    /// variable an effect names. A copy of a definition renames the binders it binds in what
    /// its capabilities name, as in its types.
    pub(crate) fn renamed(&self, map: &impl Fn(&Name) -> Name) -> Capability {
        // A capability whose names the map keeps is the same capability, and keeps what
        // inference attached to it. The names a region's keys hold are renamed with its root:
        // a key is a binder of the definition as the root is.
        let renamed = self.map_names(&mut |n| map(n));
        if renamed == *self {
            self.clone()
        } else {
            renamed
        }
    }

    /// Every name this capability mentions: the variables it names and the keys of its
    /// regions.
    pub(crate) fn mentioned_names(&self) -> Vec<Name> {
        let mut names = Vec::new();
        self.map_names(&mut |n| {
            names.push(n.clone());
            n.clone()
        });
        names
    }

    /// Whether this capability holds every access or effect `item` denotes.
    fn holds(&self, vars: &mut dyn Vars, item: &Capability) -> bool {
        match (self, item) {
            (e, item) if e == item || e.covers_access(item) => true,
            (Capability::Every(top), item) => top.holds(vars, item),
            (Capability::Param(p), Capability::Param(q)) => p.includes(vars, q),
            (Capability::Causes(Effect::Raise(t)), Capability::Causes(Effect::Raise(raised))) => {
                raised
                    .resolved(vars)
                    .is_some_and(|s| t.resolved(vars).is_some_and(|t| covers(vars, &s, &t)))
            }
            // A transaction requirement is held by its resolved realm, as a stated one meets it
            // ([`Requirement::implied_by`]): an inferred realm is a type variable until
            // inference decides it.
            (Capability::Requires(e), Capability::Requires(r))
                if r.transaction_realm().is_some() =>
            {
                r.implied_by(vars, e)
            }
            _ => false,
        }
    }

    /// Whether this is an effect rather than a requirement.
    pub fn of_causes(&self) -> bool {
        self.as_ref().of_causes()
    }

    fn mapped_place(
        &self,
        map: &impl Fn(&Name) -> Option<Footprint>,
        map_key: &dyn Fn(&EvaluatedKey) -> Option<EvaluatedKey>,
        widen: bool,
    ) -> Option<Self> {
        let restate = |region: &Footprint| {
            let prefix = map(&region.root)?;
            if !widen
                && prefix
                    .path
                    .iter()
                    .any(|step| matches!(step, FootprintStep::Index(None)))
            {
                return None;
            }
            Some(region.mapped_key_terms(map_key, widen)?.under(&prefix))
        };
        Some(match self {
            Capability::Requires(r) => {
                if let Some(region) = r.footprint() {
                    Capability::Requires(Requirement::read_region_of(
                        r.0.trait_.clone(),
                        restate(region)?,
                    ))
                } else if let Some(order) = r.ordering() {
                    let width = order.binders().len() as u32;
                    Capability::Requires(r.with_ordering(
                        order.positions.clone(),
                        order.capabilities.mapped_key_terms(map, &|key| {
                            let exposed = match key {
                                EvaluatedKey::Value(Name::PiBound(r)) if r.index < width => {
                                    return Some(key.clone());
                                }
                                EvaluatedKey::Value(name @ Name::PiBound(r)) => {
                                    EvaluatedKey::Value(name.at_pi_index(r.index - width))
                                }
                                _ => key.clone(),
                            };
                            map_key(&exposed).map(|key| {
                                if let EvaluatedKey::Value(name) = &key
                                    && let Some(index) = name.pi_bound_index()
                                {
                                    return EvaluatedKey::Value(name.at_pi_index(index + width));
                                }
                                key
                            })
                        }),
                    ))
                } else {
                    Capability::Requires(r.clone())
                }
            }
            Capability::Causes(Effect::Write(p)) => Capability::Causes(Effect::Write(restate(p)?)),
            Capability::Causes(Effect::WriteCell(p)) => {
                Capability::Causes(Effect::WriteCell(restate(p)?))
            }
            Capability::Causes(e) => Capability::Causes(match e.variable() {
                None => e.clone(),
                Some(x) => e.naming(map(x)?.root),
            }),
            Capability::Every(top) => Capability::Every(Every {
                except: top
                    .except
                    .iter()
                    .filter_map(|item| item.mapped_place(map, map_key, !widen))
                    .collect(),
                ..top.clone()
            }),
            Capability::Param(p) => Capability::Param(ClauseParam {
                arguments: p
                    .arguments
                    .iter()
                    .map(|key| key.as_ref().and_then(map_key))
                    .collect(),
                except: p
                    .except
                    .iter()
                    .filter_map(|item| item.mapped_place(map, map_key, !widen))
                    .collect(),
                ..p.clone()
            }),
        })
    }

    fn map_names(&self, f: &mut dyn FnMut(&Name) -> Name) -> Self {
        match self {
            Capability::Requires(r) => Capability::Requires(r.map_terms(f)),
            Capability::Causes(e) => Capability::Causes(e.map_names(f)),
            Capability::Every(top) => Capability::Every(Every {
                except: top.except.iter().map(|item| item.map_names(f)).collect(),
                ..top.clone()
            }),
            Capability::Param(p) => Capability::Param(ClauseParam {
                arguments: p
                    .arguments
                    .iter()
                    .map(|key| match key {
                        Some(EvaluatedKey::Value(name)) => Some(EvaluatedKey::Value(f(name))),
                        key => key.clone(),
                    })
                    .collect(),
                except: p.except.iter().map(|item| item.map_names(f)).collect(),
                ..p.clone()
            }),
        }
    }

    fn any_key(&self, mut pred: impl FnMut(&Name) -> bool) -> bool {
        self.as_ref().any_key(&mut pred)
    }

    /// Restate entry keys without changing the storage root.
    pub(crate) fn map_keys(self, map: &impl Fn(&Name) -> Option<EvaluatedKey>) -> Self {
        if !self.any_key(|_| true) {
            return self;
        }
        self.map_key_terms(&|key| key.mapped_names(map))
    }

    pub(crate) fn map_exclusion_keys(
        &self,
        map: &impl Fn(&EvaluatedKey) -> Option<EvaluatedKey>,
    ) -> Option<Self> {
        self.mapped_place(&|name| Some(name.clone().into()), map, false)
    }

    fn map_key_terms(self, map: &impl Fn(&EvaluatedKey) -> Option<EvaluatedKey>) -> Self {
        self.mapped_place(&|name| Some(name.clone().into()), map, true)
            .expect("key mapping does not remove a positive capability")
    }

    /// Leaving a key's lexical scope widens a positive access. An exclusion mentioning
    /// that key is dropped rather than widened.
    pub(crate) fn within_key_scope(self, bound: &impl Fn(&Name) -> bool) -> Self {
        if !self.any_key(|name| !bound(name)) {
            return self;
        }
        self.map_keys(&|name| bound(name).then(|| EvaluatedKey::Value(name.clone())))
    }

    pub(crate) fn footprint(&self) -> Option<&Footprint> {
        match self {
            Capability::Requires(r) => r.footprint(),
            Capability::Causes(e) => e.footprint(),
            _ => None,
        }
    }

    fn same_access_family(&self, other: &Self) -> bool {
        match (self, other) {
            (Capability::Requires(a), Capability::Requires(b)) => a.trait_() == b.trait_(),
            (Capability::Causes(Effect::Write(_)), Capability::Causes(Effect::Write(_)))
            | (
                Capability::Causes(Effect::WriteCell(_)),
                Capability::Causes(Effect::WriteCell(_)),
            ) => true,
            _ => false,
        }
    }

    fn covers_access(&self, other: &Self) -> bool {
        self.same_access_family(other)
            && match (self.footprint(), other.footprint()) {
                (Some(a), Some(b)) => a.covers(b),
                _ => false,
            }
    }

    fn overlaps_access(&self, other: &Self) -> bool {
        self.same_access_family(other)
            && match (self.footprint(), other.footprint()) {
                (Some(a), Some(b)) => a.overlaps(b),
                _ => false,
            }
    }

    fn intersect_access(&self, other: &Self) -> Option<Self> {
        if !self.same_access_family(other) {
            return None;
        }
        let region = self.footprint()?.intersection(other.footprint()?)?;
        Some(match self {
            Capability::Requires(r) => {
                Capability::Requires(Requirement::read_region_of(r.0.trait_.clone(), region))
            }
            Capability::Causes(Effect::Write(_)) => Capability::Causes(Effect::Write(region)),
            Capability::Causes(Effect::WriteCell(_)) => {
                Capability::Causes(Effect::WriteCell(region))
            }
            _ => unreachable!("only read and write capabilities have regions"),
        })
    }

    /// Whether this may read or overwrite the region of a root cell (`cell`) or of an induction
    /// variable. A concrete capability of either family overlapping the region counts; a top or
    /// clause parameter counts when it may include an access of the root's own family, since a
    /// top that holds only the other family's accesses never reaches this root.
    pub(crate) fn accesses(
        &self,
        region: &Footprint,
        cell: bool,
        scope: &crate::ccl::infer::solver::smt::BinderScope,
    ) -> bool {
        if let Some(access) = self.footprint() {
            return access.overlaps_in(region, scope);
        }
        match self {
            Capability::Every(_) | Capability::Param(_) => if cell {
                [
                    Capability::Requires(Requirement::read_cell_region(region.clone())),
                    Capability::Causes(Effect::WriteCell(region.clone())),
                ]
            } else {
                [
                    Capability::Requires(Requirement::read_region(region.clone())),
                    Capability::Causes(Effect::Write(region.clone())),
                ]
            }
            .iter()
            .any(|item| {
                self.clone()
                    .within_key_scope(&|name| scope.contains_lexical(name))
                    .may_include(&mut Closed::default(), item)
            }),
            _ => self.variable() == Some(&region.root),
        }
    }

    /// Whether this may contain `item`, including what a top or clause parameter allows.
    pub fn may_include(&self, vars: &mut dyn Vars, item: &Capability) -> bool {
        match self {
            Capability::Every(top) => top.overlaps_in(vars, item),
            Capability::Param(param) => Every::of_direction(param.of_causes)
                .less(
                    vars,
                    param
                        .except
                        .iter()
                        .chain(&param.param.clause_except)
                        .cloned(),
                )
                .overlaps_in(vars, item),
            concrete => match item {
                Capability::Every(top) => top.overlaps_in(vars, concrete),
                item => concrete == item || concrete.overlaps_access(item),
            },
        }
    }

    /// Whether this may write a mutable variable or contribute to a feed.
    pub fn may_act_on_a_place(&self, vars: &mut dyn Vars) -> bool {
        [Family::Write, Family::WriteCell, Family::Append]
            .into_iter()
            .any(|family| self.may_include(vars, &Capability::Every(family.top())))
    }

    /// The families whose capabilities order a loop whose body causes one (`docs/chl-spec.md`,
    /// "Ordered loops"): a write, and an exception escaping the iteration.
    /// [`Self::orders_a_loop`] and [`Self::may_order_a_loop`] read it.
    const ORDERING: [Family; 2] = [Family::Write, Family::Raise];

    /// Whether a loop whose body causes this is ordered by it: a write to an induction variable,
    /// an exception, or a top holding either (`docs/chl-spec.md`, "Ordered loops"). A write orders the loop only
    /// where its variable is bound outside the iteration, which the caller decides. A clause
    /// parameter is not one: each use decides what it holds, through the loop's `OrderableIfRequiredBy`
    /// requirement.
    pub fn orders_a_loop(&self, solver: &mut Solver) -> bool {
        match self {
            Capability::Causes(e) => Self::ORDERING
                .into_iter()
                .any(|f| f.has(&Capability::Causes(e.clone()))),
            Capability::Every(every) => Self::ORDERING
                .into_iter()
                .any(|f| every.overlaps_in(solver, &Capability::Every(f.top()))),
            Capability::Param(_) | Capability::Requires(_) => false,
        }
    }

    /// Whether a loop whose body causes this may be ordered by it: what
    /// [`orders_a_loop`](Self::orders_a_loop), or a clause parameter whose bound, less its
    /// `except`, may hold such a capability.
    pub fn may_order_a_loop(&self, vars: &mut dyn Vars) -> bool {
        Self::ORDERING
            .into_iter()
            .any(|family| self.may_include(vars, &Capability::Every(family.top())))
    }

    /// Whether this may order a loop, considering only whole families.
    /// A proof of disjointness is independent of how any types later settle.
    pub(crate) fn may_order_by_family(&self) -> bool {
        self.of_causes()
            && Self::ORDERING.into_iter().any(|family| match self {
                Self::Every(top) => {
                    let part = Every {
                        owner: top.owner.clone(),
                        ..family.top()
                    };
                    top.contains_top(&part) && !part.excluded_by_top(&top.except)
                }
                Self::Param(param) => !family
                    .top()
                    .excluded_by_top(param.except.iter().chain(&param.param.clause_except)),
                item => family.has(item),
            })
    }
}

/// A [`Capability`] with the node it entered at.
///
/// Equality, ordering and hashing leave out [`at`](Self::at): where a capability entered does not
/// make it another capability, and a set keeps the first place it entered.
#[derive(Debug, Clone)]
pub struct LocatedCapability {
    pub item: Capability,
    /// The node where the capability entered the variable holding it: the statement recording
    /// it, or the call an edge carried it through. `None` for one a type states.
    pub at: Option<NodeId>,
}

impl LocatedCapability {
    fn key(&self) -> &Capability {
        &self.item
    }
}

impl PartialEq for LocatedCapability {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}

impl Eq for LocatedCapability {}

impl PartialOrd for LocatedCapability {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for LocatedCapability {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key().cmp(other.key())
    }
}

impl Hash for LocatedCapability {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

/// How an edge restates entry keys. An absent key stays put and one mapped
/// to `None` widens. A constraint and a call use the same correspondence.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct KeyTransport(BTreeMap<EvaluatedKey, Option<EvaluatedKey>>);

impl KeyTransport {
    pub(crate) fn from_keys(
        mut keys: BTreeMap<EvaluatedKey, Option<EvaluatedKey>>,
    ) -> Option<Rc<Self>> {
        keys.retain(|from, to| Some(from) != to.as_ref());
        (!keys.is_empty()).then(|| Rc::new(Self(keys)))
    }

    /// Express a source key in the constraint's common frame, then read it
    /// back at the receiving end. Only names and literals can select entries.
    /// No other part of the substitutions belongs to the capability graph.
    pub(crate) fn edge(
        source: &crate::ccl::subst::Subst,
        holder: &crate::ccl::subst::Subst,
        bound: impl Fn(&Name) -> bool,
    ) -> Option<Rc<Self>> {
        let mut keys = BTreeMap::new();
        let mut unique = BTreeMap::new();
        for name in holder.binders().filter(|name| bound(name)) {
            let formal = EvaluatedKey::Value(name.clone());
            let actual = holder.footprint_key(name);
            if actual.as_ref() == Some(&formal) {
                continue;
            }
            // The substituted name no longer denotes itself in the common
            // frame. Only a unique formal can stand for its actual key.
            keys.insert(formal.clone(), None);
            if let Some(actual) = actual {
                unique
                    .entry(actual)
                    .and_modify(|entry| *entry = None)
                    .or_insert(Some(formal));
            }
        }
        for (actual, formal) in unique {
            if formal.is_some() {
                keys.insert(actual, formal);
            }
        }
        // All source images read the same receiving map, simultaneously.
        let images: Vec<_> = source
            .binders()
            .map(|name| {
                let target = source
                    .footprint_key(name)
                    .and_then(|key| keys.get(&key).cloned().unwrap_or(Some(key)));
                (EvaluatedKey::Value(name.clone()), target)
            })
            .collect();
        keys.extend(images);
        Self::from_keys(keys)
    }

    pub(crate) fn renamed(&self, mut rename: impl FnMut(&EvaluatedKey) -> EvaluatedKey) -> Self {
        Self(
            self.0
                .iter()
                .map(|(from, to)| (rename(from), to.as_ref().map(&mut rename)))
                .collect(),
        )
    }

    /// Other source keys that arrive at `key` and can be named at the source.
    fn preimages(
        &self,
        key: &EvaluatedKey,
        expressible: impl Fn(&EvaluatedKey) -> bool,
    ) -> Vec<EvaluatedKey> {
        self.0
            .iter()
            .filter(|(from, to)| to.as_ref() == Some(key) && expressible(from))
            .map(|(from, _)| from.clone())
            .collect()
    }

    fn restate(&self, key: &EvaluatedKey) -> Option<EvaluatedKey> {
        self.0
            .get(key)
            .cloned()
            .unwrap_or_else(|| Some(key.clone()))
    }
}

/// What an edge into a [`CapabilityVar`] lets through
/// (`src/ccl/design/type-inference.md`, "Capability variables").
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Filter {
    /// How the edge restates entry keys; `None` keeps them.
    pub keys: Option<Rc<KeyTransport>>,
    /// A clause parameter receives capabilities of its own direction.
    pub of_causes: Option<bool>,
    /// An open clause provides its input until the enclosing definition bounds it.
    pub(crate) while_clause_open: bool,
    /// The edge holds only once this kind resolves to data: a lambda that turns out to be a
    /// collection is evaluated where it is built, so its body's capabilities are the enclosing
    /// body's, and a lambda that turns out to be a function's are latent in its type.
    pub when_data: Option<Rc<crate::ccl::ty::FunKindVar>>,
    /// Requirements the edge's context supplies, `Transaction` inside a `with begin():`
    /// body.
    pub discharges: BTreeSet<Requirement>,
    /// The node the edge stands for, a call: each capability crossing it entered the receiving
    /// variable there.
    pub at: Option<NodeId>,
    /// The items a written clause states beside the parameter the edge leads to: the
    /// parameter stands for the rest of the clause, not for these.
    pub stated: BTreeSet<Capability>,
    /// The exceptions a `try` catches, where the edge leaves a `try`'s body.
    pub catches: Option<Rc<Catch>>,
    /// What a clause's `except` takes out of the clause variable the edge leaves
    /// (`docs/chl-spec.md`, "Writing requirements and effects").
    pub except: BTreeSet<Capability>,
}

impl Filter {
    /// A top can hide the type of an item a context supplies once. Keep the
    /// actual requirement so the supplying block can relate its operand
    /// ([`Step::relate_discharged`]). Today only transactions have such a family.
    pub(crate) fn supplied_through(top: &Every) -> Option<Self> {
        let mut vars = Closed::default();
        let admitted = top.meet(&mut vars, &Family::Transaction.top())?;
        let rest = Every::of_direction(false).less(&mut vars, [Capability::Every(admitted)]);
        Some(Self {
            of_causes: Some(false),
            except: BTreeSet::from([Capability::Every(rest)]),
            ..Self::default()
        })
    }

    fn clause_open(&self, solver: &Solver, source: &CapabilityVar) -> bool {
        !self.while_clause_open || {
            let (requires, causes) = source.closed(solver);
            match self.of_causes {
                Some(true) => !causes,
                Some(false) => !requires,
                None => unreachable!("an open clause edge has one direction"),
            }
        }
    }

    fn walk_held(&self, v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor) {
        use crate::ccl::infer::solver::held::{Held, HoldsSolverState};
        if let Some(kind) = &self.when_data {
            v.held(Held::FunKind(Rc::clone(kind)));
        }
        if let Some(keys) = &self.keys {
            for key in keys.0.keys().chain(keys.0.values().flatten()) {
                if let EvaluatedKey::Value(name) = key {
                    v.key_binder(name);
                }
            }
        }
        for r in &self.discharges {
            r.walk_held(v);
        }
        self.stated.walk_held(v);
        self.except.walk_held(v);
        if let Some(catch) = &self.catches {
            for ty in catch.clauses() {
                ty.walk_held(v);
            }
        }
    }
}

/// Native capability constraints of a generalized type. The parameter identities
/// have no solver home. Each premise names a generating judgment, not a pushed
/// item or a composed path.
#[derive(Debug, Clone, Default)]
pub struct CapabilityScheme {
    pub(crate) parameters: Vec<Rc<CapabilityVar>>,
    pub(crate) premises: Vec<CapabilityPremise>,
    pub(crate) orderings: Vec<Requirement>,
}

#[derive(Debug, Clone)]
pub(crate) enum CapabilityPremise {
    Catchable {
        input: Capabilities,
        catch: Rc<Catch>,
    },
    Contains {
        owner: Rc<CapabilityVar>,
        value: LocatedCapability,
    },
    Within {
        owner: Rc<CapabilityVar>,
        upper: Upper,
    },
    Flows(CapabilityFlow),
    OpenInput(Rc<CapabilityVar>),
    /// This direction is the union of its generating contributions, not an input.
    Defined {
        owner: Rc<CapabilityVar>,
        of_causes: bool,
    },
    InputProxy {
        source: Rc<CapabilityVar>,
        proxy: Rc<CapabilityVar>,
    },
    TraitEffect {
        owner: Rc<CapabilityVar>,
        premise: usize,
        assoc: crate::ccl::ty::TypeParamId,
    },
}

#[derive(Debug, Clone)]
pub(crate) struct CapabilityFlow {
    pub source: Rc<CapabilityVar>,
    pub target: Rc<CapabilityVar>,
    pub filter: Filter,
}

impl HoldsSolverState for CapabilityFlow {
    fn walk_held(&self, v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor) {
        use crate::ccl::infer::solver::held::Held;
        v.held(Held::Capability(Rc::clone(&self.source)));
        v.held(Held::Capability(Rc::clone(&self.target)));
        self.filter.walk_held(v);
    }
    fn rewrite_held(&mut self, m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter) -> bool {
        rewrite_capability_identity(&mut self.source, m)
            | rewrite_capability_identity(&mut self.target, m)
            | self.filter.rewrite_held(m)
    }
}

type Cmp = std::cmp::Ordering;

fn cmp_sequence<A, B>(
    a: impl IntoIterator<Item = A>,
    b: impl IntoIterator<Item = B>,
    mut cmp: impl FnMut(A, B) -> Cmp,
) -> Cmp {
    let (mut a, mut b) = (a.into_iter(), b.into_iter());
    loop {
        match (a.next(), b.next()) {
            (None, None) => return Cmp::Equal,
            (None, Some(_)) => return Cmp::Less,
            (Some(_), None) => return Cmp::Greater,
            (Some(a), Some(b)) => {
                let order = cmp(a, b);
                if !order.is_eq() {
                    return order;
                }
            }
        }
    }
}

fn cmp_requirement_scheme(a: &Requirement, b: &Requirement) -> Cmp {
    use crate::ccl::ty::{cmp_trait_for_term, cmp_type_for_term};
    a.cmp_identity(b)
        .then_with(|| cmp_trait_for_term(&a.0, &b.0))
        .then_with(|| match (a.ordering(), b.ordering()) {
            (Some(a), Some(b)) => cmp_type_for_term(&a.positions, &b.positions)
                .then_with(|| cmp_sequence(&a.iter, &b.iter, cmp_type_for_term))
                .then_with(|| cmp_capabilities_scheme(&a.capabilities, &b.capabilities))
                .then_with(|| {
                    cmp_sequence(&a.assumptions, &b.assumptions, |a, b| {
                        cmp_trait_for_term(a, b)
                    })
                }),
            _ => Cmp::Equal,
        })
}

fn cmp_effect_scheme(a: &Effect, b: &Effect) -> Cmp {
    a.cmp(b).then_with(|| match (a, b) {
        (Effect::Raise(a), Effect::Raise(b)) => crate::ccl::ty::cmp_type_for_term(&a.ty, &b.ty),
        _ => Cmp::Equal,
    })
}

fn cmp_capability_scheme(a: &Capability, b: &Capability) -> Cmp {
    a.cmp(b).then_with(|| match (a, b) {
        (Capability::Requires(a), Capability::Requires(b)) => cmp_requirement_scheme(a, b),
        (Capability::Causes(a), Capability::Causes(b)) => cmp_effect_scheme(a, b),
        (Capability::Param(a), Capability::Param(b)) => {
            cmp_sequence(&a.except, &b.except, cmp_capability_scheme)
        }
        (Capability::Every(a), Capability::Every(b)) => {
            cmp_sequence(&a.except, &b.except, cmp_capability_scheme)
        }
        _ => Cmp::Equal,
    })
}

fn cmp_set_scheme(a: &CapabilitySet, b: &CapabilitySet) -> Cmp {
    cmp_sequence(a.items(), b.items(), |a, b| cmp_capability_scheme(&a, &b)).then_with(|| {
        a.vars
            .iter()
            .map(|(k, v)| (k, v.var.uid, v.at_position))
            .cmp(b.vars.iter().map(|(k, v)| (k, v.var.uid, v.at_position)))
    })
}

fn cmp_capabilities_scheme(a: &Capabilities, b: &Capabilities) -> Cmp {
    use crate::ccl::ty::cmp_type_lists_for_term;
    crate::ccl::ty::cmp_capabilities_for_term(a, b).then_with(|| match (a.repr(), b.repr()) {
        (Repr::Clause(a), Repr::Clause(b)) => cmp_set_scheme(&a.set, &b.set),
        (Repr::Children(a), Repr::Children(b)) => {
            cmp_sequence(a.parts.iter(), b.parts.iter(), |(a, ac), (b, bc)| {
                cmp_capabilities_scheme(a, b)
                    .then_with(|| cmp_sequence(ac, bc, |a, b| cmp_type_lists_for_term(a, b)))
            })
        }
        _ => Cmp::Equal,
    })
}

impl Filter {
    fn cmp_for_scheme(&self, other: &Self) -> Cmp {
        use crate::ccl::ty::cmp_type_lists_for_term;
        self.of_causes
            .cmp(&other.of_causes)
            .then_with(|| self.while_clause_open.cmp(&other.while_clause_open))
            .then_with(|| {
                self.when_data
                    .as_ref()
                    .map(|k| k.uid)
                    .cmp(&other.when_data.as_ref().map(|k| k.uid))
            })
            .then_with(|| self.keys.cmp(&other.keys))
            .then_with(|| cmp_sequence(&self.discharges, &other.discharges, cmp_requirement_scheme))
            .then_with(|| cmp_sequence(&self.stated, &other.stated, cmp_capability_scheme))
            .then_with(|| cmp_sequence(&self.except, &other.except, cmp_capability_scheme))
            .then_with(|| {
                cmp_sequence(&self.catches, &other.catches, |a, b| {
                    a.node
                        .cmp(&b.node)
                        .then_with(|| cmp_type_lists_for_term(&a.clauses, &b.clauses))
                })
            })
            .then_with(|| self.at.cmp(&other.at))
    }
}

impl Upper {
    fn cmp_for_scheme(&self, other: &Self) -> Cmp {
        self.of_requires
            .cmp(&other.of_requires)
            .then_with(|| self.of_causes.cmp(&other.of_causes))
            .then_with(|| cmp_capabilities_scheme(&self.allowed, &other.allowed))
            .then_with(|| cmp_sequence(&self.forbidden, &other.forbidden, cmp_effect_scheme))
    }
}

impl CapabilityPremise {
    pub(crate) fn catchable_by(
        param: ClauseParam,
        catch: Rc<Catch>,
        binder: &crate::ccl::FunBinder,
    ) -> Self {
        Self::Catchable {
            input: Capabilities::known(CapabilitySet {
                params: [param].into(),
                ..Default::default()
            })
            .close_written_keys(binder),
            catch,
        }
    }

    pub(crate) fn catchable_parameter(input: &Capabilities) -> Option<&ClauseParam> {
        let set = input.known_set()?;
        let mut items = set.items();
        let Capability::Param(p) = items.next()? else {
            return None;
        };
        (items.next().is_none() && p.of_causes && p.except.is_empty() && p.catches.is_none())
            .then(|| set.params.first())
            .flatten()
    }

    fn key(&self) -> (u8, CapabilityVarId, Option<CapabilityVarId>) {
        match self {
            Self::Contains { owner, .. } => (0, owner.uid, None),
            Self::Within { owner, .. } => (1, owner.uid, None),
            Self::Flows(flow) => (2, flow.source.uid, Some(flow.target.uid)),
            Self::OpenInput(owner) => (3, owner.uid, None),
            Self::InputProxy { source, proxy } => (4, source.uid, Some(proxy.uid)),
            Self::TraitEffect { owner, .. } => (5, owner.uid, None),
            Self::Defined {
                owner,
                of_causes: false,
            } => (6, owner.uid, None),
            Self::Defined {
                owner,
                of_causes: true,
            } => (7, owner.uid, None),
            Self::Catchable { .. } => (8, CapabilityVarId(0), None),
        }
    }

    pub(crate) fn cmp_for_scheme(&self, other: &Self) -> Cmp {
        self.key()
            .cmp(&other.key())
            .then_with(|| match (self, other) {
                (
                    Self::Catchable {
                        input: a,
                        catch: ac,
                    },
                    Self::Catchable {
                        input: b,
                        catch: bc,
                    },
                ) => cmp_capabilities_scheme(a, b).then_with(|| {
                    crate::ccl::ty::cmp_type_lists_for_term(ac.clauses(), bc.clauses())
                }),
                (Self::Contains { value: a, .. }, Self::Contains { value: b, .. }) => {
                    cmp_capability_scheme(&a.item, &b.item)
                }
                (Self::Within { upper: a, .. }, Self::Within { upper: b, .. }) => {
                    a.cmp_for_scheme(b)
                }
                (Self::Flows(a), Self::Flows(b)) => a.filter.cmp_for_scheme(&b.filter),
                (
                    Self::TraitEffect {
                        premise: a,
                        assoc: aa,
                        ..
                    },
                    Self::TraitEffect {
                        premise: b,
                        assoc: ba,
                        ..
                    },
                ) => (a, aa).cmp(&(b, ba)),
                _ => Cmp::Equal,
            })
    }
}
impl PartialEq for CapabilityPremise {
    fn eq(&self, other: &Self) -> bool {
        self.cmp_for_scheme(other).is_eq()
    }
}
impl Eq for CapabilityPremise {}
impl Hash for CapabilityPremise {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

impl CapabilityScheme {
    pub(crate) fn cmp_for_term(&self, other: &Self) -> Cmp {
        self.parameters
            .iter()
            .map(|k| k.uid)
            .cmp(other.parameters.iter().map(|k| k.uid))
            .then_with(|| {
                cmp_sequence(
                    &self.premises,
                    &other.premises,
                    CapabilityPremise::cmp_for_scheme,
                )
            })
            .then_with(|| cmp_sequence(&self.orderings, &other.orderings, cmp_requirement_scheme))
    }
}
impl PartialEq for CapabilityScheme {
    fn eq(&self, other: &Self) -> bool {
        self.cmp_for_term(other).is_eq()
    }
}
impl Eq for CapabilityScheme {}
impl Hash for CapabilityScheme {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.parameters.hash(state);
        self.premises.hash(state);
        // The proof identity is necessary for equality, its operands determine
        // equality within that identity.
        for r in &self.orderings {
            r.hash(state);
        }
    }
}

impl CapabilityScheme {
    /// A scheme leaving its run can still name a variable from a monomorphic
    /// enclosing scope. Retain the captured set and every relation to it.
    pub(crate) fn settle_captured_endpoints(&mut self, solver: &mut Solver) -> bool {
        let mut captured = BTreeMap::new();
        for premise in &mut self.premises {
            premise.visit_endpoints_mut(|endpoint| {
                if !endpoint.is_quantified() {
                    let (_, formal) = captured.entry(endpoint.uid).or_insert_with(|| {
                        let formal = CapabilityVar::declare(
                            endpoint.level(solver),
                            endpoint.telescope.clone(),
                            Default::default(),
                        );
                        (Rc::clone(endpoint), formal)
                    });
                    *endpoint = Rc::clone(formal);
                }
            });
        }
        let changed = !captured.is_empty();
        for (_, (live, formal)) in captured {
            let set = live.resolved_set(solver);
            self.premises
                .extend(set.items().map(|item| CapabilityPremise::Contains {
                    owner: Rc::clone(&formal),
                    value: LocatedCapability { item, at: None },
                }));
            self.premises.push(CapabilityPremise::Within {
                owner: Rc::clone(&formal),
                upper: Upper {
                    allowed: Capabilities::known(set),
                    of_requires: true,
                    of_causes: true,
                    forbidden: Default::default(),
                    blame: Blame::Signature(None),
                },
            });
            self.parameters.push(formal);
        }
        changed
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.parameters.is_empty() && self.premises.is_empty() && self.orderings.is_empty()
    }

    pub(crate) fn reads_function_argument(&self) -> bool {
        self.premises.iter().any(|p| {
            matches!(p,
            CapabilityPremise::Catchable { input, .. } if input.known_set()
                .is_some_and(|set| set.any_key(|name| name.pi_bound_index() == Some(0))))
        })
    }

    pub(crate) fn has_native_premises(&self) -> bool {
        !self.parameters.is_empty()
            || !self.orderings.is_empty()
            || self.premises.iter().any(|p| match p {
                CapabilityPremise::Catchable { input, .. } => {
                    CapabilityPremise::catchable_parameter(input).is_none()
                }
                _ => true,
            })
    }

    // Install all subset checks and generating premises for this instance.
    pub(crate) fn emit(
        self,
        solver: &mut Solver,
        at: NodeId,
    ) -> Vec<(Rc<CapabilityVar>, usize, crate::ccl::ty::TypeParamId)> {
        assert!(
            self.parameters.is_empty(),
            "instantiate the capability declarations before emitting their premises"
        );
        let mut checked = Vec::new();
        for p in &self.premises {
            if let CapabilityPremise::Within { owner, upper } = p {
                owner.bound_above(solver, upper.clone());
                owner.note_use(solver, at);
                if upper.of_causes {
                    checked.push(Rc::clone(owner));
                }
            }
        }
        for p in &self.premises {
            if let CapabilityPremise::OpenInput(owner) = p {
                owner.set_open_input(solver, true);
            }
        }
        for p in &self.premises {
            if let CapabilityPremise::InputProxy { source, proxy } = p {
                source.link_input_proxy(solver, proxy);
            }
        }
        for r in self.orderings {
            r.record(solver);
        }
        let mut effects = Vec::new();
        let mut definitions = Vec::new();
        for p in self.premises {
            match p {
                CapabilityPremise::Catchable { input, mut catch } => {
                    let var = input.provided_var().expect("a catch bound is instantiated");
                    Rc::make_mut(&mut catch).node = at;
                    var.require_catchable(solver, catch);
                }
                CapabilityPremise::Contains { owner, value } => owner.record(solver, value),
                CapabilityPremise::Flows(flow) => {
                    flow.target.flows_from(solver, &flow.source, flow.filter)
                }
                CapabilityPremise::TraitEffect {
                    owner,
                    premise,
                    assoc,
                } => effects.push((owner, premise, assoc)),
                CapabilityPremise::Defined { owner, of_causes } => {
                    definitions.push((owner, of_causes))
                }
                CapabilityPremise::Within { .. }
                | CapabilityPremise::OpenInput(_)
                | CapabilityPremise::InputProxy { .. } => {}
            }
        }
        for (owner, of_causes) in definitions {
            owner.define_direction(solver, of_causes);
        }
        for owner in checked {
            owner.constrain_definite_raises(solver);
        }
        effects
    }

    pub(crate) fn map_types(&self, f: impl FnMut(&crate::ccl::Type) -> crate::ccl::Type) -> Self {
        crate::ccl::infer::solver::held::map_type_payloads(self, f)
    }

    pub(crate) fn catch_types(&self) -> impl Iterator<Item = &crate::ccl::Type> {
        self.premises.iter().flat_map(|premise| match premise {
            CapabilityPremise::Catchable { catch, .. } => catch.clauses(),
            _ => &[],
        })
    }

    pub(crate) fn catch_types_mut(&mut self) -> impl Iterator<Item = &mut crate::ccl::Type> {
        self.premises.iter_mut().flat_map(|premise| match premise {
            CapabilityPremise::Catchable { catch, .. } => {
                Rc::make_mut(catch).clauses.as_mut_slice()
            }
            _ => &mut [],
        })
    }

    pub(crate) fn walk_metadata(&self, v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor) {
        self.walk_parts(v, false);
    }

    fn walk_parts(
        &self,
        v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor,
        include_catch_types: bool,
    ) {
        use crate::ccl::infer::solver::held::Held;
        for parameter in &self.parameters {
            v.held(Held::Capability(Rc::clone(parameter)));
        }
        for p in &self.premises {
            match p {
                CapabilityPremise::Catchable { input, .. } if !include_catch_types => {
                    input.walk_held(v);
                }
                _ => p.walk_held(v),
            }
        }
        for r in &self.orderings {
            r.walk_held(v);
        }
    }

    pub(crate) fn rewrite_metadata(
        &mut self,
        m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter,
    ) -> bool {
        self.rewrite_parts(m, false)
    }

    fn rewrite_parts(
        &mut self,
        m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter,
        include_catch_types: bool,
    ) -> bool {
        let mut changed = false;
        for parameter in &mut self.parameters {
            changed |= rewrite_capability_identity(parameter, m);
        }
        for p in &mut self.premises {
            changed |= match p {
                CapabilityPremise::Catchable { input, .. } if !include_catch_types => {
                    input.rewrite_held(m)
                }
                _ => p.rewrite_held(m),
            };
        }
        for r in &mut self.orderings {
            changed |= r.rewrite_held(m);
        }
        changed
    }
}

impl CapabilityPremise {
    fn visit_endpoints_mut(&mut self, mut visit: impl FnMut(&mut Rc<CapabilityVar>)) {
        match self {
            Self::Catchable { .. } => {}
            Self::Contains { owner, .. }
            | Self::Within { owner, .. }
            | Self::OpenInput(owner)
            | Self::Defined { owner, .. }
            | Self::TraitEffect { owner, .. } => visit(owner),
            Self::Flows(flow) => {
                visit(&mut flow.source);
                visit(&mut flow.target);
            }
            Self::InputProxy { source, proxy } => {
                visit(source);
                visit(proxy);
            }
        }
    }
}

impl HoldsSolverState for CapabilityScheme {
    fn walk_held(&self, v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor) {
        self.walk_parts(v, true);
    }

    fn rewrite_held(&mut self, m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter) -> bool {
        self.rewrite_parts(m, true)
    }
}

fn rewrite_capability_identity(
    v: &mut Rc<CapabilityVar>,
    m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter,
) -> bool {
    if let Some(replaced) = m.capability_variable(v)
        && !Rc::ptr_eq(v, &replaced)
    {
        *v = replaced;
        true
    } else {
        false
    }
}

impl HoldsSolverState for CapabilityPremise {
    fn walk_held(&self, v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor) {
        use crate::ccl::infer::solver::held::Held;
        let mut var = |k: &Rc<CapabilityVar>| v.held(Held::Capability(Rc::clone(k)));
        match self {
            Self::Catchable { input, catch } => {
                input.walk_held(v);
                for ty in catch.clauses() {
                    ty.walk_held(v);
                }
            }
            Self::Contains { owner, value } => {
                var(owner);
                value.item.walk_held(v);
            }
            Self::Within { owner, upper } => {
                var(owner);
                upper.walk_held(v);
            }
            Self::Flows(flow) => flow.walk_held(v),
            Self::OpenInput(owner) | Self::Defined { owner, .. } => var(owner),
            Self::TraitEffect { owner, premise, .. } => {
                var(owner);
                v.trait_premise(*premise);
            }
            Self::InputProxy { source, proxy } => {
                var(source);
                var(proxy);
            }
        }
    }
    fn rewrite_held(&mut self, m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter) -> bool {
        match self {
            Self::Catchable { input, catch } => {
                let mut clauses = catch.clauses.clone();
                let mut changed = false;
                for ty in &mut clauses {
                    changed |= ty.rewrite_held(m);
                }
                if changed {
                    *catch = Rc::new(catch.instantiated(clauses));
                }
                input.rewrite_held(m) | changed
            }
            Self::Contains { owner, value } => {
                rewrite_capability_identity(owner, m)
                    | m.capability_fact(&mut value.item)
                    | value.item.rewrite_held(m)
            }
            Self::Within { owner, upper } => {
                rewrite_capability_identity(owner, m) | upper.rewrite_held(m)
            }
            Self::Flows(flow) => flow.rewrite_held(m),
            Self::OpenInput(owner)
            | Self::Defined { owner, .. }
            | Self::TraitEffect { owner, .. } => rewrite_capability_identity(owner, m),
            Self::InputProxy { source, proxy } => {
                rewrite_capability_identity(source, m) | rewrite_capability_identity(proxy, m)
            }
        }
    }
}

impl HoldsSolverState for Upper {
    fn walk_held(&self, v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor) {
        self.allowed.walk_held(v);
        for effect in &self.forbidden {
            if let Effect::Raise(r) = effect {
                r.ty.walk_held(v);
            }
        }
    }
    fn rewrite_held(&mut self, m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter) -> bool {
        let mut changed = self.allowed.rewrite_held(m);
        self.forbidden = std::mem::take(&mut self.forbidden)
            .into_iter()
            .map(|mut e| {
                if let Effect::Raise(r) = &mut e {
                    changed |= r.ty.rewrite_held(m);
                }
                e
            })
            .collect();
        changed
    }
}

impl HoldsSolverState for Filter {
    fn walk_held(&self, v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor) {
        Filter::walk_held(self, v);
    }
    fn rewrite_held(&mut self, m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter) -> bool {
        let mut changed = false;
        if let Some(kind) = &mut self.when_data
            && let Some(replaced) = m.fun_kind_variable(kind)
            && !Rc::ptr_eq(kind, &replaced)
        {
            *kind = replaced;
            changed = true;
        }
        self.discharges = std::mem::take(&mut self.discharges)
            .into_iter()
            .map(|mut r| {
                changed |= r.rewrite_held(m);
                r
            })
            .collect();
        changed |= self.stated.rewrite_held(m);
        changed |= self.except.rewrite_held(m);
        if let Some(catch) = &mut self.catches {
            let mut clauses = catch.clauses.clone();
            let mut replaced = false;
            for ty in &mut clauses {
                replaced |= ty.rewrite_held(m);
            }
            if replaced {
                *catch = Rc::new(catch.instantiated(clauses));
                changed = true;
            }
        }
        changed
    }
}

/// The exceptions one `try` catches (`docs/chl-spec.md`, "Exceptions"): each whose type is a
/// subtype of a type one of its clauses catches ([`sent`]).
///
/// It is decided by type rather than by capability, so an exception that reaches the `try` through
/// a function an instance of its definition is passed is decided as one raised in its body
/// is. The types resolve as emission constrains them, and an exception whose type does not
/// resolve yet passes; [`capability_types_settled`] marks the point after which every one does.
#[derive(Clone, Debug)]
pub struct Catch {
    /// The `try`.
    pub(crate) node: NodeId,
    clauses: Vec<crate::ccl::Type>,
    exclusions: Vec<NodeId>,
}

impl PartialEq for Catch {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self, other)
    }
}

impl Eq for Catch {}

/// Invalidate capability resolutions computed before type inference settled. Type-dependent
/// filters can now discharge transaction requirements and catch exceptions their types match.
pub fn capability_types_settled(solver: &mut Solver) {
    solver.capability_run_mut().settled = true;
}

impl Catch {
    /// The catch of the `try` at `node`, whose clauses catch `clauses`.
    pub fn new(node: NodeId, clauses: Vec<crate::ccl::Type>) -> Self {
        Catch {
            node,
            exclusions: clauses.iter().map(|_| NodeId::fresh()).collect(),
            clauses,
        }
    }

    /// This catch at a use of the definition holding its `try`, its clauses' types `clauses`
    /// instantiated as the use's copy of the definition instantiates its types.
    pub fn instantiated(&self, clauses: Vec<crate::ccl::Type>) -> Self {
        Catch {
            node: self.node,
            clauses,
            exclusions: self.exclusions.clone(),
        }
    }

    /// The types the clauses catch.
    pub fn clauses(&self) -> &[crate::ccl::Type] {
        &self.clauses
    }

    pub(crate) fn excluded_raises(&self) -> impl Iterator<Item = Capability> + '_ {
        self.exclusions
            .iter()
            .copied()
            .zip(self.clauses.iter().cloned())
            .map(|(site, ty)| Capability::Causes(Effect::Raise(Raised::at(site, ty))))
    }

    /// The clause types at this use, after substitution and the constraints on its arguments.
    pub(crate) fn resolved_clauses(&self, vars: &mut dyn Vars) -> Vec<crate::ccl::Type> {
        self.clauses
            .iter()
            .map(|c| {
                vars.solving(|solver| crate::ccl::infer::solve::resolve_var_type(solver, c))
                    .unwrap_or_else(|_| c.clone())
            })
            .collect()
    }

    /// Whether `raised`'s type is one a clause takes, whole or, in error, in part. One whose
    /// type may still resolve passes ([`Raised::decided_type`]).
    fn catches(&self, vars: &mut dyn Vars, raised: &Raised) -> bool {
        let clauses = self.resolved_clauses(vars);
        raised
            .decided_type(vars)
            .is_some_and(|ty| sent(vars, &clauses, &ty) != Sent::On)
    }
}

/// Where a `try` sends an exception of one type (`docs/chl-spec.md`, "Exceptions").
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Sent {
    /// To the clause at this index, which covers the type.
    To(usize),
    /// On to the `try` around this one: every clause excludes the type.
    On,
    /// The clause at this index is the first not to exclude the type, and does not cover it:
    /// an error ([`partly_caught`]). The exception counts as caught there, so nothing reports
    /// it again outside the `try`.
    Partly(usize),
}

/// Where a `try` whose clauses catch `clauses` sends an exception of type `raised`: to the
/// first clause that does not exclude it, which must cover it.
pub(crate) fn sent(
    vars: &mut dyn Vars,
    clauses: &[crate::ccl::Type],
    raised: &crate::ccl::Type,
) -> Sent {
    match clauses.iter().position(|c| !excludes(vars, raised, c)) {
        None => Sent::On,
        Some(i) if covers(vars, raised, &clauses[i]) => Sent::To(i),
        Some(i) => Sent::Partly(i),
    }
}

/// A `try` clause taking part of an exception's type ([`Sent::Partly`]).
#[derive(Debug, Clone)]
pub struct PartlyCaught {
    /// The `try`.
    pub node: NodeId,
    /// The type the clause catches.
    pub clause: crate::ccl::Type,
    /// The exception's type.
    pub raised: crate::ccl::Type,
    pub at_bound: bool,
}

/// An edge out of a `try` body, with the variable collecting the body's capabilities.
type TryEdge = (Rc<Catch>, Rc<CapabilityVar>);

/// What a run records about capabilities beyond each variable's own state.
#[derive(Default)]
pub(crate) struct CapabilityRun {
    /// The ordering requirements recorded ([`Requirement::record`]).
    order_requirements: Vec<Requirement>,
    order_by_id: HashMap<u32, usize>,
    /// Each capability variable given an upper bound, checked once emission is complete
    /// ([`exceeded_uppers`]).
    bounded: Vec<Rc<CapabilityVar>>,
    /// Each edge out of a `try` body: a definition's own, and each use's copy.
    try_edges: Vec<TryEdge>,
    catch_assumptions: Vec<(ClauseParam, Rc<Catch>)>,
    /// Whether the capability operand types are settled ([`capability_types_settled`]).
    settled: bool,
    /// Each relation of a capability's type operands that failed ([`FailedRelation`]).
    failed_relations: Vec<FailedRelation>,
}

impl CapabilityRun {
    pub(crate) fn assume_catchable(&mut self, input: ClauseParam, catch: Rc<Catch>) {
        self.catch_assumptions.push((input, catch));
    }

    pub(crate) fn has_catches(&self) -> bool {
        !self.try_edges.is_empty()
    }
}

pub(crate) fn assumes_catchable(
    solver: &mut Solver,
    input: &ClauseParam,
    clauses: &[crate::ccl::Type],
) -> bool {
    let checks = solver.capability_run().catch_assumptions.clone();
    checks.iter().any(|(allowed, check)| {
        allowed.includes(solver, input)
            && crate::ccl::ty::cmp_type_lists_for_term(&check.resolved_clauses(solver), clauses)
                .is_eq()
    })
}

/// The capability records that precede one constraint-emission walk.
#[derive(Clone, Copy, Default)]
pub(crate) struct CapabilityCheckpoint {
    order_requirements: usize,
    bounded: usize,
    try_edges: usize,
}

impl CapabilityCheckpoint {
    pub(crate) fn of(solver: &Solver) -> Self {
        let run = solver.capability_run();
        Self {
            order_requirements: run.order_requirements.len(),
            bounded: run.bounded.len(),
            try_edges: run.try_edges.len(),
        }
    }
}

/// Each `try` clause of the run taking part of the type of an exception its body
/// raises, not answered before. Read once the exceptions' types are settled.
pub(crate) fn partly_caught(solver: &mut Solver, from: CapabilityCheckpoint) -> Vec<PartlyCaught> {
    let edges = solver.capability_run().try_edges[from.try_edges..].to_vec();
    let mut out = Vec::new();
    for (catch, body) in edges {
        let clauses = catch.resolved_clauses(solver);
        let at_bound = body.has_catch_bound(solver, &catch);
        for capability in body.resolved(solver) {
            let Capability::Causes(Effect::Raise(raised)) = &capability.item else {
                continue;
            };
            let Some(ty) = raised.decided_type(solver) else {
                continue;
            };
            let Sent::Partly(i) = sent(solver, &clauses, &ty) else {
                continue;
            };
            let clause = clauses[i].clone();
            let key = (catch.node, clause.to_string(), ty.to_string());
            if solver.partly_reported.insert(key) {
                out.push(PartlyCaught {
                    node: catch.node,
                    clause,
                    raised: ty,
                    at_bound,
                });
            }
        }
    }
    out
}

pub(crate) fn unbounded_catch_inputs(
    solver: &mut Solver,
    from: CapabilityCheckpoint,
) -> Vec<(NodeId, crate::ccl::Type, String, bool)> {
    let edges = solver.capability_run().try_edges[from.try_edges..].to_vec();
    edges
        .into_iter()
        .filter_map(|(catch, body)| {
            if !body.has_catch_bound(solver, &catch) {
                return None;
            }
            let clauses = catch.resolved_clauses(solver);
            body.resolved(solver).into_iter().find_map(|capability| {
                let variable = match &capability.item {
                    Capability::Every(top) if top.raises_anything(solver) => false,
                    Capability::Param(p)
                        if p.raises_anything(solver) && !assumes_catchable(solver, p, &clauses) =>
                    {
                        true
                    }
                    _ => return None,
                };
                Some((
                    catch.node,
                    clauses[0].clone(),
                    capability.item.rendered(solver),
                    variable,
                ))
            })
        })
        .collect()
}

impl Filter {
    /// Whether the edge holds: its kind, if it waits on one, resolved to data.
    pub fn holds(&self, vars: &mut dyn Vars) -> bool {
        self.when_data
            .as_ref()
            .is_none_or(|kind| kind.resolved_in(vars).is_data())
    }

    /// `capability` as it leaves this edge, or `None` where the edge stops it. A top passes less
    /// what the edge discharges, as its items would (`docs/chl-spec.md`, "Discharging
    /// requirements and effects"), and a top or a clause variable less what its `except` takes.
    /// Restate keys across the edge before checking which names survive in the target.
    pub fn pass(
        &self,
        vars: &mut dyn Vars,
        capability: &LocatedCapability,
        key_scope: &Telescope,
    ) -> Option<LocatedCapability> {
        let mut passed = self.pass_unmapped(vars, capability)?;
        if self.keys.is_some() {
            passed.item = passed.item.map_key_terms(&|key| self.key_at_target(key));
        }
        passed.item = passed
            .item
            .within_key_scope(&|name| key_scope.contains(name));
        Some(passed)
    }

    pub(crate) fn key_at_target(&self, key: &EvaluatedKey) -> Option<EvaluatedKey> {
        match &self.keys {
            Some(keys) => keys.restate(key),
            None => Some(key.clone()),
        }
    }

    /// Restate a bound on the receiving side of this edge in the source's key scope.
    /// Only a representable bound whose forward image is admitted by the original bound
    /// is retained. A disappearing key must not turn an exact bound into a wildcard or
    /// enlarge a top by losing an exclusion.
    fn bound_in(
        &self,
        vars: &mut dyn Vars,
        bound: &CapabilitySet,
        source: &CapabilityVar,
        target: &CapabilityVar,
    ) -> CapabilitySet {
        let mut set = if self.keys.is_none() && !bound.any_key(|_| true) {
            bound.clone()
        } else {
            let expressible = |key: &EvaluatedKey| match key {
                EvaluatedKey::Value(name) => source.binds_key(name),
                EvaluatedKey::Literal(_) => true,
            };
            // Every source key the edge restates to a bound's key states that bound: a callback
            // keyed by any of them lands in it. The key itself too, where it is expressible and
            // the edge keeps it. An item with several keys takes each key's alternatives side
            // by side, one after another, so each alternative is stated at least once.
            let alternatives = |key: &EvaluatedKey| {
                let mut from = self
                    .keys
                    .as_ref()
                    .map(|keys| keys.preimages(key, expressible))
                    .unwrap_or_default();
                if expressible(key)
                    && self.key_at_target(key).as_ref() == Some(key)
                    && !from.contains(key)
                {
                    from.push(key.clone());
                }
                from
            };
            let rounds = bound
                .item_refs()
                .flat_map(CapabilityRef::keys)
                .map(|key| alternatives(key).len())
                .max()
                .unwrap_or(1)
                .max(1);
            let mut restated: Option<CapabilitySet> = None;
            for round in 0..rounds {
                let inverse = |key: &EvaluatedKey| {
                    let from = alternatives(key);
                    (!from.is_empty()).then(|| from[round % from.len()].clone())
                };
                let one = Capabilities::known(bound.clone())
                    .restate_key_terms(&inverse)
                    .set();
                match &mut restated {
                    None => restated = Some(one),
                    Some(all) => {
                        all.requires.extend(one.requires);
                        all.causes.extend(one.causes);
                        all.params.extend(one.params);
                        all.tops.extend(one.tops);
                    }
                }
            }
            let restated = restated.expect("a bound is restated at least once");
            let mut admitted = |item: Capability| {
                let image = item
                    .map_key_terms(&|key| self.key_at_target(key))
                    .within_key_scope(&|name| target.binds_key(name));
                bound.states(vars, &image)
            };
            let mut set = restated;
            set.requires
                .retain(|r| admitted(Capability::Requires(r.clone())));
            set.causes
                .retain(|e| admitted(Capability::Causes(e.clone())));
            set.params
                .retain(|p| admitted(Capability::Param(p.clone())));
            set.tops
                .retain(|top| admitted(Capability::Every(top.clone())));
            set
        };
        set.requires.extend(self.discharges.iter().cloned());
        set
    }

    #[expect(
        clippy::mutable_key_type,
        reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
                  and a trait hashes and orders by its module path and name"
    )]
    fn pass_unmapped(
        &self,
        vars: &mut dyn Vars,
        capability: &LocatedCapability,
    ) -> Option<LocatedCapability> {
        if !self.admits(vars, capability) {
            return None;
        }
        if let Capability::Param(p) = &capability.item {
            if self.except.is_empty() && self.discharges.is_empty() && self.catches.is_none() {
                return Some(capability.clone());
            }
            let caught = self
                .catches
                .as_ref()
                .into_iter()
                .flat_map(|catch| catch.excluded_raises());
            let except = pruned(
                vars,
                p.except
                    .iter()
                    .cloned()
                    .chain(self.exclusions(p.of_causes))
                    .chain(caught),
            );
            return Some(LocatedCapability {
                item: Capability::Param(ClauseParam {
                    except,
                    ..p.clone()
                }),
                ..capability.clone()
            });
        }
        let Capability::Every(every) = &capability.item else {
            return Some(capability.clone());
        };
        let discharged = self.discharges.iter().map(taken_from_tops);
        let passed = every.less(vars, discharged.chain(self.except.iter().cloned()));
        (!passed.is_taken(vars)).then(|| LocatedCapability {
            item: Capability::Every(passed),
            ..capability.clone()
        })
    }

    /// Whether `capability` passes this edge.
    pub fn admits(&self, vars: &mut dyn Vars, capability: &LocatedCapability) -> bool {
        if self
            .of_causes
            .is_some_and(|direction| direction != capability.item.of_causes())
        {
            return false;
        }
        // A context supplies one item of a trait over types, so a requirement of the trait
        // crossing the edge is related to what the edge supplies ([`Step::relate_discharged`]).
        // The edge discharges one the relation decided: one that what it supplies implies, and
        // one whose relation failed, which that failure reports. One crossing held behind a
        // deferred step was not related, so it passes and is reported where it is unsupplied.
        if let Capability::Requires(r) = &capability.item
            && self.discharges.iter().any(|provided| {
                r.implied_by(vars, provided)
                    || (supplied_once(&capability.item)
                        && same_head(&capability.item, &Capability::Requires(provided.clone()))
                        && vars.solving(|solver| {
                            failed_against(solver, &capability.item, Blame::Supply(self.at))
                        }))
            })
        {
            return false;
        }
        // What a stated item holds is the position's own, whichever site it came from.
        if taken_away(vars, &capability.item, &self.stated)
            || matches!(&capability.item, Capability::Requires(r)
                if self.stated.iter().any(|s| matches!(s, Capability::Requires(s) if r.implied_by(vars, s))))
        {
            return false;
        }
        if taken_away(vars, &capability.item, &self.except) {
            return false;
        }
        if let (Capability::Causes(Effect::Raise(raised)), Some(catch)) =
            (&capability.item, &self.catches)
            && catch.catches(vars, raised)
        {
            return false;
        }
        true
    }

    pub(super) fn exclusions(&self, of_causes: bool) -> impl Iterator<Item = Capability> + '_ {
        self.discharges
            .iter()
            .filter(move |_| !of_causes)
            .cloned()
            .map(Capability::Requires)
            .chain(
                self.except
                    .iter()
                    .filter(move |item| item.of_causes() == of_causes)
                    .cloned(),
            )
    }
}

/// Stable identity of a [`CapabilityVar`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct CapabilityVarId(pub(crate) u32);

static CAPABILITY_VAR_COUNTER: AtomicU32 = AtomicU32::new(0);

/// The id the next capability variable minted will take: every one already minted has a smaller
/// one.
#[cfg(debug_assertions)]
pub(crate) fn next_capability_var_id() -> CapabilityVarId {
    CapabilityVarId(CAPABILITY_VAR_COUNTER.load(Ordering::Relaxed))
}
/// The capabilities of a function type that inference has not finished collecting: the capabilities
/// recorded on it, and the variables whose capabilities flow into it through a [`Filter`].
///
/// A function body's variable is its type's capabilities, and a call's is the capabilities the call
/// site expects of its callee. The handle weakly caches its representation as a [`Capabilities`]
/// value. Its facts are a [`CapabilityState`] in the [`Solver`] that minted it.
pub type CapabilityVar = SolverVar<Capabilities>;

impl Solved for Capabilities {
    type Id = CapabilityVarId;
    /// All live capability values naming this variable share one representation.
    type Fixed = RefCell<Weak<Repr>>;
    fn next_id() -> CapabilityVarId {
        CapabilityVarId(CAPABILITY_VAR_COUNTER.fetch_add(1, Ordering::Relaxed))
    }
    fn key(id: CapabilityVarId) -> u32 {
        id.0
    }
    fn fmt_var(id: CapabilityVarId, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ε{}", id.0)
    }
}

/// What a run has recorded on a [`CapabilityVar`].
#[derive(Default)]
pub(crate) struct CapabilityState {
    own: BTreeSet<LocatedCapability>,
    /// Direct generating judgments, shared between their two incident variables.
    generators: Vec<Rc<CapabilityFlow>>,
    /// The shallower variables flowing into this one, each with the steps between: read where
    /// this one is resolved ([`relate`]).
    incoming: Vec<(Rc<CapabilityVar>, Chain)>,
    /// The variables this one flows into that stand at its level or shallower, each with the
    /// steps between: what this one holds is pushed there as it arrives ([`relate`]).
    out: Vec<(Rc<CapabilityVar>, Chain)>,
    /// What the variables flowing into this one pushed ([`Pushed`]). An open input
    /// retains only its weakest alternative tests. The empty slots were subsumed.
    pushed: Vec<Option<Pushed>>,
    /// The positions in `pushed` of the entries under each [`Pushed::bucket`].
    pushed_buckets: HashMap<u64, Vec<usize>>,
    /// Each variable with an edge stored on it into this one, which pushes along it ([`relate`]).
    /// This variable stores no edge from it, so [`CapabilityVar::reaching`] walks back over these.
    pushed_from: BTreeMap<CapabilityVarId, Rc<CapabilityVar>>,
    /// [`CapabilityVar::resolved`]'s answer, at the revision it was computed at
    /// ([`Solver::capability_revision`]).
    resolved_at: crate::ccl::infer::solver::state::Stamped<
        crate::ccl::infer::solver::state::CapabilityRevision,
        BTreeSet<LocatedCapability>,
    >,
    /// The sets this variable may not exceed, checked once emission is complete
    /// ([`exceeded_uppers`]).
    uppers: Vec<Upper>,
    /// The bounds of the deeper variables reading this one, extruded at this variable's level:
    /// what arrives here is related to them, and each of those variables checks its own
    /// ([`CapabilityVar::carry_bound`]).
    carried: Vec<Upper>,
    /// The items a context supplies once that the deeper variables reading this one hold,
    /// extruded at this variable's level: what arrives here agrees with them
    /// ([`CapabilityVar::carry_agreed`]).
    agreed: Vec<LocatedCapability>,
    catch_bounds: Vec<Rc<Catch>>,
    /// Variables whose upper check names this variable as its allowed set.
    upper_dependents: Vec<Rc<CapabilityVar>>,
    /// Directions defined by their generating contributions, rather than supplied by a use.
    defined: (bool, bool),
    /// Where the written function type this variable stands for is written, when a clause
    /// of it ends in `_`, which a bounded clause it reaches then bounds
    /// ([`CapabilityVar::bound_holes_reaching`]).
    hole: Option<CapabilityHole>,
    /// An effect input supplied at a use. Empty lower bounds do not establish purity.
    open_input: bool,
    /// Negative proxies read the same input declaration as the original.
    input_proxies: Vec<Rc<CapabilityVar>>,
    trait_effects: Vec<(
        Rc<crate::ccl::infer::solver::traits::TraitObligation>,
        crate::ccl::ty::TypeParamId,
    )>,
}

#[derive(Clone)]
struct CapabilityHole {
    at: chl_parser::ast::Span,
    accepted: Rc<CapabilityVar>,
    open_requires: bool,
    open_causes: bool,
}

impl CapabilityState {
    /// Whether the recorded evidence already covers `entry` ([`Pushed::covers`]).
    fn holds_pushed(&self, entry: &Pushed) -> bool {
        self.pushed_buckets
            .get(&entry.bucket())
            .is_some_and(|positions| {
                positions
                    .iter()
                    .any(|&i| self.pushed[i].as_ref().unwrap().covers(entry))
            })
    }

    /// Record new evidence unless the recorded evidence already covers it
    /// ([`Self::holds_pushed`]); whether it was recorded. For an open input, a weaker
    /// conjunction also replaces any stronger alternatives.
    fn record_pushed(&mut self, entry: Pushed) -> bool {
        if self.holds_pushed(&entry) {
            return false;
        }
        let positions = self.pushed_buckets.entry(entry.bucket()).or_default();
        let pushed = &mut self.pushed;
        let mut reuse = None;
        if matches!(&entry, Pushed::Open(_, Some(_))) {
            positions.retain(|&i| {
                if !entry.covers(pushed[i].as_ref().unwrap()) {
                    return true;
                }
                pushed[i] = None;
                if reuse.is_none() {
                    reuse = Some(i);
                    true
                } else {
                    false
                }
            });
        }
        if let Some(i) = reuse {
            pushed[i] = Some(entry);
        } else {
            positions.push(pushed.len());
            pushed.push(Some(entry));
        }
        true
    }
}

/// One edge a pushed capability crossed: the variable it left and the edge's filter.
/// Filters are decided with the appropriate facts, independently of subset checks.
#[derive(Debug, Clone)]
pub(crate) struct Step {
    source: Rc<CapabilityVar>,
    filter: Filter,
    key_scope: Telescope,
}

impl PartialEq for Step {
    fn eq(&self, other: &Self) -> bool {
        self.source == other.source
            && self.filter == other.filter
            && self.key_scope.iter().eq(other.key_scope.iter())
    }
}

/// The steps between two variables, the first leaving the variable a capability starts at.
pub(crate) type Chain = Rc<[Step]>;

/// What a variable holds, pushed from a variable flowing into it, or its own: its capabilities,
/// and what the checks reading the variables upstream ask of them.
///
/// Each decision a step makes is made as the step is crossed, so what is pushed forgets the path it
/// took. Only the decisions that wait on a fact still open ride along, as the steps making them
/// ([`Guard`]), and are made where the capability is read: whether an edge waiting on a kind holds,
/// and whether a step admits an exception whose type, or a requirement whose answer, is still open.
/// For an individual capability these steps keep or drop the item. For a top or clause
/// parameter, a step can subtract capabilities. Once a decision on either is deferred, each
/// remaining step that subtracts is held in order behind it, and so is each step after it that
/// checks what was subtracted, so that it reads the preceding step's result
/// ([`Step::transforms`], [`Step::order_free`]).
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Pushed {
    Item(LocatedCapability, Guard),
    /// An open input ([`CapabilityVar::open_input`]), read for whether anything flows into it yet,
    /// with the steps an ordering input still waits on; `None` once a step carries no effects.
    Open(Rc<CapabilityVar>, Option<Guard>),
    /// A variable written as a clause ending in `_` ([`CapabilityVar::mark_hole`]), with what the
    /// edges crossed discharge.
    Hole(Rc<CapabilityVar>, BTreeSet<Requirement>),
}

/// A deferred test conjunction or an ordered composition of capability transformations.
#[derive(Debug, Clone)]
pub(crate) enum Guard {
    /// Each test keeps or rejects the original capability; their order does not matter.
    Tests(Chain),
    /// Each step reads the capability left by its predecessor.
    Transformations(Chain),
}

impl Guard {
    fn tests() -> Self {
        Self::Tests(Rc::from([]))
    }

    fn for_item(item: &Capability) -> Self {
        if can_subtract(item) || item.footprint().is_some() {
            Self::Transformations(Rc::from([]))
        } else {
            Self::tests()
        }
    }

    pub(crate) fn steps(&self) -> &Chain {
        match self {
            Self::Tests(steps) | Self::Transformations(steps) => steps,
        }
    }

    fn iter(&self) -> impl Iterator<Item = &Step> {
        self.steps().iter()
    }

    fn len(&self) -> usize {
        self.steps().len()
    }

    fn is_empty(&self) -> bool {
        self.steps().is_empty()
    }

    fn ordered(&self) -> bool {
        matches!(self, Self::Transformations(_))
    }

    /// Map each step while keeping the operation that combines them.
    pub(crate) fn with_steps(&self, steps: Chain) -> Self {
        match self {
            Self::Tests(_) => Self::Tests(steps),
            Self::Transformations(_) => Self::Transformations(steps),
        }
    }

    /// Whether every test in `a` is also present in `b`. Only test conjunctions
    /// use this comparison: a transformation reads the result of its predecessor.
    fn tests_subset(a: &Chain, b: &Chain) -> bool {
        a.len() <= b.len()
            && a.iter().all(|x| {
                b.iter()
                    .any(|y| x.source.uid == y.source.uid && x.filter == y.filter)
            })
    }

    /// A path encounters each step at most once. Duplicate steps do not add a decision.
    fn including(&self, step: &Step) -> Self {
        if self.iter().any(|g| g == step) {
            self.clone()
        } else {
            self.with_steps(self.iter().chain([step]).cloned().collect())
        }
    }
}

impl PartialEq for Guard {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Tests(a), Self::Tests(b)) => a.len() == b.len() && Self::tests_subset(a, b),
            (Self::Transformations(a), Self::Transformations(b)) => a == b,
            _ => false,
        }
    }
}

impl Pushed {
    /// Whether this is the entry `other` is, including the source location of a capability.
    fn same(&self, other: &Pushed) -> bool {
        match (self, other) {
            (Pushed::Item(a, g), Pushed::Item(b, h)) => a == b && a.at == b.at && g == h,
            (Pushed::Open(a, g), Pushed::Open(b, h)) => a.uid == b.uid && g == h,
            (Pushed::Hole(a, d), Pushed::Hole(b, e)) => a.uid == b.uid && d == e,
            _ => false,
        }
    }

    /// Whether the evidence in this entry already covers `other`. Markers of
    /// an open input describe reachability, not a transformed capability: a path
    /// with fewer tests covers every path having those tests and more.
    fn covers(&self, other: &Pushed) -> bool {
        match (self, other) {
            (Self::Open(a, Some(Guard::Tests(g))), Self::Open(b, Some(Guard::Tests(h)))) => {
                a.uid == b.uid && Guard::tests_subset(g, h)
            }
            _ => self.same(other),
        }
    }

    /// A hash of the parts of this entry that [`Self::covers`] requires to be equal.
    /// An item's guard contributes only its length; an open input's guard contributes
    /// only whether the path carries effects.
    fn bucket(&self) -> u64 {
        let mut state = std::hash::DefaultHasher::new();
        std::mem::discriminant(self).hash(&mut state);
        match self {
            Pushed::Item(c, g) => (c, c.at, g.len()).hash(&mut state),
            Pushed::Open(v, g) => (v.uid, g.is_some()).hash(&mut state),
            Pushed::Hole(v, d) => (v.uid, d.len()).hash(&mut state),
        }
        state.finish()
    }

    /// This entry as it arrives at `into` across `chain`, or `None` where a step drops it. A
    /// capability enters each variable along the way only where it is in that variable's scope
    /// ([`CapabilityVar::in_scope`]), and one entering a variable shallower than the variable it
    /// leaves is extruded at the shallower level ([`Self::extruded`]).
    fn across(&self, solver: &mut Solver, chain: &Chain, into: &CapabilityVar) -> Option<Pushed> {
        let mut entry = self.clone();
        for (i, step) in chain.iter().enumerate() {
            entry = entry.cross(solver, step)?;
            let receiver = chain.get(i + 1).map_or(into, |next| &*next.source);
            if let Pushed::Item(capability, _) = &entry
                && !receiver.in_scope(&capability.item)
            {
                return None;
            }
            let level = receiver.level(solver);
            if level < step.source.level(solver) {
                entry = entry.extruded(solver, level);
            }
        }
        Some(entry)
    }

    /// This entry as a variable at `level` holds it: a capability with each type it names
    /// extruded to `level`, as a type flowing into a variable there is
    /// (`crate::ccl::infer::solver::constrain::extrude`). A guard and a marker are kept as they
    /// are: each names the step or the variable whose state a check reads, as a guarded bound's
    /// guard is kept (`src/ccl/design/type-inference.md`, "Capabilities cross levels by push").
    fn extruded(self, solver: &mut Solver, level: Level) -> Pushed {
        match self {
            Pushed::Item(capability, guard) => {
                Pushed::Item(extruded_capability(solver, capability, level), guard)
            }
            entry => entry,
        }
    }

    /// This entry past `step`: each decision the step makes now is made, and one waiting on an
    /// open fact is added to the guard.
    fn cross(self, solver: &mut Solver, step: &Step) -> Option<Pushed> {
        match self {
            Pushed::Item(mut capability, guard) => {
                if guard.is_empty() {
                    step.relate_discharged(solver, &capability);
                }
                if step.waits(solver, &capability)
                    || (guard.ordered()
                        && !guard.is_empty()
                        && (capability.item.footprint().is_some()
                            || capability.item.any_key(|_| true)
                            || step.transforms(&capability.item)
                            || (!step.order_free()
                                && guard
                                    .iter()
                                    .any(|earlier| earlier.transforms(&capability.item)))
                            || guard.iter().any(|earlier| {
                                earlier.filter.keys.is_some()
                                    || earlier
                                        .filter
                                        .except
                                        .iter()
                                        .any(|item| item.any_key(|_| true))
                                    || earlier
                                        .filter
                                        .discharges
                                        .iter()
                                        .filter_map(Requirement::footprint)
                                        .any(|region| {
                                            region.path.iter().any(|step| step.key_name().is_some())
                                        })
                            })))
                {
                    capability.at = step.filter.at.or(capability.at);
                    return Some(Pushed::Item(capability, guard.including(step)));
                }
                let passed = step.passes(solver, &capability)?;
                Some(Pushed::Item(passed, guard))
            }
            Pushed::Open(var, guard) => {
                let guard = match guard {
                    Some(_) if step.filter.of_causes == Some(false) => None,
                    Some(g) if step.ordering_settled(solver) => Some(g),
                    Some(g) => Some(g.including(&step.ordering_test())),
                    None => None,
                };
                Some(Pushed::Open(var, guard))
            }
            Pushed::Hole(var, mut discharged) => {
                discharged.extend(step.filter.discharges.iter().cloned());
                Some(Pushed::Hole(var, discharged))
            }
        }
    }
}

impl Step {
    /// Whether this step's decision on `capability` waits on a fact still open: an edge waiting on
    /// a kind not yet settled, an exception whose type, or an ordering requirement whose answer,
    /// is still open where a bound, a catch or a stated clause decides it.
    fn waits(&self, solver: &mut Solver, capability: &LocatedCapability) -> bool {
        if self.filter.while_clause_open && self.filter.clause_open(solver, &self.source) {
            return true;
        }
        if let Some(kind) = &self.filter.when_data
            && matches!(kind.resolved_in(solver), crate::ccl::ty::KindPin::Unpinned)
        {
            return true;
        }

        let filters = self.filter.catches.is_some()
            || !self.filter.stated.is_empty()
            || !self.filter.except.is_empty();
        match &capability.item {
            // A filter reads the exception's final type: a use can add bounds after its current
            // resolution has a concrete type.
            Capability::Causes(Effect::Raise(_)) => filters,
            Capability::Requires(r) => {
                (r.ordering().is_some() && filters) || !self.filter.stated.is_empty()
            }
            _ => false,
        }
    }

    /// Relate `capability`, crossing this step with every decision on its way made, to the item
    /// of its head the step discharges, by the head's variance ([`relate_by_variance`]). A
    /// block's edge discharges the one transaction the block supplies, and a context supplies
    /// one ([`supplied_once`]), so a transaction requirement crossing it names the block's
    /// realm: `Transaction(𝐵)` constrains the requirement's realm to `𝐵`. The discharge then
    /// decides the requirement by the resolved realm ([`Requirement::implied_by`]). A relation
    /// that fails is the error reported for the requirement ([`FailedRelation`]).
    fn relate_discharged(&self, solver: &mut Solver, capability: &LocatedCapability) {
        if !supplied_once(&capability.item) {
            return;
        }
        let mut same = self
            .filter
            .discharges
            .iter()
            .map(|d| Capability::Requires(d.clone()))
            .filter(|d| same_head(&capability.item, d));
        if let Some(discharged) = same.next() {
            debug_assert!(
                same.next().is_none(),
                "a step discharges one item of a trait a context supplies once"
            );
            relate_to(
                solver,
                capability,
                &discharged,
                Blame::Supply(self.filter.at),
            );
        }
    }

    /// Whether passing this step can change `item`, a top or a clause parameter held behind a
    /// deferred step, rather than only keep or stop it: its `except` subtracts from either, what
    /// it discharges from a top, and its keys restate a top's. An item it does not change reaches
    /// the next step as it was pushed, so behind deferred steps that change nothing, every check
    /// reads the item the entry holds, and a step that does not wait is decided as it is crossed.
    fn transforms(&self, item: &Capability) -> bool {
        match item {
            Capability::Param(p) => {
                !self.filter.except.is_empty() || p.except.iter().any(|i| i.footprint().is_some())
            }
            Capability::Every(t) => {
                !self.filter.except.is_empty()
                    || !self.filter.discharges.is_empty()
                    || self.filter.keys.is_some()
                    || t.except.iter().any(|i| i.footprint().is_some())
            }
            _ => item.footprint().is_some(),
        }
    }

    /// Whether this step decides a top or a clause parameter alike wherever it stands in a
    /// guard: it subtracts nothing, and nothing it checks reads what a step before it subtracted.
    /// Such a step is decided as it is crossed, even behind a deferred one.
    fn order_free(&self) -> bool {
        self.filter.keys.is_none()
            && self.filter.except.is_empty()
            && self.filter.discharges.is_empty()
            && self.filter.stated.is_empty()
            && self.filter.catches.is_none()
    }

    /// `capability` past this step, decided with what is known now, or `None` where it stops:
    /// the edge's filter must hold and pass it, entering where the edge stands.
    fn passes(
        &self,
        solver: &mut Solver,
        capability: &LocatedCapability,
    ) -> Option<LocatedCapability> {
        if !self.holds(solver) {
            return None;
        }
        let mut passed = self.filter.pass(solver, capability, &self.key_scope)?;
        passed.at = self.filter.at.or(passed.at);
        Some(passed)
    }

    fn holds(&self, solver: &mut Solver) -> bool {
        self.filter.clause_open(solver, &self.source) && self.filter.holds(solver)
    }

    /// An open effect input only tests the edge's activation and whether the
    /// source excludes ordering; no item crosses the path. Other filter fields
    /// cannot distinguish two such tests.
    fn ordering_test(&self) -> Self {
        Self {
            source: Rc::clone(&self.source),
            key_scope: Telescope::empty(),
            filter: Filter {
                of_causes: self
                    .filter
                    .of_causes
                    .filter(|_| self.filter.while_clause_open),
                while_clause_open: self.filter.while_clause_open,
                when_data: self.filter.when_data.clone(),
                ..Filter::default()
            },
        }
    }

    /// Whether this step's answer for an ordering input is settled to pass: the edge holds for good
    /// and the variable it leaves has no bound that could exclude ordering.
    fn ordering_settled(&self, solver: &mut Solver) -> bool {
        let holds = match &self.filter.when_data {
            None => true,
            Some(kind) => kind.resolved_in(solver).is_data(),
        };
        holds
            && !self.filter.while_clause_open
            && self.source.uppers(solver).is_empty()
            && self.source.state(solver).hole.is_none()
    }
}

/// Whether a filter can change this capability by subtracting items from it.
fn can_subtract(item: &Capability) -> bool {
    matches!(item, Capability::Every(_) | Capability::Param(_))
}

/// The capability after each deferred step has acted in order.
fn read_guard(
    solver: &mut Solver,
    guard: &Guard,
    mut capability: LocatedCapability,
) -> Option<LocatedCapability> {
    let at = capability.at;
    for step in guard.iter() {
        capability = step.passes(solver, &capability)?;
    }
    // The push already recorded the last call site along the entire path.
    capability.at = at;
    Some(capability)
}

/// Record that what `source` holds flows into `target` across `chain`, stored as a type variable's
/// bound is: on `source` and pushed there now and as it arrives, where `target` stands at its level
/// or shallower. An edge into a deeper `target` is drawn to `target`'s proxy at `source`'s level
/// instead, and the proxy's own link is stored on `target`, which reads the proxy where it is
/// resolved. A variable names nothing deeper than itself. A variable a stored edge reads composes
/// with the edges out of it, as a type variable's lower bound closes against its upper bounds, so
/// what arrives at the proxy later reaches each of them.
pub(crate) fn relate(
    solver: &mut Solver,
    source: &Rc<CapabilityVar>,
    target: &Rc<CapabilityVar>,
    chain: Chain,
) {
    // A worklist: the edges a composition draws are related in turn, as far as they reach.
    let mut work = vec![(Rc::clone(source), Rc::clone(target), chain)];
    while let Some((source, target, chain)) = work.pop() {
        // A chain already passing through `target` past its first step is a cycle, which
        // relates nothing new.
        if chain
            .iter()
            .skip(1)
            .any(|step| step.source.uid == target.uid)
        {
            continue;
        }
        note_try_steps(solver, &chain);
        if source.level(solver) >= target.level(solver) {
            if source
                .state(solver)
                .out
                .iter()
                .any(|(t, c)| t.uid == target.uid && *c == chain)
            {
                continue;
            }
            source
                .state_mut(solver)
                .out
                .push((Rc::clone(&target), Rc::clone(&chain)));
            target
                .state_mut(solver)
                .pushed_from
                .entry(source.uid)
                .or_insert_with(|| Rc::clone(&source));
            for entry in source.contents(solver) {
                if let Some(arrived) = entry.across(solver, &chain, &target) {
                    push_into(solver, &target, arrived);
                }
            }
            for (shallower, before) in source.incoming_chains(solver) {
                work.push((shallower, Rc::clone(&target), then(&before, &chain)));
            }
        } else if !target
            .state(solver)
            .input_proxies
            .iter()
            .any(|p| p.uid == source.uid)
        {
            // An edge into a deeper variable is drawn to that variable's proxy at `source`'s
            // level, as a type or a function kind crossing levels is
            // (`crate::ccl::infer::solver::constrain::proxy_of`). What `source` holds is pushed
            // there and related to what the proxy carries for the deeper variable.
            let level = source.level(solver);
            let proxy =
                crate::ccl::infer::solver::constrain::proxy_of(solver, &target, &[false], level);
            assert!(
                proxy.level(solver) == level,
                "a deeper variable's proxy stands at the level of the variable flowing into it"
            );
            work.push((source, proxy, chain));
        } else {
            // A proxy's own link, stored on the original, the deeper end, and read where the
            // original is resolved.
            if target
                .state(solver)
                .incoming
                .iter()
                .any(|(s, c)| s.uid == source.uid && *c == chain)
            {
                continue;
            }
            target
                .state_mut(solver)
                .incoming
                .push((Rc::clone(&source), Rc::clone(&chain)));
            for (after, next) in target.out_edges(solver) {
                work.push((Rc::clone(&source), after, then(&chain, &next)));
            }
            target.demands_to(solver, &source);
        }
    }
}

/// Each step of `chain` leaving a `try` body, an edge out of it, which `partly_caught` reads.
fn note_try_steps(solver: &mut Solver, chain: &Chain) {
    for step in chain.iter() {
        if let Some(catch) = &step.filter.catches
            && !solver
                .capability_run()
                .try_edges
                .iter()
                .any(|(c, s)| Rc::ptr_eq(c, catch) && s.uid == step.source.uid)
        {
            solver
                .capability_run_mut()
                .try_edges
                .push((Rc::clone(catch), Rc::clone(&step.source)));
        }
    }
}

/// `entry`, arrived at `target`, held there and pushed on along the edges out of it. An entry
/// already held carries nothing new, which also ends a cycle. An item that disagrees with what
/// `target` holds is not held ([`CapabilityVar::agree_with_held`]).
fn push_into(solver: &mut Solver, target: &Rc<CapabilityVar>, entry: Pushed) {
    let mut work = vec![(Rc::clone(target), entry)];
    while let Some((target, entry)) = work.pop() {
        if target.state(solver).holds_pushed(&entry) {
            continue;
        }
        let arrived = match &entry {
            Pushed::Item(capability, guard) if guard.is_empty() => Some(capability),
            _ => None,
        };
        if arrived.is_some_and(|capability| !target.agree_with_held(solver, capability)) {
            continue;
        }
        target.state_mut(solver).record_pushed(entry.clone());
        if let Some(capability) = arrived {
            target.constrain_raised(solver, &capability.item);
            target.arrived(solver, capability);
        }
        for (after, chain) in target.out_edges(solver) {
            if let Some(arrived) = entry.across(solver, &chain, &after) {
                work.push((after, arrived));
            }
        }
    }
}

/// `capability` as a variable at `level` holds it: each type it names extruded to `level`, as a
/// type flowing into a variable there is (`crate::ccl::infer::solver::constrain::extrude`).
fn extruded_capability(
    solver: &mut Solver,
    capability: LocatedCapability,
    level: Level,
) -> LocatedCapability {
    let item = crate::ccl::infer::solver::transport::transport_capability(
        solver,
        &capability.item,
        crate::ccl::infer::solver::transport::Side::Pos,
        &mut crate::ccl::infer::solver::constrain::Extruding { level },
    );
    LocatedCapability { item, ..capability }
}

/// The steps of `chain`: each variable it leaves, with the edge's filter.
pub(crate) fn chain_steps(chain: &Chain) -> Vec<(Rc<CapabilityVar>, Filter, Telescope)> {
    chain
        .iter()
        .map(|step| {
            (
                Rc::clone(&step.source),
                step.filter.clone(),
                step.key_scope.clone(),
            )
        })
        .collect()
}

/// The chain of `steps`, each a variable left and the edge's filter.
pub(crate) fn chain_of(steps: Vec<(Rc<CapabilityVar>, Filter, Telescope)>) -> Chain {
    steps
        .into_iter()
        .map(|(source, filter, key_scope)| Step {
            source,
            filter,
            key_scope,
        })
        .collect()
}

/// `first`'s steps, then `second`'s.
fn then(first: &Chain, second: &Chain) -> Chain {
    first.iter().chain(second.iter()).cloned().collect()
}

/// `capability` as it arrives across `chain`, or `None` where an edge's filter stops it, as
/// [`CapabilityVar::resolved`] reads a single edge.
fn across(
    solver: &mut Solver,
    chain: &Chain,
    capability: &LocatedCapability,
    allows: &dyn Fn(&Filter) -> bool,
    into: &CapabilityVar,
) -> Option<LocatedCapability> {
    let mut capability = capability.clone();
    for (i, step) in chain.iter().enumerate() {
        if !allows(&step.filter) {
            return None;
        }
        capability = step.passes(solver, &capability)?;
        // A capability enters a variable only where it is in its scope.
        let receiver = chain.get(i + 1).map_or(into, |next| &*next.source);
        if !receiver.in_scope(&capability.item) {
            return None;
        }
    }
    Some(capability)
}

/// A set a [`CapabilityVar`] may not exceed, and what a failure reports.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Upper {
    pub allowed: Capabilities,
    /// Whether the bound holds of the requirements, and of the effects: a `def` may write
    /// `only` on one clause and leave the other a lower bound.
    pub of_requires: bool,
    pub of_causes: bool,
    /// Capabilities the variable may not hold whatever else the bound admits: `RunTransaction` inside a
    /// `with begin():` body.
    pub forbidden: BTreeSet<Effect>,
    pub blame: Blame,
}

impl Upper {
    fn excludes_ordering(&self, mut may_order: impl FnMut(&Capability) -> bool) -> bool {
        self.of_causes
            && self.allowed.known_set().is_some_and(|set| {
                set.vars.is_empty()
                    && set
                        .items()
                        .filter(Capability::of_causes)
                        .all(|c| !may_order(&c))
            })
    }

    fn allowed_set<'a>(&'a self, vars: &mut dyn Vars) -> std::borrow::Cow<'a, CapabilitySet> {
        match self.allowed.known_set() {
            Some(set) => std::borrow::Cow::Borrowed(set),
            None => std::borrow::Cow::Owned(self.allowed.set_in(vars)),
        }
    }

    /// Check quantified ranges at the types chosen by the completed solve.
    fn admits_at_solution(
        &self,
        solver: &mut Solver,
        allowed: &CapabilitySet,
        item: &Capability,
    ) -> bool {
        if self.admits_in(solver, allowed, item) {
            return true;
        }
        let Capability::Requires(required) = item else {
            return false;
        };
        let Some(order) = required.ordering() else {
            return false;
        };
        allowed
            .requires
            .iter()
            .filter_map(Requirement::ordering)
            .any(|stated| {
                stated.covers_key_family(solver, order, true)
                    && stated.covers_effects(solver, order)
            })
    }

    /// Whether `item` is within this bound.
    pub fn admits(&self, vars: &mut dyn Vars, item: &Capability) -> bool {
        let allowed = self.allowed_set(vars);
        self.admits_in(vars, &allowed, item)
    }

    pub(crate) fn admits_in(
        &self,
        vars: &mut dyn Vars,
        allowed: &CapabilitySet,
        item: &Capability,
    ) -> bool {
        if let Capability::Requires(r) = item
            && r.is_satisfied(vars)
        {
            return true;
        }
        let forbidden = match item {
            Capability::Causes(e) => self.forbidden.contains(e),
            // A top holds what the bound forbids unless it takes it away.
            Capability::Every(every) => self
                .forbidden
                .iter()
                .any(|e| every.holds(vars, &Capability::Causes(e.clone()))),
            _ => false,
        };
        if forbidden {
            return false;
        }
        let of_causes = item.of_causes();
        let bounded = if of_causes {
            self.of_causes
        } else {
            self.of_requires
        };
        if !bounded {
            return true;
        }
        allowed.states(vars, item) || Self::states_a_wider_raise(vars, allowed, item)
    }

    /// Whether `item` raises an exception whose type is a subtype of one this bound's
    /// `Raise(T)` states: `Raise` is covariant (`docs/chl-spec.md`, "Exceptions"). An exception
    /// whose type is still open is within the bound for now: where the bound states one `Raise`,
    /// the type was bounded by its type as it arrived ([`Self::relate_operands`]), and the check
    /// once inference is done reads every type decided ([`Raised::decided_type`]). It bounds
    /// nothing: a read of a bound records no fact.
    fn states_a_wider_raise(
        vars: &mut dyn Vars,
        allowed: &CapabilitySet,
        item: &Capability,
    ) -> bool {
        let Capability::Causes(Effect::Raise(raised)) = item else {
            return false;
        };
        let Some(raised) = raised.decided_type(vars) else {
            return true;
        };
        allowed.causes.iter().any(|e| {
            let Effect::Raise(stated) = e else {
                return false;
            };
            let stated = vars
                .solving(|solver| crate::ccl::infer::solve::resolve_var_type(solver, &stated.ty))
                .unwrap_or_else(|_| stated.ty.clone());
            subtype_without_bounding(vars, &raised, &stated)
        })
    }

    /// The items `allowed` states with `item`'s head ([`same_head`]).
    fn stated_of_head<'a>(
        allowed: &'a CapabilitySet,
        item: &'a Capability,
    ) -> impl Iterator<Item = Capability> + 'a {
        allowed
            .requires
            .iter()
            .cloned()
            .map(Capability::Requires)
            .chain(allowed.causes.iter().cloned().map(Capability::Causes))
            .filter(move |stated| same_head(item, stated))
    }

    /// Relate `item`'s type operands to those of the one item with `item`'s head that this bound
    /// states, by the head's variance ([`relate_by_variance`]): the variables in them then stand
    /// for what meets the bound, as a type variable meeting an upper bound is bounded by it. Only
    /// a bound deciding `item`'s direction and stating a known set relates it: a bound naming a
    /// variable's set admits what that set comes to hold. A bound stating several items with the
    /// head, or a top or a variable that may hold `item`, admits it through any of them, so it
    /// stays a check. A relation that fails is the error reported for `capability`
    /// ([`FailedRelation`]).
    fn relate_operands(&self, solver: &mut Solver, capability: &LocatedCapability) {
        let item = &capability.item;
        let bounded = if item.of_causes() {
            self.of_causes
        } else {
            self.of_requires
        };
        if !bounded {
            return;
        }
        let Some(allowed) = self.allowed.known_set() else {
            return;
        };
        let mut same = Self::stated_of_head(allowed, item);
        let (Some(stated), None) = (same.next(), same.next()) else {
            return;
        };
        if !allowed.vars.is_empty() || allowed.tops.iter().any(|top| top.holds(solver, item)) {
            return;
        }
        relate_to(solver, capability, &stated, self.blame);
    }

    /// This bound as a variable at `level` reads it: each type it states extruded there on the
    /// bound's side, as a type variable's upper bound is where a shallower variable flows into it
    /// (`crate::ccl::infer::solver::constrain::extrude`). `None` for a bound naming a variable's
    /// set, which relates nothing ([`Self::relate_operands`]).
    fn extruded(&self, solver: &mut Solver, level: Level) -> Option<Upper> {
        use crate::ccl::infer::solver::constrain::Extruding;
        use crate::ccl::infer::solver::transport::{Side, transport_capability};
        let extrude = |solver: &mut Solver, item: Capability| {
            transport_capability(solver, &item, Side::Neg, &mut Extruding { level })
        };
        let mut set = self.allowed.known_set()?.clone();
        set.requires = std::mem::take(&mut set.requires)
            .into_iter()
            .map(|r| match extrude(solver, Capability::Requires(r)) {
                Capability::Requires(r) => r,
                _ => unreachable!("extruding a requirement keeps it a requirement"),
            })
            .collect();
        set.causes = std::mem::take(&mut set.causes)
            .into_iter()
            .map(|e| match extrude(solver, Capability::Causes(e)) {
                Capability::Causes(e) => e,
                _ => unreachable!("extruding an effect keeps it an effect"),
            })
            .collect();
        set.tops = std::mem::take(&mut set.tops)
            .into_iter()
            .map(|top| match extrude(solver, Capability::Every(top)) {
                Capability::Every(top) => top,
                _ => unreachable!("extruding a top keeps it a top"),
            })
            .collect();
        Some(Upper {
            allowed: Capabilities::known(set),
            ..self.clone()
        })
    }
}

/// Whether `item` carries type operands that a bound can relate ([`relate_by_variance`]): an
/// exception, or a requirement over types.
fn carries_operands(item: &Capability) -> bool {
    match item {
        Capability::Causes(Effect::Raise(_)) => true,
        Capability::Requires(r) => !r.types().is_empty(),
        _ => false,
    }
}

/// Whether a context supplies `item`'s trait once, so that the items of it one set holds agree:
/// a requirement over types, whose trait a context supplies ([`Requirement::of_types`]). A
/// context supplies one transaction (`docs/chl-spec.md`, "Inferred realms").
fn supplied_once(item: &Capability) -> bool {
    matches!(item, Capability::Requires(r) if !r.types().is_empty())
}

/// What a context supplying `supplied` takes away from a top (`docs/chl-spec.md`, "Discharging
/// requirements and effects"). A context supplies one transaction ([`supplied_once`]), so it takes
/// away `Transaction(*)`: a transaction requirement entering the context is related to the one it
/// supplies ([`Step::relate_discharged`]), and one of another realm is reported there. A top
/// loses any other requirement the context supplies alone.
fn taken_from_tops(supplied: &Requirement) -> Capability {
    let item = Capability::Requires(supplied.clone());
    if !supplied_once(&item) {
        return item;
    }
    assert!(
        supplied.transaction_realm().is_some(),
        "a context supplies once only a transaction, whose family is `Transaction(*)`"
    );
    Capability::Every(Family::Transaction.top())
}

/// Two requirements of one trait in `set` that a context supplies once and whose types differ,
/// each type holding no inference variable: no context supplies both ([`supplied_once`]). A
/// variable holds no such pair ([`CapabilityVar::agree_with_held`]) and a clause states none
/// (`InferCtx::written_realms_agree`), so a set holding one is the union a join of two functions
/// forms. Types still open are related where the join's value is called, since each call's
/// context relates the requirements it receives.
pub(crate) fn disagreeing_supplied_once(set: &CapabilitySet) -> Option<(Requirement, Requirement)> {
    let closed = |r: &Requirement| {
        !r.types().is_empty() && !r.types().iter().any(crate::ccl::subst::type_contains_infer)
    };
    let items: Vec<&Requirement> = set.requires.iter().filter(|r| closed(r)).collect();
    items.iter().enumerate().find_map(|(i, a)| {
        items[i + 1..]
            .iter()
            .find(|b| a.trait_() == b.trait_() && a.types() != b.types())
            .map(|b| ((*a).clone(), (*b).clone()))
    })
}

/// Whether `a` and `b` are items of one head carrying type operands: two exceptions, or two
/// requirements of one trait over types.
fn same_head(a: &Capability, b: &Capability) -> bool {
    match (a, b) {
        (Capability::Causes(Effect::Raise(_)), Capability::Causes(Effect::Raise(_))) => true,
        (Capability::Requires(a), Capability::Requires(b)) => {
            a.trait_() == b.trait_() && !a.types().is_empty() && a.types().len() == b.types().len()
        }
        _ => false,
    }
}

/// Relate `item`'s type operands to `stated`'s, an item of its head, by the head's variance: an
/// exception's type below the stated one, since `Raise` is covariant (`docs/chl-spec.md`,
/// "Exceptions"), and each type argument of a requirement equal to the stated one's, since a
/// requirement's arguments are invariant. The first constraint that fails is the relation's
/// failure.
fn relate_by_variance(
    solver: &mut Solver,
    item: &Capability,
    stated: &Capability,
) -> Result<(), ConstrainError> {
    let pairs: Vec<(crate::ccl::Type, crate::ccl::Type, bool)> = match (item, stated) {
        (Capability::Causes(Effect::Raise(a)), Capability::Causes(Effect::Raise(b))) => {
            vec![(a.ty.clone(), b.ty.clone(), true)]
        }
        (Capability::Requires(a), Capability::Requires(b)) => a
            .types()
            .iter()
            .zip(b.types())
            .map(|(x, y)| (x.clone(), y.clone(), false))
            .collect(),
        _ => return Ok(()),
    };
    for (a, b, covariant) in pairs {
        constrain_operand(solver, &a, &b)?;
        if !covariant {
            constrain_operand(solver, &b, &a)?;
        }
    }
    Ok(())
}

/// A relation of a capability's type operands that failed ([`relate_by_variance`]): the
/// capability, where it entered, the item of its head it met, the bound or supply stating that
/// item, and the constraint that failed. The failure is the error reported for the capability,
/// a type mismatch, and the check of the bound leaves the capability to it
/// ([`exceeded_uppers`]).
#[derive(Debug, Clone)]
pub(crate) struct FailedRelation {
    pub capability: LocatedCapability,
    pub stated: Capability,
    pub blame: Blame,
    pub error: ConstrainError,
}

/// Each relation of the run that failed, in the order they failed ([`FailedRelation`]).
pub(crate) fn failed_relations(solver: &Solver) -> Vec<FailedRelation> {
    solver.capability_run().failed_relations.clone()
}

/// Relate `arriving`, an item a context supplies once, to `held`, an item a variable holds or
/// carries beside it, when they differ and share a head: a context supplies one item of the
/// trait, so they name the same types ([`relate_by_variance`]). A relation that fails is the error
/// reported for `arriving`, beside `held` ([`Blame::Agrees`]). Whether the relation held.
///
/// A clause's item entered nowhere, so where only `arriving` is one, `held` is the one related and
/// reported. Two of them are a clause's own items, which the check of the clause relates
/// (`InferCtx::written_realms_agree`).
fn agree_pair(solver: &mut Solver, arriving: &LocatedCapability, held: &LocatedCapability) -> bool {
    if held.item == arriving.item || !same_head(&arriving.item, &held.item) {
        return true;
    }
    if arriving.at.is_none() && held.at.is_some() {
        relate_to(solver, held, &arriving.item, Blame::Agrees(None))
    } else {
        relate_to(solver, arriving, &held.item, Blame::Agrees(held.at))
    }
}

/// Relate `capability` to `stated`, an item of its head that `blame` states, recording the
/// relation if it fails.
fn relate_to(
    solver: &mut Solver,
    capability: &LocatedCapability,
    stated: &Capability,
    blame: Blame,
) -> bool {
    let Err(error) = relate_by_variance(solver, &capability.item, stated) else {
        return true;
    };
    solver
        .capability_run_mut()
        .failed_relations
        .push(FailedRelation {
            capability: capability.clone(),
            stated: stated.clone(),
            blame,
            error,
        });
    false
}

/// Whether a failed relation of `capability` to the bound `blame` names is the error reported
/// for it ([`FailedRelation`]).
fn failed_against(solver: &Solver, capability: &Capability, blame: Blame) -> bool {
    solver
        .capability_run()
        .failed_relations
        .iter()
        .any(|f| f.blame == blame && f.capability.item == *capability)
}

/// Constrain `sub <: sup`, two operands of capabilities, carrying no capability of their own.
fn constrain_operand(
    solver: &mut Solver,
    sub: &crate::ccl::Type,
    sup: &crate::ccl::Type,
) -> Result<(), ConstrainError> {
    crate::ccl::infer::solver::constrain::constrain_subtype_in(
        solver,
        sub,
        sup,
        &mut crate::ccl::infer::solver::constrain::ConstrainCache::new().without_capabilities(),
        &crate::ccl::infer::solver::smt::NoScope,
    )
}

/// Whether `sub <: sup`, recording no bound: a type holding a variable is below only itself, as
/// a type parameter is, and two types holding none are compared by constraining, which bounds no
/// variable since neither holds one.
fn subtype_without_bounding(
    vars: &mut dyn Vars,
    sub: &crate::ccl::Type,
    sup: &crate::ccl::Type,
) -> bool {
    use crate::ccl::subst::type_contains_infer;
    if type_contains_infer(sub) || type_contains_infer(sup) {
        return sub == sup;
    }
    vars.solving(|solver| constrain_operand(solver, sub, sup).is_ok())
}

/// Where a failed [`Upper`] is written. The first capability beyond it is reported at the node
/// where it entered the variable, with this as the secondary label.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Blame {
    /// A `def`'s `only` clause.
    Clause(chl_parser::ast::Span),
    /// The trait's signature bounding an instance's function, where a program writes it: `None`
    /// for a compiler trait's.
    Signature(Option<chl_parser::ast::Span>),
    /// A `with begin():` block, at its node `block`, whose body may not commit. In the copy a
    /// use of a polymorphic definition makes, `used_at` is the use, which passes what the
    /// definition calls in the block ([`CapabilityVar::note_use`]).
    NestedTransaction {
        block: NodeId,
        used_at: Option<NodeId>,
    },
    /// A written function type, whose clauses are exact.
    Written(chl_parser::ast::Span),
    /// A clause variable's bound, `E <: Effect except RunTransaction`, which each use's
    /// argument meets.
    Bound(chl_parser::ast::Span),
    /// A written type's refinement predicate, at its root node, which causes nothing.
    Predicate(NodeId),
    /// The transaction a `with begin():` block supplies its body, at the block's node, which
    /// each transaction requirement crossing the block's edge names ([`Step::relate_discharged`]).
    Supply(Option<NodeId>),
    /// Another item of the head held in the same set, where it entered: a context supplies one
    /// item of a trait over types, so the items of it one set holds agree ([`supplied_once`]).
    Agrees(Option<NodeId>),
}

/// An [`Upper`] that a variable's capabilities exceed.
#[derive(Debug, Clone)]
pub struct Exceeded {
    /// The first capability beyond the bound.
    pub capability: LocatedCapability,
    pub blame: Blame,
}

/// Deliver typed subset consequences after the scope's generating facts are installed.
pub(crate) fn constrain_typed_subsets(solver: &mut Solver, from: CapabilityCheckpoint) {
    let vars = solver.capability_run().bounded[from.bounded..].to_vec();
    for var in vars {
        var.constrain_definite_raises(solver);
    }
}

/// Each upper bound of the run that its variable's capabilities exceed, in the order the
/// bounds were recorded.
#[expect(
    clippy::mutable_key_type,
    reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
              and a trait hashes and orders by its module path and name"
)]
pub(crate) fn exceeded_uppers(solver: &mut Solver, from: CapabilityCheckpoint) -> Vec<Exceeded> {
    let vars = solver.capability_run().bounded[from.bounded..].to_vec();
    let mut out = Vec::new();
    for var in vars {
        let capabilities = var.resolved(solver);
        for upper in var.uppers(solver).iter() {
            let allowed = upper.allowed_set(solver);
            // A capability whose relation to the bound failed is reported by that failure.
            if let Some(capability) = capabilities.iter().find(|l| {
                !upper.admits_at_solution(solver, &allowed, &l.item)
                    && !failed_against(solver, &l.item, upper.blame)
            }) {
                out.push(Exceeded {
                    capability: capability.clone(),
                    blame: upper.blame,
                });
            }
        }
    }
    out
}

impl CapabilityVar {
    pub(crate) fn require_catchable(self: &Rc<Self>, solver: &mut Solver, catch: Rc<Catch>) {
        if !self.has_catch_bound(solver, &catch) {
            self.state_mut(solver).catch_bounds.push(Rc::clone(&catch));
            solver
                .capability_run_mut()
                .try_edges
                .push((catch, Rc::clone(self)));
        }
    }

    fn has_catch_bound(&self, solver: &Solver, catch: &Rc<Catch>) -> bool {
        self.state(solver)
            .catch_bounds
            .iter()
            .any(|c| Rc::ptr_eq(c, catch))
    }

    pub(crate) fn catch_bounds(&self, solver: &Solver) -> Vec<Rc<Catch>> {
        self.state(solver).catch_bounds.clone()
    }

    /// Mint a capability variable at `level`, standing in `telescope`.
    pub fn fresh(solver: &mut Solver, level: Level, telescope: &Telescope) -> Rc<CapabilityVar> {
        CapabilityVar::mint(
            solver,
            level,
            telescope.clone(),
            Default::default(),
            CapabilityState::default(),
        )
    }

    fn state<'s>(&self, solver: &'s Solver) -> &'s CapabilityState {
        solver.capability_state(self)
    }

    fn state_mut<'s>(&self, solver: &'s mut Solver) -> &'s mut CapabilityState {
        solver.capability_state_mut(self)
    }

    /// Whether an effect input supplied at a use flows in here: empty lower bounds do not
    /// establish purity.
    pub(crate) fn open_input(&self, solver: &Solver) -> bool {
        self.state(solver).open_input
    }

    pub(crate) fn set_open_input(self: &Rc<Self>, solver: &mut Solver, open: bool) {
        if self.state(solver).open_input != open {
            self.state_mut(solver).open_input = open;
            if open {
                self.push_own(solver, Pushed::Open(Rc::clone(self), Some(Guard::tests())));
            }
            let proxies = self.state(solver).input_proxies.clone();
            for proxy in proxies {
                proxy.set_open_input(solver, open);
            }
        }
    }

    /// The negative proxy is an input of this variable. It reads the declaration both now
    /// and when the original is marked later.
    pub(crate) fn link_input_proxy(self: &Rc<Self>, solver: &mut Solver, proxy: &Rc<Self>) {
        assert!(
            proxy.level(solver) <= self.level(solver),
            "an input proxy is not deeper than its original"
        );
        if !self
            .state(solver)
            .input_proxies
            .iter()
            .any(|p| p.uid == proxy.uid)
        {
            self.state_mut(solver).input_proxies.push(Rc::clone(proxy));
        }
        proxy.set_open_input(solver, self.open_input(solver));
    }

    /// The effect of the actual trait judgment, before any instance supplies evidence.
    pub(crate) fn bind_trait_effect(
        &self,
        solver: &mut Solver,
        obligation: &Rc<crate::ccl::infer::solver::traits::TraitObligation>,
        assoc: crate::ccl::ty::TypeParamId,
    ) {
        assert!(
            obligation
                .trait_
                .effect_assocs
                .iter()
                .any(|p| p.param.id == assoc),
            "an associated effect must name a member of its trait"
        );
        if !self
            .state(solver)
            .trait_effects
            .iter()
            .any(|(o, a)| o.uid == obligation.uid && *a == assoc)
        {
            self.state_mut(solver)
                .trait_effects
                .push((Rc::clone(obligation), assoc));
        }
    }

    pub(crate) fn trait_effects(
        &self,
        solver: &Solver,
    ) -> Vec<(
        Rc<crate::ccl::infer::solver::traits::TraitObligation>,
        crate::ccl::ty::TypeParamId,
    )> {
        self.state(solver).trait_effects.clone()
    }

    /// A selected source can supply the member via an ordinary flow. The
    /// source's set may still be a declared capability parameter.
    pub(crate) fn use_determined_trait_effect(
        self: &Rc<Self>,
        solver: &mut Solver,
        obligation: &crate::ccl::infer::solver::traits::TraitObligation,
        assoc: crate::ccl::ty::TypeParamId,
        source: &Rc<Self>,
    ) {
        self.state_mut(solver)
            .trait_effects
            .retain(|(o, a)| o.uid != obligation.uid || *a != assoc);
        self.flows_from(solver, source, Filter::default());
    }

    pub(crate) fn input_proxies(&self, solver: &Solver) -> Vec<Rc<CapabilityVar>> {
        self.state(solver).input_proxies.clone()
    }

    /// Whether only each use supplies what this variable holds, and nothing at the definition
    /// fills it: an open input ([`Self::open_input`]) with nothing flowing into it, nothing
    /// recorded on it, and no fixed upper bound closing its effects. A bound by a
    /// parameter it supplies awaits the same input. A bound that closes a hole's
    /// effects has the hole hold what it admits ([`Self::bound_holes_reaching`]), so a use adds
    /// nothing the hole does not already hold.
    pub(crate) fn supplied_only_by_uses(&self, solver: &Solver) -> bool {
        self.open_input(solver)
            && self.empty(solver)
            && !self
                .state(solver)
                .uppers
                .iter()
                .any(|upper| upper.of_causes && upper.allowed.provided_var().is_none())
    }

    fn has_open_ordering_input(&self, solver: &mut Solver) -> bool {
        self.supplied_only_by_uses(solver) && !self.excludes_ordering(solver)
            || self.ordering_input_reaching(solver)
    }

    /// Whether an open input with nothing flowing into it reaches this variable through edges that
    /// carry effects and hold, leaving no variable that excludes ordering.
    fn ordering_input_reaching(&self, solver: &mut Solver) -> bool {
        let passes = |solver: &mut Solver, chain: &Chain| {
            chain.iter().all(|step| {
                step.filter.of_causes != Some(false)
                    && step.holds(solver)
                    && !step.source.excludes_ordering(solver)
            })
        };
        let guard_holds = |solver: &mut Solver, guard: &Guard| {
            guard
                .iter()
                .all(|step| step.holds(solver) && !step.source.excludes_ordering(solver))
        };
        for entry in self.pushed(solver) {
            if let Pushed::Open(v, Some(guard)) = entry
                && v.supplied_only_by_uses(solver)
                && guard_holds(solver, &guard)
            {
                return true;
            }
        }
        for (source, chain) in self.incoming_chains(solver) {
            if passes(solver, &chain)
                && (source.supplied_only_by_uses(solver) || source.ordering_input_reaching(solver))
            {
                return true;
            }
        }
        false
    }
    pub(crate) fn excludes_ordering(&self, solver: &mut Solver) -> bool {
        self.uppers(solver)
            .iter()
            .any(|upper| upper.excludes_ordering(|c| c.may_order_a_loop(solver)))
    }

    /// Read the sources of a clause at the definition boundary. A filter can become active
    /// at a use, so every edge carrying causes contributes a source to this proof.
    fn cannot_order_at_use(
        self: &Rc<Self>,
        solver: &Solver,
        cutoff: Level,
        boundary: &HashSet<CapabilityVarId>,
    ) -> bool {
        let mut pending = vec![Rc::clone(self)];
        let mut seen = HashSet::new();
        while let Some(var) = pending.pop() {
            if !seen.insert(var.uid) {
                continue;
            }
            if var.is_quantified() {
                return false;
            }
            let state = var.state(solver);
            if state
                .uppers
                .iter()
                .any(|upper| upper.excludes_ordering(Capability::may_order_by_family))
            {
                continue;
            }
            if state.open_input
                || state.hole.as_ref().is_some_and(|hole| hole.open_causes)
                || !state.trait_effects.is_empty()
                || !state.defined.1 && (var.level(solver) <= cutoff || boundary.contains(&var.uid))
                || state
                    .own
                    .iter()
                    .any(|capability| capability.item.may_order_by_family())
            {
                return false;
            }
            pending.extend(
                state
                    .generators
                    .iter()
                    .filter(|flow| {
                        flow.target.uid == var.uid && flow.filter.of_causes != Some(false)
                    })
                    .map(|flow| Rc::clone(&flow.source)),
            );
        }
        true
    }

    /// Mark this variable as a written function type's whose clause ends in `_`, written at
    /// `at`.
    pub fn mark_hole(
        self: &Rc<Self>,
        solver: &mut Solver,
        at: chl_parser::ast::Span,
        accepted: &Rc<Self>,
        open_requires: bool,
        open_causes: bool,
    ) {
        if self.state(solver).hole.is_none() {
            self.state_mut(solver).hole = Some(CapabilityHole {
                at,
                accepted: Rc::clone(accepted),
                open_requires,
                open_causes,
            });
            self.push_own(solver, Pushed::Hole(Rc::clone(self), BTreeSet::new()));
        }
    }

    /// Bound each hole flowing into this variable by this variable's bounds, through the
    /// edges between: a `_` whose capabilities reach a bounded clause admits only what that
    /// clause does, besides what an edge on the way discharges, so each use's argument meets
    /// the bound where it is passed (`docs/chl-spec.md`, "Writing requirements and effects").
    pub fn bound_holes_reaching(self: &Rc<Self>, solver: &mut Solver) {
        let uppers = self.uppers(solver);
        if uppers.is_empty() {
            return;
        }
        // Each variable reaching this one, with each bound expressed in its key scope.
        // Where two paths meet, the hole admits only what both paths admit.
        let mut reached: HashMap<CapabilityVarId, (Rc<CapabilityVar>, Vec<CapabilitySet>)> =
            HashMap::new();
        let mut stack = vec![(
            Rc::clone(self),
            uppers
                .iter()
                .map(|upper| upper.allowed.known_set().cloned().unwrap_or_default())
                .collect::<Vec<_>>(),
        )];
        while let Some((w, bounds)) = stack.pop() {
            let mut incoming = w.incoming_chains(solver);
            incoming.extend(w.pushed_from(solver).into_iter().flat_map(|source| {
                source
                    .out_edges(solver)
                    .into_iter()
                    .filter(|(target, _)| target.uid == w.uid)
                    .map(move |(_, chain)| (Rc::clone(&source), chain))
            }));
            for (source, chain) in incoming {
                let on_path: Vec<_> = bounds
                    .iter()
                    .map(|bound| {
                        let mut target = &*w;
                        let mut bound = bound.clone();
                        for step in chain.iter().rev() {
                            bound = step.filter.bound_in(solver, &bound, &step.source, target);
                            target = &step.source;
                        }
                        bound
                    })
                    .collect();
                let updated = match reached.get_mut(&source.uid) {
                    Some((_, seen)) if *seen == on_path => None,
                    Some((_, seen)) => {
                        let met: Vec<_> = seen
                            .iter()
                            .zip(&on_path)
                            .map(|(a, b)| a.intersection(solver, b))
                            .collect();
                        let changed = met != *seen;
                        *seen = met.clone();
                        changed.then_some(met)
                    }
                    None => {
                        reached.insert(source.uid, (Rc::clone(&source), on_path.clone()));
                        Some(on_path)
                    }
                };
                if let Some(bounds) = updated {
                    stack.push((source, bounds));
                }
            }
        }
        for (hole, bounds) in reached.into_values() {
            let Some(mark) = hole.state(solver).hole.clone() else {
                continue;
            };
            let (requires_closed, causes_closed) = mark.accepted.closed(solver);
            for (upper, projected) in uppers.iter().zip(bounds) {
                let of_requires = upper.of_requires && mark.open_requires && !requires_closed;
                let of_causes = upper.of_causes && mark.open_causes && !causes_closed;
                if !(of_requires || of_causes) {
                    continue;
                }
                // The allowance is a set expression, not a resolved snapshot.
                // A bound newly inferred for an open clause supplies its
                // provided set and checks its accepted position.
                let allowed = if upper.allowed.known_set().is_some() {
                    let set = projected;
                    for item in set.items().filter(|item| {
                        if item.of_causes() {
                            of_causes
                        } else {
                            of_requires
                        }
                    }) {
                        if hole.in_scope(&item) {
                            hole.record(solver, LocatedCapability { item, at: None });
                        }
                    }
                    Capabilities::known(set)
                } else {
                    let source = upper
                        .allowed
                        .provided_var()
                        .expect("a variable upper names its allowed set");
                    let allowance = if projected.requires.is_empty() {
                        Rc::clone(source)
                    } else {
                        let level = hole.level(solver);
                        let allowance = CapabilityVar::fresh(solver, level, hole.telescope());
                        allowance.flows_from(solver, source, Filter::default());
                        for r in &projected.requires {
                            let item = Capability::Requires(r.clone());
                            if allowance.in_scope(&item) {
                                allowance.record(solver, LocatedCapability { item, at: None });
                            }
                        }
                        allowance.define_direction(solver, false);
                        allowance.define_direction(solver, true);
                        allowance
                    };
                    for (direction, closed) in [(false, of_requires), (true, of_causes)] {
                        if closed {
                            hole.flows_from(
                                solver,
                                &allowance,
                                Filter {
                                    of_causes: Some(direction),
                                    ..Filter::default()
                                },
                            );
                        }
                    }
                    Capabilities::var(allowance)
                };
                mark.accepted.bound_above(
                    solver,
                    Upper {
                        allowed,
                        of_requires,
                        of_causes,
                        forbidden: upper.forbidden.clone(),
                        blame: Blame::Written(mark.at),
                    },
                );
                if of_requires {
                    hole.define_direction(solver, false);
                }
                if of_causes {
                    mark.accepted.set_open_input(solver, false);
                    hole.define_direction(solver, true);
                }
            }
        }
    }

    /// Bound this variable by `upper`. A set already bounding it is not recorded again, so
    /// a `def`'s `only` clause and the annotation stamping it report once.
    pub fn bound_above(self: &Rc<Self>, solver: &mut Solver, upper: Upper) {
        let uppers = &self.state(solver).uppers;
        if uppers.iter().any(|u| {
            u.allowed == upper.allowed
                && u.of_requires == upper.of_requires
                && u.of_causes == upper.of_causes
                && u.forbidden == upper.forbidden
        }) {
            return;
        }
        let first = uppers.is_empty();
        if let Some(allowed) = upper.allowed.provided_var()
            && allowed.uid != self.uid
            && !allowed
                .state(solver)
                .upper_dependents
                .iter()
                .any(|v| v.uid == self.uid)
        {
            allowed
                .state_mut(solver)
                .upper_dependents
                .push(Rc::clone(self));
        }
        if first {
            solver.capability_run_mut().bounded.push(Rc::clone(self));
        }
        let of_causes = upper.of_causes;
        self.state_mut(solver).uppers.push(upper.clone());
        // What is here already meets the bound as what arrives later does, and each shallower
        // variable this one reads carries the bound ([`Self::carry_bound`]).
        self.relate_held_to(solver, &upper);
        self.bound_to_sources(solver, &upper);
        if of_causes {
            self.constrain_definite_raises(solver);
        }
    }

    /// The sets bounding this variable.
    pub fn uppers(&self, solver: &Solver) -> Vec<Upper> {
        self.state(solver).uppers.clone()
    }

    /// Note that this variable is a copy the use at `at` made of a definition's: a block's
    /// bound on it is failed by what the use passes, so it is reported there. A copy is noted by
    /// the use that made it; a later instantiation reaching the same variable keeps that use.
    pub fn note_use(&self, solver: &mut Solver, at: NodeId) {
        for upper in self.state_mut(solver).uppers.iter_mut() {
            if let Blame::NestedTransaction { used_at, .. } = &mut upper.blame
                && used_at.is_none()
            {
                *used_at = Some(at);
            }
        }
    }

    /// The scope the variable is minted in: a capability naming a variable enters it only where
    /// this binds that variable ([`CapabilityVar::in_scope`]). A function type's variable is
    /// minted outside the function, so its parameters and its body's variables are not in it.
    pub fn telescope(&self) -> &Telescope {
        &self.telescope
    }

    /// Whether `capability` may enter this variable: it names no variable, or one this variable's
    /// scope binds. A scope ends the history of each variable it binds (`docs/chl-spec.md`,
    /// "Discharging requirements and effects"), so what names a variable stops at the first
    /// capability variable minted outside its binder. The root scope binds every run-owned
    /// variable, so one is in every scope (`InferCtx::enter_run_owned`).
    pub fn in_scope(&self, capability: &Capability) -> bool {
        !capability.names_outside(&self.telescope)
    }

    /// Whether a key naming `name` keeps its precision here: `name` is a binder in this
    /// variable's lexical scope, or a parameter of the function whose type it is in.
    pub(crate) fn binds_key(&self, name: &Name) -> bool {
        self.telescope.contains(name)
    }

    /// The generating facts for this direction have been installed. Subsequent
    /// contributions may reach their sources but may not change this definition.
    pub(crate) fn define_direction(&self, solver: &mut Solver, of_causes: bool) {
        let defined = &mut self.state_mut(solver).defined;
        if of_causes {
            defined.1 = true;
        } else {
            defined.0 = true;
        }
    }

    pub(crate) fn defined_directions(&self, solver: &Solver) -> (bool, bool) {
        self.state(solver).defined
    }

    fn direction_defined(&self, solver: &Solver, of_causes: bool) -> bool {
        let (requires, causes) = self.defined_directions(solver);
        if of_causes { causes } else { requires }
    }

    /// Record `capability` on this variable.
    pub fn record(self: &Rc<Self>, solver: &mut Solver, mut capability: LocatedCapability) {
        capability.item = capability
            .item
            .within_key_scope(&|name| self.binds_key(name));
        debug_assert!(
            self.in_scope(&capability.item),
            "a capability enters only a variable whose telescope binds its named place"
        );
        if self.state(solver).own.contains(&capability)
            || !self.agree_with_held(solver, &capability)
        {
            return;
        }
        debug_assert!(
            !self.direction_defined(solver, capability.item.of_causes()),
            "a declared set receives new contributions through its sources"
        );
        self.state_mut(solver).own.insert(capability.clone());
        self.constrain_raised(solver, &capability.item);
        self.arrived(solver, &capability);
        let guard = Guard::for_item(&capability.item);
        self.push_own(solver, Pushed::Item(capability, guard));
    }

    /// `capability`, arrived here with every decision on its way made and held, related to each
    /// bound of this variable and each bound it carries for a deeper variable reading it
    /// ([`Upper::relate_operands`]). A bound arriving later relates what is here then
    /// ([`Self::bound_above`], [`Self::carry_bound`]). An item a context supplies once is carried
    /// by each variable this one reads ([`Self::carry_agreed`]).
    fn arrived(self: &Rc<Self>, solver: &mut Solver, capability: &LocatedCapability) {
        if !carries_operands(&capability.item) {
            return;
        }
        if supplied_once(&capability.item) {
            self.agreed_to_sources(solver, capability);
        }
        let state = self.state(solver);
        let bounds: Vec<Upper> = state.uppers.iter().chain(&state.carried).cloned().collect();
        for upper in bounds {
            upper.relate_operands(solver, capability);
        }
    }

    /// Each item a context supplies once that this variable holds with every decision on its way
    /// made: its own and what was pushed here.
    fn held_supplied_once(&self, solver: &Solver) -> Vec<LocatedCapability> {
        let state = self.state(solver);
        let pushed = state
            .pushed
            .iter()
            .flatten()
            .filter_map(|entry| match entry {
                Pushed::Item(capability, guard) if guard.is_empty() => Some(capability),
                _ => None,
            });
        state
            .own
            .iter()
            .chain(pushed)
            .filter(|c| supplied_once(&c.item))
            .cloned()
            .collect()
    }

    /// Relate `capability`, arriving here, to each item of its head held or carried here when it
    /// is an item a context supplies once: a context supplies one item of the trait, so they
    /// name the same types ([`agree_pair`]). Whether every relation held: an item that disagrees
    /// is not held, so what reads this variable, a copy of its scheme included, holds no pair
    /// that disagrees, as a failed constraint records no bound.
    fn agree_with_held(&self, solver: &mut Solver, capability: &LocatedCapability) -> bool {
        if !supplied_once(&capability.item) {
            return true;
        }
        let mut against = self.held_supplied_once(solver);
        against.extend(self.state(solver).agreed.iter().cloned());
        let mut agrees = true;
        for held in against {
            agrees &= agree_pair(solver, capability, &held);
        }
        agrees
    }

    /// Carry `capability`, an item a context supplies once that a deeper variable reading this
    /// one holds or carries, extruded at this variable's level: each item of its head held here
    /// is related to it now, and each arriving later as it arrives ([`Self::agree_with_held`]).
    /// Carried items are not related to one another: two deeper variables reading this one, two
    /// copies of one scheme say, need not agree. Each variable this one reads carries it in turn.
    fn carry_agreed(self: &Rc<Self>, solver: &mut Solver, capability: LocatedCapability) {
        if self
            .state(solver)
            .agreed
            .iter()
            .any(|c| c.item == capability.item && c.at == capability.at)
        {
            return;
        }
        for held in self.held_supplied_once(solver) {
            agree_pair(solver, &capability, &held);
        }
        self.state_mut(solver).agreed.push(capability.clone());
        self.agreed_to_sources(solver, &capability);
    }

    /// Carry `upper`, a bound of a deeper variable reading this one or one such a variable
    /// carries, extruded at this variable's level: what is held here is related to it now, and
    /// what arrives later as it arrives ([`Self::arrived`]). Only the variable it bounds checks
    /// it ([`exceeded_uppers`]). Each variable this one reads carries it in turn.
    fn carry_bound(self: &Rc<Self>, solver: &mut Solver, upper: Upper) {
        if self.state(solver).carried.contains(&upper) {
            return;
        }
        self.state_mut(solver).carried.push(upper.clone());
        self.relate_held_to(solver, &upper);
        self.bound_to_sources(solver, &upper);
    }

    /// Relate each item held here with every decision on its way made to `upper`
    /// ([`Upper::relate_operands`]).
    fn relate_held_to(self: &Rc<Self>, solver: &mut Solver, upper: &Upper) {
        for entry in self.contents(solver) {
            if let Pushed::Item(capability, guard) = entry
                && guard.is_empty()
                && carries_operands(&capability.item)
            {
                upper.relate_operands(solver, &capability);
            }
        }
    }

    /// Have each variable this one reads carry `upper`, extruded at its level
    /// ([`Self::carry_bound`]).
    fn bound_to_sources(&self, solver: &mut Solver, upper: &Upper) {
        for (source, _) in self.incoming_chains(solver) {
            let level = source.level(solver);
            if let Some(upper) = upper.extruded(solver, level) {
                source.carry_bound(solver, upper);
            }
        }
    }

    /// Have each variable this one reads carry `capability`, extruded at its level
    /// ([`Self::carry_agreed`]).
    fn agreed_to_sources(&self, solver: &mut Solver, capability: &LocatedCapability) {
        for (source, _) in self.incoming_chains(solver) {
            let level = source.level(solver);
            let capability = extruded_capability(solver, capability.clone(), level);
            source.carry_agreed(solver, capability);
        }
    }

    /// Have `source`, a shallower variable this one now reads, carry what this one demands of
    /// what arrives: each bound it states or carries, and each item a context supplies once that
    /// it holds or carries ([`Self::carry_bound`], [`Self::carry_agreed`]). A deeper type
    /// variable's proxy holds the original's upper bounds the same way
    /// (`crate::ccl::infer::solver::constrain::Proxied::link`).
    fn demands_to(self: &Rc<Self>, solver: &mut Solver, source: &Rc<CapabilityVar>) {
        let level = source.level(solver);
        let state = self.state(solver);
        let bounds: Vec<Upper> = state.uppers.iter().chain(&state.carried).cloned().collect();
        let mut items = self.held_supplied_once(solver);
        items.extend(self.state(solver).agreed.iter().cloned());
        for upper in bounds {
            if let Some(upper) = upper.extruded(solver, level) {
                source.carry_bound(solver, upper);
            }
        }
        for capability in items {
            let capability = extruded_capability(solver, capability, level);
            source.carry_agreed(solver, capability);
        }
    }

    /// The bounds this variable carries for deeper variables reading it, for a copy to freshen
    /// ([`Self::carry_bound`]).
    pub(crate) fn carried(&self, solver: &Solver) -> Vec<Upper> {
        self.state(solver).carried.clone()
    }

    /// The items a context supplies once that this variable carries for deeper variables
    /// reading it, for a copy to freshen ([`Self::carry_agreed`]).
    pub(crate) fn agreed(&self, solver: &Solver) -> Vec<LocatedCapability> {
        self.state(solver).agreed.clone()
    }

    /// Record that what `source` holds, through `filter`, is held here too ([`relate`]).
    pub fn flows_from(
        self: &Rc<Self>,
        solver: &mut Solver,
        source: &Rc<CapabilityVar>,
        filter: Filter,
    ) {
        if source.uid == self.uid && filter.discharges.is_empty() {
            return;
        }
        self.remember_flow(solver, source, filter.clone());
        self.flow(solver, source, filter);
    }

    /// Record a judgment to generalize, independently of how the solver routes it.
    pub(crate) fn remember_flow(
        self: &Rc<Self>,
        solver: &mut Solver,
        source: &Rc<Self>,
        filter: Filter,
    ) {
        let flow = Rc::new(CapabilityFlow {
            source: Rc::clone(source),
            target: Rc::clone(self),
            filter,
        });
        source.remember_generator(solver, Rc::clone(&flow));
        self.remember_generator(solver, flow);
    }

    /// Record evidence for a selected trait judgment. The generalized
    /// constraint is the judgment itself, registered by `bind_trait_effect`.
    pub(crate) fn flows_from_trait_evidence(
        self: &Rc<Self>,
        solver: &mut Solver,
        source: &Rc<Self>,
    ) {
        debug_assert_eq!(
            self.defined_directions(solver),
            (false, false),
            "trait evidence supplies an input to a declaration, not an extra generator"
        );
        self.flow(solver, source, Filter::default());
    }

    /// Propagate the flow. A link used to implement a judgment adds no premise.
    pub(crate) fn flow(self: &Rc<Self>, solver: &mut Solver, source: &Rc<Self>, filter: Filter) {
        if source.uid == self.uid && filter.discharges.is_empty() {
            return;
        }
        let chain: Chain = Rc::from(vec![Step {
            source: Rc::clone(source),
            filter,
            key_scope: self.telescope.clone(),
        }]);
        relate(solver, source, self, chain);
    }

    pub(crate) fn remember_generator(&self, solver: &mut Solver, flow: Rc<CapabilityFlow>) {
        assert!(flow.source.uid == self.uid || flow.target.uid == self.uid);
        if !self.state(solver).generators.iter().any(|old| {
            old.source.uid == flow.source.uid
                && old.target.uid == flow.target.uid
                && old.filter.cmp_for_scheme(&flow.filter).is_eq()
        }) {
            if flow.target.uid == self.uid {
                let (requires, causes) = self.defined_directions(solver);
                debug_assert!(
                    !(requires && flow.filter.of_causes != Some(true)
                        || causes && flow.filter.of_causes != Some(false)),
                    "a declared set's generating relations are fixed"
                );
            }
            self.state_mut(solver).generators.push(flow);
        }
    }

    /// The capabilities recorded on this variable and on every variable flowing into it, each
    /// through the filters of the path it takes.
    #[expect(
        clippy::mutable_key_type,
        reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
                  and a trait hashes and orders by its module path and name"
    )]
    pub fn resolved(&self, solver: &mut Solver) -> BTreeSet<LocatedCapability> {
        self.resolve(solver, None, false)
            .into_iter()
            .filter(|c| !matches!(&c.item, Capability::Requires(r) if r.is_satisfied(solver)))
            .collect()
    }

    #[expect(
        clippy::mutable_key_type,
        reason = "requirements hash conditional operands by stable identity"
    )]
    pub(crate) fn resolved_causes(&self, solver: &mut Solver) -> BTreeSet<LocatedCapability> {
        self.resolve(solver, Some(true), false)
    }

    /// The set [`Self::resolved`] states.
    #[expect(
        clippy::mutable_key_type,
        reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
                  and a trait hashes and orders by its module path and name"
    )]
    pub(crate) fn resolved_set(&self, solver: &mut Solver) -> CapabilitySet {
        let resolved = self.resolved(solver);
        set_of(solver, &resolved)
    }

    /// The set [`Self::resolved_causes`] states.
    #[expect(
        clippy::mutable_key_type,
        reason = "requirements hash conditional operands by stable identity"
    )]
    pub(crate) fn resolved_causes_set(&self, solver: &mut Solver) -> CapabilitySet {
        let causes = self.resolved_causes(solver);
        set_of(solver, &causes)
    }

    /// The capabilities recorded on this variable and on every variable flowing into it, each
    /// through the filters of the path it takes, of one direction where `direction` names one:
    /// the effects for `Some(true)`, the requirements for `Some(false)`.
    ///
    /// Upper bounds check the result and neither filter its contents nor stop propagation.
    #[expect(
        clippy::mutable_key_type,
        reason = "requirements hash conditional operands by stable identity"
    )]
    fn resolve(
        &self,
        solver: &mut Solver,
        direction: Option<bool>,
        definite: bool,
    ) -> BTreeSet<LocatedCapability> {
        let allows = |filter: &Filter| {
            direction.is_none() || filter.of_causes.is_none() || direction == filter.of_causes
        };
        let now = solver.capability_revision();
        if !definite
            && direction.is_none()
            && let Some(capabilities) = self.state(solver).resolved_at.at(&now)
        {
            return capabilities;
        }
        // What is recorded here; what was pushed here, across the steps it crossed; and what
        // each shallower variable flowing in holds, filtered across the steps between.
        // Every step is decided now, with what is known now.
        let mut out: BTreeSet<LocatedCapability> = self.state(solver).own.clone();
        for entry in self.pushed(solver) {
            if let Pushed::Item(capability, guard) = entry
                && (!definite || guard.is_empty())
                && direction.is_none_or(|d| capability.item.of_causes() == d)
                && let Some(passed) = read_guard(solver, &guard, capability)
            {
                out.insert(passed);
            }
        }
        for (source, chain) in self.incoming_chains(solver) {
            for capability in source.resolve(solver, direction, definite) {
                if definite && chain.iter().any(|s| s.waits(solver, &capability)) {
                    continue;
                }
                if let Some(arrived) = across(solver, &chain, &capability, &allows, self) {
                    out.insert(arrived);
                }
            }
        }
        out.retain(|c| direction.is_none_or(|d| c.item.of_causes() == d));
        if !definite && direction.is_none() {
            self.state(solver).resolved_at.store(now, out.clone());
        }
        out
    }

    /// This variable and every variable at its level or shallower flowing into it, through edges
    /// whose filters hold or do not: a walk back over each variable's push sources
    /// (`pushed_from`) and the shallower variables it reads (`incoming`). A type at this
    /// variable's level names no deeper variable, so no reader of the set can meet one, but the
    /// walk passes through deeper variables to the shallower ones beyond them.
    pub fn reaching(
        self: &Rc<Self>,
        solver: &Solver,
    ) -> BTreeMap<CapabilityVarId, Rc<CapabilityVar>> {
        let level = self.level(solver);
        let mut seen = HashSet::new();
        let mut out = BTreeMap::new();
        let mut work = vec![Rc::clone(self)];
        while let Some(v) = work.pop() {
            if !seen.insert(v.uid) {
                continue;
            }
            let state = v.state(solver);
            work.extend(state.pushed_from.values().cloned());
            work.extend(state.incoming.iter().map(|(source, _)| Rc::clone(source)));
            if v.level(solver) <= level {
                out.insert(v.uid, v);
            }
        }
        out
    }

    /// Variables contributing to a compact function position, including its own.
    pub(crate) fn sources(
        self: &Rc<Self>,
        solver: &Solver,
        positive: bool,
    ) -> BTreeMap<CapabilityVarId, CapabilitySource> {
        let variables = if positive {
            self.reaching(solver)
        } else {
            BTreeMap::from([(self.uid, Rc::clone(self))])
        };
        variables
            .into_iter()
            .map(|(id, var)| {
                (
                    id,
                    CapabilitySource {
                        var,
                        at_position: id == self.uid,
                    },
                )
            })
            .collect()
    }

    /// The variables with an edge stored on them into this one ([`relate`]).
    pub(crate) fn pushed_from(&self, solver: &Solver) -> Vec<Rc<CapabilityVar>> {
        self.state(solver).pushed_from.values().cloned().collect()
    }
    /// Whether an upper bound closes the requirements, and the effects, this variable
    /// holds: a written clause without `_` states them exactly.
    pub fn closed(&self, solver: &Solver) -> (bool, bool) {
        let uppers = &self.state(solver).uppers;
        (
            uppers.iter().any(|u| u.of_requires),
            uppers.iter().any(|u| u.of_causes),
        )
    }

    /// The source of a function-type clause, including a hole with both directions open.
    pub(crate) fn clause_site(&self, solver: &Solver) -> Option<chl_parser::ast::Span> {
        let state = self.state(solver);
        state.hole.as_ref().map(|h| h.at).or_else(|| {
            state.uppers.iter().find_map(|u| match u.blame {
                Blame::Written(at) => Some(at),
                _ => None,
            })
        })
    }

    /// Whether an input whose effects remain open at a use reaches this variable.
    pub(crate) fn reaches_open_input(&self, solver: &mut Solver) -> bool {
        self.any_open_input(solver, &mut |solver, source| !source.closed(solver).1)
    }

    /// A requirement or a callback can supply an exception at a use. A declared
    /// parameter bound can exclude some exception types and still admit this one.
    pub(crate) fn input_may_raise(&self, solver: &mut Solver, raised: Raised) -> bool {
        let item = LocatedCapability {
            item: Capability::Causes(Effect::Raise(raised)),
            at: None,
        };
        self.any_open_input(solver, &mut |solver, source| {
            source
                .uppers(solver)
                .iter()
                .filter(|u| u.of_causes)
                .all(|u| {
                    if let Some(provided) = u.allowed.provided_var() {
                        // A function's accepting port can be bounded by the
                        // very parameter it will infer. Ask whether one of
                        // that declaration's inputs could supply this item.
                        provided.declared_input_admits(solver, &item)
                    } else {
                        matches!(u.blame, Blame::Bound(_)) && u.admits(solver, &item.item)
                    }
                })
        })
    }

    /// Read an as-yet-unfilled clause through its generating edges. An
    /// occurrence's exclusion and its parameter's bound both restrict what
    /// unknown argument evidence could provide. No facts are deposited.
    fn declared_input_admits(
        self: &Rc<Self>,
        solver: &mut Solver,
        item: &LocatedCapability,
    ) -> bool {
        let mut seen = HashSet::new();
        let mut pending = vec![Rc::clone(self)];
        while let Some(from) = pending.pop() {
            if !seen.insert(from.uid) {
                continue;
            }
            let bounds = from.uppers(solver);
            let effect_bounds = || bounds.iter().filter(|u| u.of_causes);
            if effect_bounds()
                .any(|u| u.allowed.known_set().is_some() && !u.admits(solver, &item.item))
            {
                continue;
            }
            if from.open_input(solver)
                && effect_bounds().all(|u| matches!(u.blame, Blame::Bound(_)))
            {
                return true;
            }
            for flow in from.generating_flows(solver) {
                if flow.target.uid == from.uid
                    && flow.filter.when_data.as_ref().is_none_or(|kind| {
                        let pin = kind.resolved_in(solver);
                        pin == crate::ccl::ty::KindPin::Unpinned || pin.is_data()
                    })
                    && flow.filter.admits(solver, item)
                {
                    pending.push(Rc::clone(&flow.source));
                }
            }
        }
        false
    }

    fn any_open_input(
        &self,
        solver: &mut Solver,
        accepts: &mut impl FnMut(&mut Solver, &Self) -> bool,
    ) -> bool {
        let mut open = |solver: &mut Solver, v: &Self| {
            v.open_input(solver) && v.empty(solver) && accepts(solver, v)
        };
        if open(solver, self)
            || self
                .pushed(solver)
                .iter()
                .any(|e| matches!(e, Pushed::Open(v, _) if open(solver, v)))
        {
            return true;
        }
        self.incoming_chains(solver)
            .iter()
            .any(|(source, _)| source.any_open_input(solver, accepts))
    }

    /// The capabilities recorded on this variable itself, without what flows in.
    #[expect(
        clippy::mutable_key_type,
        reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
                  and a trait hashes and orders by its module path and name"
    )]
    pub fn own(&self, solver: &Solver) -> BTreeSet<LocatedCapability> {
        self.state(solver).own.clone()
    }

    /// The direct generating flow edges incident on this variable, independent
    /// of the solver's placement and composition of propagation chains.
    pub(crate) fn generating_flows(&self, solver: &Solver) -> Vec<Rc<CapabilityFlow>> {
        self.state(solver)
            .generators
            .iter()
            .filter(|flow| flow.filter.clause_open(solver, &flow.source))
            .cloned()
            .collect()
    }

    pub(crate) fn upper_dependents(&self, solver: &Solver) -> Vec<Rc<CapabilityVar>> {
        self.state(solver).upper_dependents.clone()
    }

    pub(crate) fn generating_premises(self: &Rc<Self>, solver: &Solver) -> Vec<CapabilityPremise> {
        let state = self.state(solver);
        let mut out: Vec<_> = self
            .generating_flows(solver)
            .into_iter()
            .map(|flow| {
                let mut flow = (*flow).clone();
                flow.filter.while_clause_open = false;
                CapabilityPremise::Flows(flow)
            })
            .collect();
        out.extend(
            state
                .catch_bounds
                .iter()
                .map(|catch| CapabilityPremise::Catchable {
                    input: Capabilities::var(Rc::clone(self)),
                    catch: Rc::clone(catch),
                }),
        );
        out.extend(
            state
                .own
                .iter()
                .cloned()
                .map(|value| CapabilityPremise::Contains {
                    owner: Rc::clone(self),
                    value,
                }),
        );
        out.extend(
            state
                .uppers
                .iter()
                .cloned()
                .map(|upper| CapabilityPremise::Within {
                    owner: Rc::clone(self),
                    upper,
                }),
        );
        if state.open_input {
            out.push(CapabilityPremise::OpenInput(Rc::clone(self)));
        }
        for (of_causes, defined) in [(false, state.defined.0), (true, state.defined.1)] {
            if defined {
                out.push(CapabilityPremise::Defined {
                    owner: Rc::clone(self),
                    of_causes,
                });
            }
        }
        out.extend(
            state
                .input_proxies
                .iter()
                // A proxy used only to route a flow is recreated by that flow.
                .filter(|proxy| {
                    state
                        .generators
                        .iter()
                        .any(|flow| flow.source.uid == proxy.uid && flow.target.uid == self.uid)
                })
                .map(|proxy| CapabilityPremise::InputProxy {
                    source: Rc::clone(self),
                    proxy: Rc::clone(proxy),
                }),
        );
        out
    }

    /// The shallower variables flowing into this one, each with the steps between ([`relate`]).
    pub(crate) fn incoming_chains(&self, solver: &Solver) -> Vec<(Rc<CapabilityVar>, Chain)> {
        self.state(solver).incoming.clone()
    }

    /// The variables this one pushes to, each with the steps between ([`relate`]).
    pub(crate) fn out_edges(&self, solver: &Solver) -> Vec<(Rc<CapabilityVar>, Chain)> {
        self.state(solver).out.clone()
    }

    /// Solver state carried by the facts stored on this variable. Pushed path sources are
    /// read in their own scopes; only the incoming and outgoing edges stored here are
    /// variable relations that move with this variable.
    pub(crate) fn walk_recorded_held(
        &self,
        solver: &Solver,
        v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor,
    ) {
        use crate::ccl::infer::solver::held::{Held, HoldsSolverState};
        let state = self.state(solver);
        for (other, chain) in state.incoming.iter().chain(&state.out) {
            v.held(Held::Capability(Rc::clone(other)));
            for step in chain.iter() {
                step.filter.walk_held(v);
            }
        }
        for item in &state.own {
            item.item.walk_held(v);
        }
        for entry in state.pushed.iter().flatten() {
            if let Pushed::Item(item, guard) = entry {
                item.item.walk_held(v);
                for step in guard.iter() {
                    step.filter.walk_held(v);
                }
            }
        }
        for upper in &state.uppers {
            upper.walk_held(v);
        }
        for catch in &state.catch_bounds {
            for ty in catch.clauses() {
                ty.walk_held(v);
            }
        }
    }

    /// All records reached by copying, including the source of each step and open input.
    pub(crate) fn walk_copy_held(
        &self,
        solver: &Solver,
        v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor,
    ) {
        use crate::ccl::infer::solver::held::Held;
        self.walk_recorded_held(solver, v);
        let state = self.state(solver);
        for dependent in &state.upper_dependents {
            v.held(Held::Capability(Rc::clone(dependent)));
        }
        for flow in &state.generators {
            flow.walk_held(v);
        }
        for (obligation, _) in &state.trait_effects {
            v.held(Held::Obligation(Rc::clone(obligation)));
        }
        for (_, chain) in state.incoming.iter().chain(&state.out) {
            for step in chain.iter() {
                v.held(Held::Capability(Rc::clone(&step.source)));
            }
        }
        for entry in state.pushed.iter().flatten() {
            match entry {
                Pushed::Item(_, guard) => {
                    for step in guard.iter() {
                        v.held(Held::Capability(Rc::clone(&step.source)));
                    }
                }
                Pushed::Open(source, guard) => {
                    v.held(Held::Capability(Rc::clone(source)));
                    if let Some(guard) = guard {
                        for step in guard.iter() {
                            v.held(Held::Capability(Rc::clone(&step.source)));
                            step.filter.walk_held(v);
                        }
                    }
                }
                Pushed::Hole(..) => {}
            }
        }
        for source in state.pushed_from.values() {
            v.held(Held::Capability(Rc::clone(source)));
        }
        for proxy in &state.input_proxies {
            v.held(Held::Capability(Rc::clone(proxy)));
        }
    }

    /// What the variables flowing into this one pushed.
    pub(crate) fn pushed(&self, solver: &Solver) -> Vec<Pushed> {
        self.state(solver)
            .pushed
            .iter()
            .flatten()
            .cloned()
            .collect()
    }

    /// Keep the incoming incidence of a copied outgoing edge. The original edge
    /// already delivered its recorded capabilities to this shared target.
    pub(crate) fn note_copied_predecessor(&self, solver: &mut Solver, source: &Rc<Self>) {
        self.state_mut(solver)
            .pushed_from
            .entry(source.uid)
            .or_insert_with(|| Rc::clone(source));
    }

    /// Carry to this copy the edges its original stores, the variables pushing into the original
    /// and what they pushed, and what it carries for deeper variables reading it, each already
    /// freshened: a copy carries its original's stored state, as a type variable's copy carries
    /// its bounds, so nothing is pushed again and nothing is recorded on the variable at an edge's
    /// other end (`crate::ccl::infer::solver::scheme`).
    #[expect(
        clippy::too_many_arguments,
        reason = "each argument is one part of the stored state a copy carries"
    )]
    pub(crate) fn carry_copied(
        self: &Rc<Self>,
        solver: &mut Solver,
        incoming: Vec<(Rc<CapabilityVar>, Chain)>,
        out: Vec<(Rc<CapabilityVar>, Chain)>,
        pushed_from: Vec<Rc<CapabilityVar>>,
        pushed: Vec<Pushed>,
        carried: Vec<Upper>,
        agreed: Vec<LocatedCapability>,
    ) {
        for (_, chain) in incoming.iter().chain(out.iter()) {
            note_try_steps(solver, chain);
        }
        let state = self.state_mut(solver);
        for upper in carried {
            if !state.carried.contains(&upper) {
                state.carried.push(upper);
            }
        }
        for capability in agreed {
            if !state
                .agreed
                .iter()
                .any(|held| held.item == capability.item && held.at == capability.at)
            {
                state.agreed.push(capability);
            }
        }
        for (source, chain) in incoming {
            if !state
                .incoming
                .iter()
                .any(|(s, c)| s.uid == source.uid && *c == chain)
            {
                state.incoming.push((source, chain));
            }
        }
        for (sink, chain) in out {
            if !state
                .out
                .iter()
                .any(|(t, c)| t.uid == sink.uid && *c == chain)
            {
                state.out.push((sink, chain));
            }
        }
        for source in pushed_from {
            state.pushed_from.entry(source.uid).or_insert(source);
        }
        for entry in pushed {
            state.record_pushed(entry);
        }
    }

    /// What this variable pushes along an edge out of it: its own capabilities and markers, and
    /// what was pushed into it.
    fn contents(self: &Rc<Self>, solver: &Solver) -> Vec<Pushed> {
        let state = self.state(solver);
        let tests = Guard::tests();
        let transformations = Guard::Transformations(Rc::clone(tests.steps()));
        let mut out: Vec<Pushed> = state
            .own
            .iter()
            .map(|c| {
                let guard = if can_subtract(&c.item) {
                    &transformations
                } else {
                    &tests
                };
                Pushed::Item(c.clone(), guard.clone())
            })
            .collect();
        if state.open_input {
            out.push(Pushed::Open(Rc::clone(self), Some(tests)));
        }
        if state.hole.is_some() {
            out.push(Pushed::Hole(Rc::clone(self), BTreeSet::new()));
        }
        out.extend(state.pushed.iter().flatten().cloned());
        out
    }

    /// Push `entry`, starting here, along every edge out of this variable.
    fn push_own(self: &Rc<Self>, solver: &mut Solver, entry: Pushed) {
        for (target, chain) in self.out_edges(solver) {
            if let Some(arrived) = entry.across(solver, &chain, &target) {
                push_into(solver, &target, arrived);
            }
        }
    }

    /// Whether nothing flows into this variable or is recorded on it.
    fn empty(&self, solver: &Solver) -> bool {
        let state = self.state(solver);
        state.incoming.is_empty()
            && state.pushed_from.is_empty()
            && state.own.is_empty()
            && state.pushed.is_empty()
    }
}

/// The set a group of capabilities states, without the depths that only inference reads.
#[expect(
    clippy::mutable_key_type,
    reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
              and a trait hashes and orders by its module path and name"
)]
pub fn set_of(vars: &mut dyn Vars, capabilities: &BTreeSet<LocatedCapability>) -> CapabilitySet {
    CapabilitySet::from_items(vars, capabilities.iter().map(|l| l.item.clone()))
}

impl CapabilitySet {
    /// Collect the listed items, applying the same normalization as for solver facts.
    pub(crate) fn from_items(
        vars: &mut dyn Vars,
        items: impl IntoIterator<Item = Capability>,
    ) -> Self {
        let mut set = Self::default();
        for item in items {
            match item {
                Capability::Requires(r) => {
                    set.requires.insert(r);
                }
                Capability::Causes(e) => {
                    set.causes.insert(e);
                }
                Capability::Param(p) => {
                    set.params.insert(p);
                }
                Capability::Every(every) => set.add_every_in(vars, every),
            }
        }
        set.normalized(vars)
    }
}

impl Capabilities {
    /// A function type that requires nothing and causes nothing.
    pub fn none() -> Capabilities {
        thread_local! {
            static NONE: Rc<Repr> = Rc::new(Repr::Clause(Box::default()));
        }
        Capabilities(NONE.with(Rc::clone))
    }

    pub fn known(set: CapabilitySet) -> Capabilities {
        Self::from_clause(CapabilityClause {
            set,
            ..Default::default()
        })
    }

    pub fn var(v: Rc<CapabilityVar>) -> Capabilities {
        let mut view = v.fixed.borrow_mut();
        let repr = view.upgrade().unwrap_or_else(|| {
            let repr = Rc::new(Repr::Var(Rc::clone(&v)));
            *view = Rc::downgrade(&repr);
            repr
        });
        Capabilities(repr)
    }

    pub fn split(accepted: Rc<CapabilityVar>, provided: Rc<CapabilityVar>) -> Capabilities {
        if Rc::ptr_eq(&accepted, &provided) {
            Self::var(accepted)
        } else {
            Self(Rc::new(Repr::Split { accepted, provided }))
        }
    }

    /// The two positions of an inferred or normalized written type.
    pub(crate) fn variable_positions(&self) -> Option<(&Rc<CapabilityVar>, &Rc<CapabilityVar>)> {
        match self.repr() {
            Repr::Var(v) => Some((v, v)),
            Repr::Split { accepted, provided } => Some((accepted, provided)),
            _ => None,
        }
    }
    /// Where incoming values contribute their actual capabilities.
    pub(crate) fn accepted_var(&self) -> Option<&Rc<CapabilityVar>> {
        self.variable_positions().map(|(accepted, _)| accepted)
    }
    /// The capabilities a consumer of this type reads.
    pub(crate) fn provided_var(&self) -> Option<&Rc<CapabilityVar>> {
        self.variable_positions().map(|(_, provided)| provided)
    }

    pub fn from_clause(clause: CapabilityClause) -> Capabilities {
        if clause.is_materialized() && clause.set.is_empty() {
            Self::none()
        } else {
            Capabilities(Rc::new(Repr::Clause(Box::new(clause))))
        }
    }

    pub(crate) fn clause(&self) -> Option<&CapabilityClause> {
        match self.repr() {
            Repr::Clause(clause) => Some(clause),
            _ => None,
        }
    }

    pub(crate) fn annotation_clause(&self) -> Option<(&CapabilityClause, chl_parser::ast::Span)> {
        let clause = self.clause()?;
        Some((clause, clause.at?))
    }

    /// What `children` unions: read now when no part is still a variable, and left to be read
    /// otherwise. Nothing, empty, is [`Capabilities::none`].
    fn of(vars: &mut dyn Vars, children: Children) -> Capabilities {
        if children.is_pending() {
            return Capabilities(Rc::new(Repr::Children(children)));
        }
        let set = children.union(vars, &mut |vars, part| part.set_in(vars));
        if set.is_empty() {
            Capabilities::none()
        } else {
            Capabilities::known(set)
        }
    }

    /// Whether copying this value only copies variable handles.
    pub(crate) fn copies_only_variables(&self) -> bool {
        match self.repr() {
            Repr::Var(_) | Repr::Split { .. } => true,
            Repr::Children(children) => children.only_variables,
            Repr::Clause(clause) => clause.is_materialized() && clause.set.is_empty(),
        }
    }

    /// Whether reading this reads a variable: it is one, or a union holding one.
    pub fn is_pending(&self) -> bool {
        matches!(
            self.repr(),
            Repr::Var(_) | Repr::Split { .. } | Repr::Children(_)
        )
    }

    /// Whether reading this set would require an instance of a quantified variable.
    pub(crate) fn has_quantified_parts(&self) -> bool {
        match self.repr() {
            Repr::Children(children) => children.quantified,
            _ => self
                .variable_positions()
                .is_some_and(|(accepted, provided)| {
                    accepted.is_quantified() || provided.is_quantified()
                }),
        }
    }

    /// [`Self::set`], answering each value `read` already holds from it, and recording each it
    /// reads: a union's parts are its children's values, so settling a tree bottom up reads
    /// each union's parts once.
    pub(crate) fn set_reading(&self, vars: &mut dyn Vars, read: &mut ReadValues) -> CapabilitySet {
        if let Some(v) = self.provided_var() {
            return v.resolved_set(vars.solver_mut());
        }
        let key = Rc::as_ptr(&self.0);
        if let Some((_, set)) = read.get(&key) {
            return set.clone();
        }
        let set = match self.repr() {
            Repr::Children(children) => {
                children.union(vars, &mut |vars, part| part.set_reading(vars, read))
            }
            _ => self.set_in(vars),
        };
        read.insert(key, (self.clone(), set.clone()));
        set
    }

    pub fn repr(&self) -> &Repr {
        &self.0
    }

    /// Whether this states nothing: what every data function's type states.
    pub fn is_none(&self, solver: &mut Solver) -> bool {
        match self.repr() {
            Repr::Var(v) | Repr::Split { provided: v, .. } => v.resolved(solver).is_empty(),
            Repr::Children(_) => self.set_in(solver).is_empty(),
            Repr::Clause(w) => w.set.is_empty() && !w.open_requires && !w.open_causes,
        }
    }

    /// Whether the clause states a requirement, an effect, or an open input.
    pub(crate) fn has_stated_items(&self, vars: &mut dyn Vars) -> bool {
        matches!(self.repr(), Repr::Clause(w) if w.open_requires || w.open_causes)
            || !self.set_in(vars).normalized(vars).is_empty()
    }

    /// A complete clause that excludes every family that could order a loop.
    /// This judgment needs no run and never guesses an unresolved input.
    pub(crate) fn cannot_order_statically(&self) -> bool {
        self.known_set().is_some_and(|set| {
            set.vars.is_empty() && !set.items().any(|item| item.may_order_by_family())
        })
    }

    /// The set this states, a variable read as what has been recorded so far.
    pub fn set_in(&self, vars: &mut dyn Vars) -> CapabilitySet {
        match self.repr() {
            Repr::Var(v) | Repr::Split { provided: v, .. } => v.resolved_set(vars.solver_mut()),
            Repr::Clause(w) => w.set.clone(),
            Repr::Children(children) => children.set(vars),
        }
    }

    /// [`Self::set_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn set(&self) -> CapabilitySet {
        self.set_in(&mut Closed::default())
    }

    pub(crate) fn causes_set(&self, vars: &mut dyn Vars) -> CapabilitySet {
        let mut set = match self.repr() {
            Repr::Var(v) | Repr::Split { provided: v, .. } => {
                v.resolved_causes_set(vars.solver_mut())
            }
            Repr::Children(children) => {
                children.union(vars, &mut |vars, part| part.causes_set(vars))
            }
            _ => self.set_in(vars),
        };
        set.requires.clear();
        set.params.retain(|p| p.of_causes);
        set.tops.retain(|top| top.of_causes);
        set
    }

    /// Each requirement and effect this states, as a capability naming no depth: a known set
    /// comes from a type already materialized, whose variables no scope here binds.
    pub fn capabilities_of(
        vars: &mut dyn Vars,
        capabilities: &Capabilities,
    ) -> Vec<LocatedCapability> {
        let set = capabilities.set_in(vars);
        set.requires
            .iter()
            .map(|r| Capability::Requires(r.clone()))
            .chain(set.causes.iter().map(|e| Capability::Causes(e.clone())))
            .chain(set.tops.iter().cloned().map(Capability::Every))
            .map(|item| LocatedCapability { item, at: None })
            .collect()
    }

    /// The level of a variable, the deepest of a union's parts, and 0 for a known set.
    pub fn level(&self, solver: &Solver) -> Level {
        match self.repr() {
            Repr::Clause(_) => 0,
            Repr::Var(v) => v.level(solver),
            Repr::Split { accepted, provided } => {
                accepted.level(solver).max(provided.level(solver))
            }
            Repr::Children(children) => children
                .parts
                .iter()
                .map(|(part, _)| part.level(solver))
                .max()
                .unwrap_or(0),
        }
    }

    /// This with each part that is not a union, a variable, a known set or written clauses,
    /// replaced by `f`'s answer, a union's parts included.
    pub fn map_leaves(&self, f: &mut dyn FnMut(&Capabilities) -> Capabilities) -> Capabilities {
        match self.repr() {
            Repr::Children(children) => Capabilities(Rc::new(Repr::Children(
                children.map_parts(&mut |part| part.map_leaves(f)),
            ))),
            Repr::Var(_) | Repr::Split { .. } | Repr::Clause(_) => f(self),
        }
    }

    /// Map a union's parts and the types each part catches.
    pub(crate) fn map_children(
        &self,
        mut f: impl FnMut(
            &Capabilities,
            Option<&[crate::ccl::Type]>,
        ) -> (Capabilities, Option<Rc<[crate::ccl::Type]>>),
    ) -> Capabilities {
        let Repr::Children(children) = self.repr() else {
            unreachable!("only a capability union has children");
        };
        Capabilities(Rc::new(Repr::Children(Children::new(
            children
                .parts
                .iter()
                .map(|(part, catches)| f(part, catches.map(Rc::as_ref)))
                .collect(),
            children.transaction.clone(),
        ))))
    }

    /// This with each variable it reads replaced by `f`'s answer, a union's parts included: a
    /// clone takes its use's copies of a definition's variables
    /// ([`crate::ccl::infer::solver::scheme`]'s `freshen_expr_type_slots`).
    pub fn map_vars(
        &self,
        f: &mut dyn FnMut(&Rc<CapabilityVar>) -> Rc<CapabilityVar>,
    ) -> Capabilities {
        match self.repr() {
            Repr::Var(v) => Capabilities::var(f(v)),
            Repr::Split { accepted, provided } => Capabilities::split(f(accepted), f(provided)),
            Repr::Children(children) => Capabilities(Rc::new(Repr::Children(
                children.map_parts(&mut |part| part.map_vars(f)),
            ))),
            Repr::Clause(_) => self.clone(),
        }
    }
}

impl Requirement {
    /// This requirement as a clause writes it, reading the variables it holds through
    /// `solver`.
    pub(crate) fn rendered(&self, vars: &mut dyn Vars) -> String {
        if let Some(r) = self.ordering() {
            let mut set = r.capabilities.set_in(vars);
            set.requires.clear();
            set.params.retain(|p| p.of_causes);
            set.tops.retain(|t| t.of_causes);
            let capabilities = Capabilities::known(set);
            if matches!(
                r.positions,
                crate::ccl::Type::Family { .. } | crate::ccl::Type::CollectionProjection(_)
            ) {
                return vars.solving(|solver| {
                    crate::ccl::chl_print::ordering_requirement(
                        &RenderCtx::new(solver),
                        &r.positions,
                        &capabilities,
                    )
                });
            }
            let positions =
                vars.solving(|solver| r.positions.rendered_in(&RenderCtx::new(solver)).to_string());
            let clause = clauses(vars, Vec::new(), &capabilities);
            let effects = clause.strip_prefix(" causes ").unwrap_or("nothing");
            return format!("OrderableIfRequiredBy({positions}, {effects})");
        }
        let out = self.0.trait_.to_string();
        if let Some(realm) = self.transaction_realm()
            && !realm.is_default_realm()
        {
            return format!("{out}({realm})");
        }
        if let Some(region) = self.footprint() {
            return format!("{out}({region})");
        }
        out
    }
}

impl fmt::Display for Requirement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&RenderCtx::detached().requirement(self))
    }
}

impl Effect {
    /// This effect as a clause writes it, reading the variables a raised type holds through
    /// `solver`.
    pub(crate) fn rendered(&self, vars: &mut dyn Vars) -> String {
        match self {
            Effect::Write(x) => format!("Write({x})"),
            Effect::WriteCell(x) => format!("WriteCell({x})"),
            Effect::Append(x) => format!("Append({x})"),
            Effect::RunTransaction => "RunTransaction".to_string(),
            Effect::AffectWorld => "AffectWorld".to_string(),
            Effect::Raise(raised) => render_raise(vars, &raised.ty),
        }
    }
}

fn render_raise(vars: &mut dyn Vars, ty: &crate::ccl::Type) -> String {
    format!(
        "Raise({})",
        vars.solving(
            |solver| crate::ccl::chl_print::Writer::default().ty_with(&RenderCtx::new(solver), ty)
        )
    )
}

impl fmt::Display for Effect {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&RenderCtx::detached().effect(self))
    }
}

impl Capability {
    /// Whether this names a variable `scope` does not bind: one whose history ends before what
    /// stands in `scope` does.
    pub fn names_outside(&self, scope: &Telescope) -> bool {
        self.variable().is_some_and(|x| !scope.contains(x))
    }

    /// The effect this causes on a place, a write of a mutable variable or an append to a feed,
    /// if it is one. No place's value type holds a function type causing one
    /// (`docs/chl-spec.md`, "Places and values").
    pub fn effect_on_a_place(&self) -> Option<&Effect> {
        match self {
            Capability::Causes(effect) if effect.variable().is_some() => Some(effect),
            _ => None,
        }
    }

    /// The variable this names: `x` in `Write(x)`, `WriteCell(x)`, `Append(x)`, `Read(x)` and
    /// `ReadCell(x)`.
    pub fn variable(&self) -> Option<&Name> {
        self.as_ref().variable()
    }
}

impl CapabilitySet {
    /// Each variable this set's capabilities name, those its tops and clause variables take
    /// away included.
    pub fn names(&self) -> Vec<&Name> {
        fn collect<'a>(item: CapabilityRef<'a>, out: &mut Vec<&'a Name>) {
            out.extend(item.variable());
            out.extend(item.key_names());
            for excluded in item.exclusions() {
                collect(excluded, out);
            }
        }
        let mut out = Vec::new();
        for item in self.item_refs() {
            collect(item, &mut out);
        }
        out
    }

    /// Visit the keys that are free in this set, in the set's binder coordinates.
    pub(crate) fn for_each_key_name(&self, mut visit: impl FnMut(&Name)) {
        self.any_key(|key| {
            visit(key);
            false
        });
    }

    pub(crate) fn any_key(&self, mut pred: impl FnMut(&Name) -> bool) -> bool {
        self.item_refs().any(|item| item.any_key(&mut pred))
    }
}

impl Capabilities {
    /// The items in a settled clause, including the listed part of a clause ending in `_`.
    pub(crate) fn stated_set(&self) -> Option<&CapabilitySet> {
        self.clause().map(|clause| &clause.set)
    }

    /// Replace the listed items of a settled clause, preserving its limits and their origin.
    pub(crate) fn with_stated_set(&self, set: CapabilitySet) -> Self {
        let clause = self.clause().expect("only a clause has stated items");
        Self::from_clause(clause.with_set(set))
    }

    /// The set a known `Capabilities` states, or `None` for a variable or written clauses.
    pub fn known_set(&self) -> Option<&CapabilitySet> {
        let clause = self.clause()?;
        clause.is_materialized().then_some(&clause.set)
    }

    /// A known set with `f` applied to each variable it names.
    pub fn map_known_names(&self, f: impl FnMut(&Name) -> Name) -> Capabilities {
        let clause = self
            .clause()
            .filter(|clause| clause.is_materialized())
            .expect("only a known set's names are mapped");
        Capabilities::from_clause(clause.map_names(f))
    }
}

impl CapabilityClause {
    /// These clauses with `f` applied to each variable they name.
    pub fn map_names(&self, mut f: impl FnMut(&Name) -> Name) -> CapabilityClause {
        let causes = self
            .set
            .causes
            .iter()
            .map(|e| e.map_names(&mut f))
            .collect();
        CapabilityClause {
            set: CapabilitySet {
                requires: self
                    .set
                    .requires
                    .iter()
                    .map(|r| r.map_terms(&mut f))
                    .collect(),
                causes,
                ..self.set.clone()
            },
            ..self.clone()
        }
        .map_except_names(f)
    }

    /// These clauses with `f` applied to each variable what their `except` takes away names.
    fn map_except_names(mut self, mut f: impl FnMut(&Name) -> Name) -> CapabilityClause {
        let mut item = |item: &Capability| item.map_names(&mut f);
        self.set.params = self
            .set
            .params
            .iter()
            .map(|p| {
                let Capability::Param(mapped) = item(&Capability::Param(p.clone())) else {
                    unreachable!();
                };
                mapped
            })
            .collect();
        self.set.tops = self
            .set
            .tops
            .iter()
            .map(|t| Every {
                except: t.except.iter().map(&mut item).collect(),
                ..t.clone()
            })
            .collect();
        self
    }

    /// Each requirement and effect the clauses list.
    pub fn items(&self) -> impl Iterator<Item = Capability> + '_ {
        self.set.items()
    }
}

impl Capability {
    /// This capability as a clause writes it, reading the variables it holds through
    /// `solver`.
    pub(crate) fn rendered(&self, vars: &mut dyn Vars) -> String {
        match self {
            Capability::Requires(r) => r.rendered(vars),
            Capability::Causes(e) => e.rendered(vars),
            Capability::Param(p) => {
                format!("{}{}", p.name_with_arguments(), p.rendered_exclusions(vars))
            }
            Capability::Every(every) => {
                format!("{}{}", every.head(), except_text(vars, &every.except))
            }
        }
    }
}

impl fmt::Display for Capability {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&RenderCtx::detached().capability(self))
    }
}

/// The clauses as a function type writes them after its codomain: ` requires …` and
/// ` causes …`, each left out when empty.
impl fmt::Display for Capabilities {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&RenderCtx::detached().clauses(Vec::new(), self))
    }
}

/// The clauses after a function type's codomain: `traits` and the context requirements in
/// one `requires` clause, then the `causes` clause (`docs/chl-spec.md`, "Writing requirements
/// and effects"). A polymorphic type passes its trait requirements as `traits`.
#[expect(
    clippy::mutable_key_type,
    reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
              and a trait hashes and orders by its module path and name"
)]
pub fn clauses(
    vars: &mut dyn Vars,
    mut traits: Vec<String>,
    capabilities: &Capabilities,
) -> String {
    let set = capabilities.set_in(vars).normalized(vars);
    traits.extend(set.requires.iter().map(|r| r.rendered(vars)));
    let mut causes: Vec<String> = set.causes.iter().map(|e| e.rendered(vars)).collect();
    // A clause's `except` takes from each of its variables and tops what lies within it, so it
    // ends the clause after the tops. One every variable takes away is the clause's, and a
    // variable or top taking away other than that stands in parentheses with its own.
    let written = capabilities.clause();
    for (of_causes, clause) in [(false, &mut traits), (true, &mut causes)] {
        let params: Vec<&ClauseParam> = set
            .params
            .iter()
            .filter(|p| p.of_causes == of_causes)
            .collect();
        // A variable a rendering has not named, which only a type printed mid-inference holds,
        // and a written clause's `_`, take nothing away.
        let unnamed: Vec<String> = if of_causes {
            set.vars.values().map(|s| format!("{:?}", s.var)).collect()
        } else {
            Vec::new()
        };
        let hole = written.is_some_and(|w| {
            if of_causes {
                w.open_causes
            } else {
                w.open_requires
            }
        });
        let whole = hole || !unnamed.is_empty();
        let shared = match params.first() {
            Some(first)
                if !whole
                    && params
                        .iter()
                        .all(|p| p.catches.is_none() && p.except == first.except) =>
            {
                first.except.clone()
            }
            _ => BTreeSet::new(),
        };
        for p in &params {
            clause.push(if p.catches.is_some() {
                let exclusions = p.rendered_exclusions(vars);
                let name = p.name_with_arguments();
                if exclusions.is_empty()
                    || (!whole && params.len() == 1 && set.tops_of(of_causes).next().is_none())
                {
                    format!("{name}{exclusions}")
                } else {
                    format!("({name}{exclusions})")
                }
            } else if p.except == shared {
                p.name_with_arguments()
            } else {
                format!(
                    "({}{})",
                    p.name_with_arguments(),
                    except_text(vars, &p.except)
                )
            });
        }
        clause.extend(unnamed);
        if hole {
            clause.push("_".to_string());
        }
        let has_variables = whole || !params.is_empty();
        let mut except = shared.clone();
        for top in set.tops_of(of_causes) {
            let name = top.head();
            let bare = Every {
                except: BTreeSet::new(),
                ..top.clone()
            };
            if !has_variables {
                clause.push(name);
                except.extend(top.except.iter().cloned());
            } else if bare.less(vars, shared.iter().cloned()) == *top {
                clause.push(name);
            } else {
                clause.push(format!("({name}{})", except_text(vars, &top.except)));
            }
        }
        if let Some(last) = clause.last_mut() {
            last.push_str(&except_text(vars, &except));
        }
    }
    let mut out = String::new();
    if !traits.is_empty() {
        out.push_str(" requires ");
        out.push_str(&traits.join(", "));
    }
    if !causes.is_empty() {
        out.push_str(" causes ");
        out.push_str(&causes.join(", "));
    }
    out
}

/// `ty` with each owner of a top its written clauses hold, `inv` in `WriteCell(inv::*)`,
/// replaced by what `f` gives for it, where it gives one: a Module type's `Module::*` by the
/// parameter it types, and a qualifier by the run it reaches once a run of its module is
/// created.
pub fn replace_owners(ty: &mut crate::ccl::Type, f: &impl Fn(&Owner) -> Option<Owner>) {
    fn in_item(item: &Capability, f: &impl Fn(&Owner) -> Option<Owner>) -> Capability {
        match item {
            Capability::Every(top) => Capability::Every(in_top(top, f)),
            item => item.clone(),
        }
    }
    fn in_top(top: &Every, f: &impl Fn(&Owner) -> Option<Owner>) -> Every {
        Every {
            owner: top
                .owner
                .as_ref()
                .map(|o| f(o).unwrap_or_else(|| o.clone())),
            except: top.except.iter().map(|e| in_item(e, f)).collect(),
            ..top.clone()
        }
    }
    if let crate::ccl::Type::Fun { capabilities, .. } = ty
        && let Some((written, _)) = capabilities.annotation_clause()
    {
        let mut written = written.clone();
        written.set.tops = written.set.tops.iter().map(|t| in_top(t, f)).collect();
        written.set.params = written
            .set
            .params
            .iter()
            .map(|p| ClauseParam {
                except: p.except.iter().map(|e| in_item(e, f)).collect(),
                ..p.clone()
            })
            .collect();
        *capabilities = Capabilities::from_clause(written);
    }
    ty.walk_children_mut(|child| replace_owners(child, f));
}

/// `ty` as a module's interface writes it, with its own state as `Module::*`: each `ReadCell(x)`
/// and `WriteCell(x)` whose `x` is `own`, a variable no other module can name, and each top over
/// a run the module declares, which no other module can name either
/// (`docs/chl-spec.md`, "9.14 Checking a module on its own").
pub fn own_state_as_module(ty: &mut crate::ccl::Type, own: &impl Fn(&Name) -> bool) {
    use crate::ccl::infer::solver::held::{HeldRewriter, rewrite_held_term};

    struct ModuleState<'a, F> {
        own: &'a F,
        memo: crate::ccl::ccl_utils::PredMemo,
    }

    impl<F: Fn(&Name) -> bool> ModuleState<'_, F> {
        fn top(&self, item: CapabilityRef<'_>) -> Option<Every> {
            match item {
                CapabilityRef::Causes(Effect::WriteCell(x)) if (self.own)(&x.root) => {
                    Some(Family::WriteCell.owned_top(Owner::Module))
                }
                CapabilityRef::Requires(r)
                    if *r.trait_() == Trait::read_cell()
                        && r.footprint().is_some_and(|region| (self.own)(&region.root)) =>
                {
                    Some(Family::ReadCell.owned_top(Owner::Module))
                }
                CapabilityRef::Every(top)
                    if matches!(top.owner, Some(Owner::Home(Home::Run(_)))) =>
                {
                    Some(Every {
                        owner: Some(Owner::Module),
                        ..top.clone()
                    })
                }
                _ => None,
            }
        }

        fn clause(&self, caps: &Capabilities) -> Option<Capabilities> {
            match caps.repr() {
                Repr::Clause(clause)
                    if clause.set.item_refs().any(|item| self.top(item).is_some()) =>
                {
                    let set = clause.set.map_items(|item| {
                        self.top(item)
                            .map_or_else(|| item.owned(), Capability::Every)
                    });
                    Some(Capabilities::from_clause(clause.with_set(set)))
                }
                Repr::Children(children) => {
                    let mut changed = false;
                    let children = children.map_parts(&mut |part| match self.clause(part) {
                        Some(mapped) => {
                            changed = true;
                            mapped
                        }
                        None => part.clone(),
                    });
                    changed.then(|| Capabilities(Rc::new(Repr::Children(children))))
                }
                _ => None,
            }
        }
    }

    impl<F: Fn(&Name) -> bool> HeldRewriter for ModuleState<'_, F> {
        fn type_node(&mut self, ty: &mut crate::ccl::Type) -> bool {
            if let crate::ccl::Type::Fun { capabilities, .. } = ty
                && let Some(mapped) = self.clause(capabilities)
            {
                *capabilities = mapped;
                true
            } else {
                false
            }
        }

        fn capability_fact(&mut self, item: &mut Capability) -> bool {
            if let Some(top) = self.top(item.as_ref()) {
                *item = Capability::Every(top);
                true
            } else {
                false
            }
        }

        fn held_term(&mut self, term: &mut dyn crate::ccl::ty::TermHolder) -> bool {
            let memo = self.memo.clone();
            rewrite_held_term(&memo, term, |term| term.rewrite_held(self))
        }
    }

    ty.rewrite_held(&mut ModuleState {
        own,
        memo: Default::default(),
    });
}

impl Capabilities {
    /// Walk a node's capability annotation, including the operands of a union.
    pub(crate) fn walk_expression_held(
        &self,
        v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor,
    ) {
        self.walk_held_at(v, true);
    }

    fn walk_held_at(
        &self,
        v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor,
        expression: bool,
    ) {
        use crate::ccl::infer::solver::held::Held;
        if (expression && !v.enter_expression_capabilities(self)) || !v.enter_capabilities(self) {
            return;
        }
        match self.repr() {
            Repr::Clause(clause) => clause.set.walk_held(v),
            Repr::Var(var) => v.held(Held::Capability(Rc::clone(var))),
            Repr::Split { accepted, provided } => {
                v.held(Held::Capability(Rc::clone(accepted)));
                v.held(Held::Capability(Rc::clone(provided)));
            }
            Repr::Children(children) => {
                for (part, catches) in children.parts.iter() {
                    part.walk_held_at(v, expression);
                    for ty in catches.iter().flat_map(|c| c.iter()) {
                        ty.walk_held(v);
                    }
                }
                if let Some(required) = &children.transaction {
                    required.walk_held(v);
                }
            }
        }
    }
}

impl HoldsSolverState for Capabilities {
    fn walk_held(&self, v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor) {
        self.walk_held_at(v, false);
    }
    fn rewrite_held(&mut self, m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter) -> bool {
        let mut changed = false;
        if let Some(replaced) = m.capabilities(self) {
            // Capability equality deliberately ignores raised types and ordering operands.
            // Replacing the allocation can still replace the run's state held in those parts.
            changed = !Rc::ptr_eq(&replaced.0, &self.0);
            *self = replaced;
        }
        let rewritten = match self.repr() {
            Repr::Var(var) => m
                .capability_variable(var)
                .filter(|to| !Rc::ptr_eq(var, to))
                .map(Capabilities::var),
            Repr::Split { accepted, provided } => {
                let a = m
                    .capability_variable(accepted)
                    .unwrap_or_else(|| Rc::clone(accepted));
                let d = m
                    .capability_variable(provided)
                    .unwrap_or_else(|| Rc::clone(provided));
                (!Rc::ptr_eq(accepted, &a) || !Rc::ptr_eq(provided, &d))
                    .then(|| Capabilities::split(a, d))
            }
            Repr::Clause(clause) => {
                let mut clause = clause.as_ref().clone();
                clause
                    .set
                    .rewrite_held(m)
                    .then(|| Capabilities::from_clause(clause))
            }
            Repr::Children(children) => children
                .rewrite_parts(m)
                .map(|children| Capabilities(Rc::new(Repr::Children(children)))),
        };
        if let Some(rewritten) = rewritten {
            *self = rewritten;
            changed = true;
        }
        changed
    }
}

impl HoldsSolverState for ClauseParam {
    fn walk_held(&self, v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor) {
        self.except.walk_held(v);
        for ty in self.catches.iter().flat_map(|flow| flow.types()) {
            ty.walk_held(v);
        }
    }

    fn rewrite_held(&mut self, m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter) -> bool {
        let mut changed = m.type_parameter(&mut self.param) | self.except.rewrite_held(m);
        if let Some(flow) = &mut self.catches {
            for ty in Rc::make_mut(flow).types_mut() {
                changed |= ty.rewrite_held(m);
            }
        }
        changed
    }
}

impl HoldsSolverState for Capability {
    fn walk_held(&self, v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor) {
        self.as_ref().walk_held(v);
    }

    fn rewrite_held(&mut self, m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter) -> bool {
        match self {
            Capability::Requires(r) => r.rewrite_held(m),
            Capability::Causes(Effect::Raise(raised)) => raised.ty.rewrite_held(m),
            Capability::Every(e) => e.except.rewrite_held(m),
            Capability::Param(p) => p.rewrite_held(m),
            Capability::Causes(_) => false,
        }
    }
}

impl HoldsSolverState for BTreeSet<Capability> {
    fn walk_held(&self, v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor) {
        for item in self {
            item.walk_held(v);
        }
    }

    fn rewrite_held(&mut self, m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter) -> bool {
        let mut changed = false;
        *self = std::mem::take(self)
            .into_iter()
            .map(|mut item| {
                changed |= item.rewrite_held(m);
                item
            })
            .collect();
        changed
    }
}

impl HoldsSolverState for CapabilitySet {
    fn walk_held(&self, v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor) {
        use crate::ccl::infer::solver::held::Held;
        for item in self.item_refs() {
            item.walk_held(v);
        }
        for var in self.vars.values() {
            v.held(Held::Capability(Rc::clone(&var.var)));
        }
    }

    /// The variables a set names, [`CapabilitySet::vars`], are kept: only a rendering collects
    /// them, after its run has settled what it renders.
    fn rewrite_held(&mut self, m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter) -> bool {
        let mut changed = false;
        self.requires = std::mem::take(&mut self.requires)
            .into_iter()
            .map(|mut r| {
                changed |= r.rewrite_held(m);
                r
            })
            .collect();
        self.causes = std::mem::take(&mut self.causes)
            .into_iter()
            .map(|e| match e {
                Effect::Raise(mut raised) => {
                    changed |= raised.ty.rewrite_held(m);
                    Effect::Raise(raised)
                }
                e => e,
            })
            .collect();
        self.params = std::mem::take(&mut self.params)
            .into_iter()
            .map(|mut p| {
                changed |= p.rewrite_held(m);
                p
            })
            .collect();
        self.tops = std::mem::take(&mut self.tops)
            .into_iter()
            .map(|mut top| {
                changed |= top.except.rewrite_held(m);
                top
            })
            .collect();
        let old = std::mem::take(&mut self.vars);
        for (_, source) in old {
            let mut source = source;
            changed |= rewrite_capability_identity(&mut source.var, m);
            CapabilitySource::insert(&mut self.vars, &source.var, source.at_position);
        }
        changed
    }
}

impl HoldsSolverState for Requirement {
    fn walk_held(&self, v: &mut dyn crate::ccl::infer::solver::held::HeldVisitor) {
        use crate::ccl::infer::solver::held::Held;
        if let Some(order) = self.ordering() {
            v.held(Held::Ordering(self.clone()));
            if !v.enter_ordering(self) {
                return;
            }
            self.0.walk_held(v);
            order.positions.walk_held(v);
            if let Some(iter) = &order.iter {
                iter.walk_held(v);
            }
            if v.enter_effect_set(&order.capabilities) {
                order.capabilities.walk_held(v);
            }
            for assumption in &order.assumptions {
                assumption.walk_held(v);
            }
        } else {
            self.0.walk_held(v);
        }
    }
    fn rewrite_held(&mut self, m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter) -> bool {
        let mut changed = Rc::make_mut(&mut self.0).rewrite_held(m);
        if self.ordering().is_some() {
            if let Some(replaced) = m.ordering(self) {
                *self = replaced;
                return true;
            }
            changed |= self.rewrite_ordering_parts(m);
        }
        changed
    }
}

impl Requirement {
    /// Rewrite what this ordering requirement holds, the parts a walk enters: its positions,
    /// its source's type, its capabilities and its assumptions
    /// ([`crate::ccl::infer::solver::held::HoldsSolverState::rewrite_held`]). Whether any changed.
    pub(crate) fn rewrite_ordering_parts(
        &mut self,
        m: &mut dyn crate::ccl::infer::solver::held::HeldRewriter,
    ) -> bool {
        use crate::ccl::infer::solver::held::HoldsSolverState;
        let Some(order) = self.ordering() else {
            return false;
        };
        let mut order = (**order).clone();
        let mut changed = order.positions.rewrite_held(m);
        if let Some(iter) = &mut order.iter {
            changed |= iter.rewrite_held(m);
        }
        if let Some(effects) = m.effect_set(&order.capabilities) {
            order.capabilities = effects;
            changed = true;
        }
        changed |= order.capabilities.rewrite_held(m);
        for assumption in &mut order.assumptions {
            let mut rewritten = (**assumption).clone();
            if rewritten.rewrite_held(m) {
                *assumption = Rc::new(rewritten);
                changed = true;
            }
        }
        if changed {
            self.1 = RequirementOperands::Ordering(Rc::new(order));
        }
        changed
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn module_state_projection_preserves_clause_parameters() {
        use crate::ccl::{BaseType, Type, ty::TypeParam};

        let stock = Name::fresh("stock");
        let parameter = ClauseParam::whole(TypeParam::declared("E"), true);
        let int = Type::Base(BaseType::Int);
        let mut ty =
            Type::fun(int.clone(), int).with_capabilities(Capabilities::known(CapabilitySet {
                causes: [
                    Effect::WriteCell(stock.clone().into()),
                    Effect::RunTransaction,
                ]
                .into(),
                params: [parameter.clone()].into(),
                ..Default::default()
            }));

        own_state_as_module(&mut ty, &|name| name == &stock);

        let Type::Fun { capabilities, .. } = ty else {
            panic!("expected a function type");
        };
        let set = capabilities
            .known_set()
            .expect("expected a capability clause");
        assert_eq!(set.params, [parameter].into());
        assert_eq!(set.causes, [Effect::RunTransaction].into());
        assert_eq!(
            set.tops,
            [Family::WriteCell.owned_top(Owner::Module)].into()
        );
    }

    #[test]
    fn module_state_projection_preserves_capability_relations() {
        use crate::ccl::infer::solver::PolyScheme;
        use crate::ccl::{BaseType, Type};

        let mut solver = Solver::new();
        let stock = Name::fresh("stock");
        let scope = Telescope::empty().extended(stock.clone());
        let source = CapabilityVar::fresh(&mut solver, 1, &scope);
        let target = CapabilityVar::fresh(&mut solver, 1, &scope);
        let write = Capability::Causes(Effect::WriteCell(stock.clone().into()));
        source.record(
            &mut solver,
            LocatedCapability {
                item: write.clone(),
                at: None,
            },
        );
        let kind = crate::ccl::ty::FunKindVar::fresh(&mut solver, 1, &scope);
        target.flows_from(
            &mut solver,
            &source,
            Filter {
                except: [write.clone()].into(),
                when_data: Some(kind),
                ..Default::default()
            },
        );
        let function = Type::fun(Type::Base(BaseType::Int), Type::Base(BaseType::Int))
            .with_capabilities(Capabilities::var(target));
        let scheme = PolyScheme::poly(0, function)
            .generalize(&mut solver)
            .polymorphic;
        let parameters = scheme.capability_scheme.parameters.clone();
        let mut ty = Type::Poly(scheme);

        own_state_as_module(&mut ty, &|name| name == &stock);

        let Type::Poly(poly) = ty else {
            panic!("expected a scheme")
        };
        assert_eq!(poly.capability_scheme.parameters, parameters);
        assert!(poly.capability_scheme.premises.iter().any(|p| matches!(
            p, CapabilityPremise::Contains { value, .. }
                if value.item == Capability::Every(Family::WriteCell.owned_top(Owner::Module))
        )));
        assert!(poly.capability_scheme.premises.iter().any(|p| matches!(
            p, CapabilityPremise::Flows(flow) if flow.filter.except.contains(&write)
        )));
    }

    #[test]
    fn open_input_keeps_only_minimal_alternative_tests() {
        let solver = &mut Solver::new();
        let mut state = CapabilityState::default();
        let input = CapabilityVar::fresh(solver, 0, &Telescope::empty());
        let mut test = || Step {
            source: CapabilityVar::fresh(solver, 0, &Telescope::empty()),
            filter: Filter::default(),
            key_scope: Telescope::empty(),
        };
        let a = test();
        let b = test();
        let c = test();
        let path =
            |steps: Vec<Step>| Pushed::Open(Rc::clone(&input), Some(Guard::Tests(steps.into())));
        assert!(state.record_pushed(path(vec![a.clone(), b.clone()])));
        assert!(state.record_pushed(path(vec![a.clone(), c.clone()])));
        assert!(state.record_pushed(path(vec![b.clone(), c.clone()])));
        assert!(state.record_pushed(path(vec![a.clone()])));
        assert!(!state.record_pushed(path(vec![a, b, c])));
        assert_eq!(state.pushed.iter().flatten().count(), 2);
        assert!(state.record_pushed(path(vec![])));
        assert_eq!(state.pushed.iter().flatten().count(), 1);
    }

    #[test]
    fn empty_known_capabilities_share_the_canonical_value() {
        let empty = Capabilities::known(CapabilitySet::default());
        assert!(Rc::ptr_eq(&empty.0, &Capabilities::none().0));
    }

    #[test]
    fn a_capability_variable_shares_its_live_value() {
        let solver = &mut Solver::new();
        let variable = CapabilityVar::fresh(solver, 0, &Telescope::empty());
        let first = Capabilities::var(Rc::clone(&variable));
        let second = Capabilities::var(Rc::clone(&variable));
        assert!(Rc::ptr_eq(&first.0, &second.0));

        let old = Rc::downgrade(&first.0);
        drop(first);
        drop(second);
        assert!(old.upgrade().is_none());

        let recreated = Capabilities::var(Rc::clone(&variable));
        assert!(matches!(recreated.repr(), Repr::Var(v) if Rc::ptr_eq(v, &variable)));
        let other = Capabilities::var(CapabilityVar::fresh(solver, 0, &Telescope::empty()));
        assert!(!Rc::ptr_eq(&recreated.0, &other.0));
    }

    #[test]
    fn a_capability_wrapper_does_not_reserve_space_for_a_set() {
        assert_eq!(size_of::<Capabilities>(), size_of::<usize>());
        assert!(size_of::<Repr>() < size_of::<CapabilitySet>());
    }

    #[test]
    fn child_parts_store_short_uncaught_unions_inline() {
        assert!(size_of::<ChildParts>() <= size_of::<Vec<ChildPart>>());

        let solver = &mut Solver::new();
        let first = Capabilities::var(CapabilityVar::fresh(solver, 0, &Telescope::empty()));
        let second = Capabilities::var(CapabilityVar::fresh(solver, 0, &Telescope::empty()));
        let short = [(first.clone(), None), (second.clone(), None)];
        let children = Children::new(
            short.into_iter().collect(),
            Some(Rc::new(Requirement::transaction_of_domain(
                &crate::ccl::Type::default_txn_for_tests(),
            ))),
        );
        assert!(matches!(children.parts, ChildParts::Inline(_)));

        let union = Capabilities(Rc::new(Repr::Children(children)));
        let caught = union.map_children(|part, _| {
            let catches = (part == &first).then(|| Rc::from([crate::ccl::Type::Hole]));
            (part.clone(), catches)
        });
        let Repr::Children(children) = caught.repr() else {
            unreachable!("mapping a union preserves the union");
        };
        assert!(children.transaction.is_some());
        assert!(!caught.copies_only_variables());
        assert!(matches!(children.parts, ChildParts::Boxed(_)));
        let mut parts = children.parts.iter();
        assert_eq!(
            parts.next(),
            Some((&first, Some(&Rc::from([crate::ccl::Type::Hole]))))
        );
        assert_eq!(parts.next(), Some((&second, None)));
        assert_eq!(parts.next(), None);
    }

    /// Context requirements order by supplier, so a `requires` clause lists the transaction,
    /// then the run's input, then the reads; and a term argument is written in parentheses.
    #[test]
    fn a_written_ordering_requirement_has_no_run_decision() {
        let requirement = Requirement::written_orderable_if_required_by(
            crate::ccl::Type::Base(crate::ccl::BaseType::Int),
            Capabilities::none(),
        );
        assert_eq!(
            requirement.ordering().unwrap().decision(&Closed::default()),
            None
        );
        assert!(requirement.is_satisfied(&mut Closed::default()));
    }

    #[test]
    fn widening_a_barrier_unsettles_a_catch_read_before() {
        use crate::ccl::infer_var::{Bound, test_barrier};
        let solver = &mut Solver::new();
        let int = crate::ccl::Type::Base(crate::ccl::BaseType::Int);
        let string = crate::ccl::Type::Base(crate::ccl::BaseType::String);
        let barrier = test_barrier(
            solver,
            Rc::from(Vec::<Name>::new()),
            vec![Bound::conc(int.clone())],
            vec![],
        );
        let scope = Telescope::empty();
        let source = CapabilityVar::fresh(solver, 0, &scope);
        let catch = Rc::new(Catch::new(NodeId::PLACEHOLDER, vec![int.clone()]));
        let filter = || Filter {
            catches: Some(Rc::clone(&catch)),
            ..Filter::default()
        };
        let downstream = CapabilityVar::fresh(solver, 0, &scope);
        downstream.flows_from(solver, &source, filter());
        let raised = LocatedCapability {
            item: Capability::Causes(Effect::Raise(Raised::at(
                NodeId::PLACEHOLDER,
                crate::ccl::Type::Infer(Rc::clone(&barrier)),
            ))),
            at: None,
        };
        source.record(solver, raised.clone());
        assert!(!downstream.resolved(solver).contains(&raised));
        barrier
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(string));
        let fresh = CapabilityVar::fresh(solver, 0, &scope);
        fresh.flows_from(solver, &source, filter());
        assert!(fresh.resolved(solver).contains(&raised));
        assert_eq!(downstream.resolved(solver), fresh.resolved(solver));
    }

    #[test]
    fn a_union_names_and_renames_its_known_part() {
        let solver = &mut Solver::new();
        let y = Name::from("y");
        let known = Capabilities::known(set_of(solver, &items_at([write("y")])));
        let var = Capabilities::var(CapabilityVar::fresh(solver, 0, &Telescope::empty()));
        let union = of_parts_in(solver, &[&var, &known]);
        assert!(union.names(&y));
        let renamed = union.mapped(
            &|n| {
                Some(if *n == y {
                    Name::from("z").into()
                } else {
                    n.clone().into()
                })
            },
            &|name| Some(EvaluatedKey::Value(name.clone())),
        );
        assert!(
            renamed
                .set_in(solver)
                .causes
                .contains(&Effect::Write(Name::from("z").into()))
        );
        assert!(!renamed.names(&y));
    }

    #[test]
    fn context_requirements_order_by_supplier() {
        let x = Name::from("x");
        let mut requirements = [
            Requirement::read(x),
            Requirement::observe_world(),
            Requirement::transaction_of_domain(&crate::ccl::Type::default_txn_for_tests()),
        ];
        requirements.sort();
        let written: Vec<String> = requirements.iter().map(ToString::to_string).collect();
        assert_eq!(written, ["Transaction", "ObserveWorld", "Read(x)"]);
    }

    /// A block's discharge states `Transaction(𝐵)`, so a transaction requirement whose realm is a
    /// variable crossing it takes `𝐵` and is discharged ([`Step::relate_discharged`]).
    #[test]
    fn a_discharge_fixes_the_realm_of_a_requirement_crossing_it() {
        use crate::ccl::Type;
        use crate::ccl::infer::solver::fresh_var;
        let solver = &mut Solver::new();
        let realm = fresh_var(solver, 1);
        let scope = Telescope::empty();
        let source = CapabilityVar::fresh(solver, 1, &scope);
        let transaction = CapabilityVar::fresh(solver, 1, &scope);
        let required = Requirement::transaction_in(&realm);
        let default_realm =
            Type::Nominal(crate::ccl::nominal::default_realm_for_tests(), Vec::new());
        let default_transaction = Requirement::transaction_in(&default_realm);
        source.record(
            solver,
            LocatedCapability {
                item: Capability::Requires(required.clone()),
                at: None,
            },
        );
        transaction.flows_from(
            solver,
            &source,
            Filter {
                discharges: [default_transaction.clone()].into(),
                ..Filter::default()
            },
        );
        assert!(transaction.resolved(solver).is_empty());
        assert_eq!(required.resolved_types(solver).to_string(), "Transaction");
        assert_eq!(
            source
                .resolved_set(solver)
                .with_types_resolved(solver)
                .requires,
            [default_transaction].into()
        );
    }

    #[test]
    fn a_context_top_passes_only_the_transaction_operands_it_admits() {
        let solver = &mut Solver::new();
        let context = Every::of_direction(false);
        let default = Capability::Requires(Requirement::transaction_of_domain(
            &crate::ccl::Type::default_txn_for_tests(),
        ));
        let at = |item| LocatedCapability { item, at: None };
        let all = Filter::supplied_through(&context).unwrap();
        assert!(all.admits(solver, &at(default.clone())));
        assert!(!all.admits(
            solver,
            &at(Capability::Requires(Requirement::observe_world()))
        ));
        assert!(!all.admits(solver, &at(write("x"))));
        let other_realms = context.less(solver, [default.clone()]);
        let some = Filter::supplied_through(&other_realms).unwrap();
        assert!(!some.admits(solver, &at(default)));
        let none = context.less(solver, [top(Family::Transaction)]);
        assert!(Filter::supplied_through(&none).is_none());
    }

    fn write(x: &str) -> Capability {
        Capability::Causes(Effect::Write(Name::from(x).into()))
    }

    fn top(family: Family) -> Capability {
        Capability::Every(family.top())
    }

    fn effect() -> Every {
        Every::of_direction(true)
    }

    /// The clauses `items` print as, normalized.
    fn printed(solver: &mut Solver, items: impl IntoIterator<Item = Capability>) -> String {
        let set = set_of(solver, &items_at(items));
        clauses(solver, Vec::new(), &Capabilities::known(set))
    }

    #[expect(
        clippy::mutable_key_type,
        reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
                  and a trait hashes and orders by its module path and name"
    )]
    fn items_at(items: impl IntoIterator<Item = Capability>) -> BTreeSet<LocatedCapability> {
        items
            .into_iter()
            .map(|item| LocatedCapability { item, at: None })
            .collect()
    }

    #[test]
    fn a_shared_sink_keeps_distinct_raise_origins_but_unifies_copies_of_one_origin() {
        let solver = &mut Solver::new();
        let first = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        let second = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        let sink = CapabilityVar::fresh(solver, 0, &Telescope::empty());
        sink.flows_from(solver, &first, Filter::default());
        sink.flows_from(solver, &second, Filter::default());
        let ty = crate::ccl::Type::Base(crate::ccl::BaseType::Int);
        let a = Raised::at(NodeId::fresh(), ty.clone());
        let b = Raised::at(NodeId::fresh(), ty.clone());
        let inner_use = NodeId::fresh();
        let outer_use = NodeId::fresh();
        let copy = |r: &Raised| {
            r.instantiated(ty.clone(), Some(inner_use))
                .instantiated(ty.clone(), Some(outer_use))
        };
        let record = |solver: &mut Solver, into: &Rc<CapabilityVar>, r: Raised| {
            into.record(
                solver,
                LocatedCapability {
                    item: Capability::Causes(Effect::Raise(r)),
                    at: None,
                },
            );
        };
        record(solver, &first, copy(&a));
        record(solver, &second, copy(&a));
        record(solver, &second, copy(&b));
        let raises = sink
            .resolved(solver)
            .into_iter()
            .filter_map(|located| match located.item {
                Capability::Causes(Effect::Raise(raised)) => Some(raised.key()),
                _ => None,
            })
            .collect::<BTreeSet<_>>();
        assert_eq!(raises, [copy(&a).key(), copy(&b).key()].into());
    }

    #[test]
    fn a_written_position_provides_its_declaration_and_checks_its_actual_value() {
        let solver = &mut Solver::new();
        let scope = Telescope::empty().extended(Name::from("x"));
        let actual = CapabilityVar::fresh(solver, 0, &scope);
        let declared = CapabilityVar::fresh(solver, 0, &scope);
        let position = Capabilities::split(Rc::clone(&actual), Rc::clone(&declared));
        let downstream = CapabilityVar::fresh(solver, 0, &scope);
        let appended = LocatedCapability {
            item: write("x"),
            at: None,
        };
        actual.bound_above(
            solver,
            Upper {
                allowed: Capabilities::var(Rc::clone(&declared)),
                of_requires: true,
                of_causes: true,
                forbidden: Default::default(),
                blame: Blame::Written(chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0)),
            },
        );
        downstream.flows_from(solver, position.provided_var().unwrap(), Filter::default());
        position
            .accepted_var()
            .unwrap()
            .record(solver, appended.clone());
        assert!(actual.resolved(solver).contains(&appended));
        assert!(declared.resolved(solver).is_empty());
        assert!(downstream.resolved(solver).is_empty());
        let exceeded = exceeded_uppers(solver, CapabilityCheckpoint::default());
        assert_eq!(exceeded.len(), 1);
        assert_eq!(exceeded[0].capability, appended);
        let checkpoint = CapabilityCheckpoint::of(solver);
        assert!(exceeded_uppers(solver, checkpoint).is_empty());
        // Changing the allowed variable after receiving the actual
        // contribution satisfies the existing check, without reemission.
        declared.record(solver, appended.clone());
        assert!(exceeded_uppers(solver, CapabilityCheckpoint::default()).is_empty());
        assert!(downstream.resolved(solver).contains(&appended));
    }

    #[test]
    fn a_fixed_capability_subset_delivers_its_typed_raise_constraint() {
        use crate::ccl::{BaseType, InferVar, Type};
        let solver = &mut Solver::new();
        let actual = CapabilityVar::fresh(solver, 0, &Telescope::empty());
        let exception = InferVar::fresh(solver, 0);
        actual.bound_above(
            solver,
            Upper {
                allowed: Capabilities::known(CapabilitySet {
                    causes: [Effect::Raise(Raised::at(
                        NodeId::fresh(),
                        Type::Infer(Rc::clone(&exception)),
                    ))]
                    .into(),
                    ..Default::default()
                }),
                of_causes: true,
                of_requires: false,
                forbidden: Default::default(),
                blame: Blame::Signature(None),
            },
        );
        let int = Type::Base(BaseType::Int);
        actual.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::Raise(Raised::at(NodeId::fresh(), int.clone()))),
                at: None,
            },
        );
        assert!(
            exception
                .bounds(solver)
                .lower()
                .iter()
                .any(|bound| bound.ty == int)
        );
        assert!(exceeded_uppers(solver, CapabilityCheckpoint::default()).is_empty());
    }

    #[rstest::rstest]
    #[case::positive(true)]
    #[case::negative(false)]
    fn extrusion_preserves_the_two_roles_of_a_written_position(#[case] positive: bool) {
        use crate::ccl::{BaseType, Type};
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let actual = CapabilityVar::fresh(solver, 1, &scope);
        let provided = CapabilityVar::fresh(solver, 1, &scope);
        let int = Type::Base(BaseType::Int);
        let ty = Type::fun(int.clone(), int).with_capabilities(Capabilities::split(
            Rc::clone(&actual),
            Rc::clone(&provided),
        ));
        let proxy = crate::ccl::infer::solver::constrain::extrude(solver, &ty, positive, 0);
        let Type::Fun { capabilities, .. } = proxy else {
            panic!()
        };
        let (a, d) = capabilities.variable_positions().unwrap();
        let declared = LocatedCapability {
            item: Capability::Causes(Effect::AffectWorld),
            at: None,
        };
        provided.record(solver, declared.clone());
        let incoming = LocatedCapability {
            item: Capability::Causes(Effect::RunTransaction),
            at: None,
        };
        a.record(solver, incoming.clone());
        assert!(actual.resolved(solver).contains(&incoming));
        assert!(d.resolved(solver).contains(&declared));
        assert!(!d.resolved(solver).contains(&incoming));
        assert!(!actual.resolved(solver).contains(&declared));
    }

    /// A bound stating one `Raise(Int)`, the clause a `def`'s `causes only Raise(Int)` writes.
    fn raise_bound(int: &crate::ccl::Type) -> Upper {
        Upper {
            allowed: Capabilities::known(CapabilitySet {
                causes: [Effect::Raise(Raised::at(NodeId::fresh(), int.clone()))].into(),
                ..CapabilitySet::default()
            }),
            of_requires: false,
            of_causes: true,
            forbidden: BTreeSet::new(),
            blame: Blame::Clause(chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0)),
        }
    }

    /// Whether the inference variable `ty` is bounded above by `bound`.
    fn bounded_by(solver: &Solver, ty: &crate::ccl::Type, bound: &crate::ccl::Type) -> bool {
        let crate::ccl::Type::Infer(v) = ty else {
            panic!("an inference variable")
        };
        v.bounds(solver).upper().iter().any(|b| b.ty == *bound)
    }

    /// An exception meeting a bound that states one `Raise` is bounded by the stated type as it
    /// arrives, so its type is decided before anything generalizes it.
    #[test]
    fn a_raise_meeting_a_bound_is_bounded_by_the_stated_type() {
        use crate::ccl::{BaseType, InferVar, Type};
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let bounded = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        bounded.bound_above(solver, raise_bound(&int));
        let ty = Type::Infer(InferVar::fresh(solver, 1));
        bounded.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::Raise(Raised::at(NodeId::fresh(), ty.clone()))),
                at: None,
            },
        );
        assert!(bounded_by(solver, &ty, &int));
        assert!(exceeded_uppers(solver, Default::default()).is_empty());
    }

    /// An exception whose type is not below the one a bound states fails its relation, and that
    /// failure is the error reported for it: the check of the bound leaves it.
    #[test]
    fn a_raise_failing_its_relation_is_reported_by_the_failure() {
        use crate::ccl::{BaseType, Type};
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let bounded = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        bounded.bound_above(solver, raise_bound(&int));
        let raised = LocatedCapability {
            item: Capability::Causes(Effect::Raise(Raised::at(
                NodeId::fresh(),
                Type::Base(BaseType::String),
            ))),
            at: None,
        };
        bounded.record(solver, raised.clone());
        let failed = failed_relations(solver);
        assert_eq!(failed.len(), 1);
        assert_eq!(failed[0].capability, raised);
        assert!(matches!(failed[0].error, ConstrainError::Mismatch { .. }));
        assert!(exceeded_uppers(solver, Default::default()).is_empty());
    }

    /// A shallower variable flowing into a deeper one pushes to the deeper one's proxy at its
    /// level, which carries the deeper one's bound: the bound relates what the shallower one
    /// holds when the edge is drawn, and what arrives there after.
    #[test]
    fn a_bound_relates_what_reaches_a_shallower_variable_flowing_into_it() {
        use crate::ccl::{BaseType, InferVar, Type};
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let shallower = CapabilityVar::fresh(solver, 0, &Telescope::empty());
        let deeper = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        deeper.bound_above(solver, raise_bound(&int));
        let raise = |solver: &mut Solver, ty: &Type| {
            shallower.record(
                solver,
                LocatedCapability {
                    item: Capability::Causes(Effect::Raise(Raised::at(
                        NodeId::fresh(),
                        ty.clone(),
                    ))),
                    at: None,
                },
            );
        };
        let before = Type::Infer(InferVar::fresh(solver, 0));
        raise(solver, &before);
        deeper.flows_from(solver, &shallower, Filter::default());
        assert!(bounded_by(solver, &before, &int));
        let after = Type::Infer(InferVar::fresh(solver, 0));
        raise(solver, &after);
        assert!(bounded_by(solver, &after, &int));
    }

    /// Opening a variable's input unsettles an ordering requirement over it, so a union of a
    /// node's children that dropped the requirement as satisfied is read again after.
    #[test]
    fn opening_an_input_unsettles_a_union_read_before() {
        let solver = &mut Solver::new();
        let input = CapabilityVar::fresh(solver, 0, &Telescope::empty());
        let holder = CapabilityVar::fresh(solver, 0, &Telescope::empty());
        let order = Requirement::orderable_if_required_by(
            solver,
            crate::ccl::Type::Hole,
            Capabilities::var(Rc::clone(&input)),
            NodeId::PLACEHOLDER,
            NodeId::PLACEHOLDER,
            None,
            Vec::new(),
        );
        holder.record(
            solver,
            LocatedCapability {
                item: Capability::Requires(order.clone()),
                at: None,
            },
        );
        let union = of_parts_in(solver, &[&Capabilities::var(holder)]);
        assert!(matches!(union.repr(), Repr::Children(_)));
        assert!(!union.set_in(solver).requires.contains(&order));

        input.set_open_input(solver, true);
        assert!(union.set_in(solver).requires.contains(&order));
    }

    /// `reaching` names no variable deeper than the variable read: a deeper variable stands at no
    /// position of a type at its level.
    #[test]
    fn reaching_names_no_deeper_variable() {
        let solver = &mut Solver::new();
        let read = CapabilityVar::fresh(solver, 0, &Telescope::empty());
        let deeper = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        let beside = CapabilityVar::fresh(solver, 0, &Telescope::empty());
        read.flows_from(solver, &deeper, Filter::default());
        read.flows_from(solver, &beside, Filter::default());
        let reaching = read.reaching(solver);
        assert!(reaching.contains_key(&beside.uid));
        assert!(!reaching.contains_key(&deeper.uid));
    }

    /// `reaching` walks through a shallower variable to a variable at the reader's level beyond it.
    #[test]
    fn reaching_passes_through_a_shallower_variable() {
        let solver = &mut Solver::new();
        let read = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        let shallower = CapabilityVar::fresh(solver, 0, &Telescope::empty());
        let beyond = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        shallower.flows_from(solver, &beyond, Filter::default());
        read.flows_from(solver, &shallower, Filter::default());
        let reaching = read.reaching(solver);
        assert!(reaching.contains_key(&shallower.uid));
        assert!(reaching.contains_key(&beyond.uid));
    }

    /// A capability variable's resolution reads the funkind variable an edge's filter waits on,
    /// so a resolution read before the kind is stamped data is not served after.
    #[test]
    fn stamping_a_kind_unsettles_a_resolution_read_before() {
        let solver = &mut Solver::new();
        let kind = crate::ccl::ty::FunKindVar::fresh(solver, 0, &Telescope::empty());
        // Both stand in the scope of `x`, the place the recorded write names.
        let scope = Telescope::empty().extended(Name::from("x"));
        let source = CapabilityVar::fresh(solver, 0, &scope);
        let downstream = CapabilityVar::fresh(solver, 0, &scope);
        downstream.flows_from(
            solver,
            &source,
            Filter {
                when_data: Some(Rc::clone(&kind)),
                ..Filter::default()
            },
        );
        let appended = LocatedCapability {
            item: write("x"),
            at: None,
        };
        source.record(solver, appended.clone());
        assert!(!downstream.resolved(solver).contains(&appended));

        kind.stamp_data(solver);
        assert!(downstream.resolved(solver).contains(&appended));
    }

    #[test]
    fn a_negative_proxy_reads_its_originals_input_declaration() {
        use crate::ccl::infer::solver::constrain::proxy_of;
        for mark_before_proxy in [false, true] {
            let solver = &mut Solver::new();
            let scope = Telescope::empty();
            let original = CapabilityVar::fresh(solver, 2, &scope);
            if mark_before_proxy {
                original.set_open_input(solver, true);
            }
            let proxy = proxy_of(solver, &original, &[false], 0);
            if !mark_before_proxy {
                original.set_open_input(solver, true);
            }
            assert!(proxy.open_input(solver));
            assert!(original.reaches_open_input(solver));

            let argument = CapabilityVar::fresh(solver, 0, &scope);
            proxy.flows_from(solver, &argument, Filter::default());
            assert!(!original.reaches_open_input(solver));
            assert!(original.resolved(solver).is_empty());

            let effect = LocatedCapability {
                item: Capability::Causes(Effect::AffectWorld),
                at: None,
            };
            argument.record(solver, effect.clone());
            assert!(original.resolved(solver).contains(&effect));
        }
    }

    /// Demand-driven reference over explicit edges, independent of the push graph and its
    /// guard, path-composition and result caches.
    #[expect(
        clippy::mutable_key_type,
        reason = "capabilities compare by their stable identities"
    )]
    fn demand_read(
        solver: &mut Solver,
        vars: &[Rc<CapabilityVar>],
        edges: &[(usize, usize, Filter)],
        own: &[Vec<LocatedCapability>],
        at: usize,
    ) -> BTreeSet<LocatedCapability> {
        let mut out: BTreeSet<_> = own[at].iter().cloned().collect();
        // The generated graph is acyclic; read each source and apply the original filter.
        for (source, target, filter) in edges {
            if *target == at {
                let step = Step {
                    source: Rc::clone(&vars[*source]),
                    filter: filter.clone(),
                    key_scope: vars[at].telescope.clone(),
                };
                for item in demand_read(solver, vars, edges, own, *source) {
                    if let Some(passed) = step.passes(solver, &item)
                        && vars[at].in_scope(&passed.item)
                    {
                        out.insert(passed);
                    }
                }
            }
        }
        out
    }

    #[test]
    fn capability_tests_commute_but_transformations_keep_their_order() {
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let a = Step {
            source: CapabilityVar::fresh(solver, 0, &scope),
            filter: Filter::default(),
            key_scope: scope.clone(),
        };
        let b = Step {
            source: CapabilityVar::fresh(solver, 0, &scope),
            filter: Filter::default(),
            key_scope: scope.clone(),
        };
        assert_eq!(
            Guard::tests().including(&a).including(&b),
            Guard::tests().including(&b).including(&a)
        );
        let ordered = Guard::for_item(&Capability::Every(Every::of_direction(true)));
        assert_ne!(
            ordered.including(&a).including(&b),
            ordered.including(&b).including(&a)
        );
        assert_eq!(ordered.including(&a).including(&a), ordered.including(&a));
    }

    #[test]
    fn push_matches_demand_reads_after_each_operation() {
        use crate::ccl::infer::solver::{ConstrainCache, constrain_subtype};
        use crate::ccl::{BaseType, InferVar, Type};
        // Each order of adding two edges and two capabilities. Repeat with the links
        // crossing levels in either direction and with the middle variable shallower.
        for levels in [[0, 0, 0], [2, 1, 0], [0, 1, 2], [2, 0, 1]] {
            for a in 0..4 {
                for b in 0..4 {
                    if a == b {
                        continue;
                    }
                    for c in 0..4 {
                        if c == a || c == b {
                            continue;
                        }
                        let d = 6 - a - b - c;
                        let solver = &mut Solver::new();
                        let scope = Telescope::empty();
                        let vars: Vec<_> = levels
                            .into_iter()
                            .map(|level| CapabilityVar::fresh(solver, level, &scope))
                            .collect();
                        let kind = crate::ccl::ty::FunKindVar::fresh(solver, 0, &scope);
                        let ty = Type::Infer(InferVar::fresh(solver, 0));
                        constrain_subtype(
                            solver,
                            &ty,
                            &Type::Base(BaseType::Int),
                            &mut ConstrainCache::new(),
                        )
                        .unwrap();
                        let raise = LocatedCapability {
                            item: Capability::Causes(Effect::Raise(Raised::at(
                                NodeId::fresh(),
                                ty.clone(),
                            ))),
                            at: None,
                        };
                        let top = LocatedCapability {
                            item: Capability::Every(Every::of_direction(true)),
                            at: None,
                        };
                        let first = Filter {
                            when_data: Some(Rc::clone(&kind)),
                            except: [Capability::Causes(Effect::AffectWorld)]
                                .into_iter()
                                .collect(),
                            ..Default::default()
                        };
                        let second = Filter {
                            catches: Some(Rc::new(Catch::new(
                                NodeId::PLACEHOLDER,
                                vec![crate::ccl::infer::int_lit_ty(1)],
                            ))),
                            except: [Capability::Causes(Effect::RunTransaction)]
                                .into_iter()
                                .collect(),
                            ..Default::default()
                        };
                        let mut edges = Vec::new();
                        let mut own = vec![Vec::new(); vars.len()];
                        for op in [a, b, c, d, 4, 5] {
                            match op {
                                0 | 1 => {
                                    let filter = if op == 0 {
                                        first.clone()
                                    } else {
                                        second.clone()
                                    };
                                    vars[op + 1].flows_from(solver, &vars[op], filter.clone());
                                    edges.push((op, op + 1, filter));
                                }
                                2 | 3 => {
                                    let item = if op == 2 { top.clone() } else { raise.clone() };
                                    vars[0].record(solver, item.clone());
                                    own[0].push(item);
                                }
                                4 => kind.stamp_data(solver),
                                5 => constrain_subtype(
                                    solver,
                                    &crate::ccl::infer::int_lit_ty(2),
                                    &ty,
                                    &mut ConstrainCache::new(),
                                )
                                .unwrap(),
                                _ => unreachable!(),
                            }
                            for i in 0..vars.len() {
                                assert_eq!(
                                    vars[i].resolved(solver),
                                    demand_read(solver, &vars, &edges, &own, i),
                                    "levels {levels:?}, operations {:?}, after {op}, variable {i}",
                                    [a, b, c, d]
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn a_guarded_capability_keeps_its_exclusions() {
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let kind = crate::ccl::ty::FunKindVar::fresh(solver, 0, &scope);
        let source = CapabilityVar::fresh(solver, 0, &scope);
        let downstream = CapabilityVar::fresh(solver, 0, &scope);
        let transaction =
            Requirement::transaction_of_domain(&crate::ccl::Type::default_txn_for_tests());
        downstream.flows_from(
            solver,
            &source,
            Filter {
                when_data: Some(Rc::clone(&kind)),
                discharges: BTreeSet::from([transaction]),
                ..Filter::default()
            },
        );
        source.record(
            solver,
            LocatedCapability {
                item: Capability::Every(Every::of_direction(false)),
                at: None,
            },
        );
        assert!(downstream.resolved(solver).is_empty());
        kind.stamp_data(solver);
        // A context supplies one transaction, so the block takes every transaction away.
        let expected = Capability::Every(
            Every::of_direction(false).less(solver, [Capability::Every(Family::Transaction.top())]),
        );
        assert_eq!(
            downstream.resolved(solver),
            BTreeSet::from([LocatedCapability {
                item: expected,
                at: None,
            }])
        );
    }

    #[test]
    fn a_guarded_catch_reads_the_final_exception_type() {
        use crate::ccl::infer::solver::{ConstrainCache, constrain_subtype};
        use crate::ccl::{BaseType, InferVar, Type};

        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let source = CapabilityVar::fresh(solver, 0, &scope);
        let downstream = CapabilityVar::fresh(solver, 0, &scope);
        let ty = Type::Infer(InferVar::fresh(solver, 0));
        constrain_subtype(
            solver,
            &ty,
            &Type::Base(BaseType::Int),
            &mut ConstrainCache::new(),
        )
        .expect("an integer demand");
        downstream.flows_from(
            solver,
            &source,
            Filter {
                catches: Some(Rc::new(Catch::new(
                    NodeId::PLACEHOLDER,
                    vec![crate::ccl::infer::int_lit_ty(1)],
                ))),
                ..Filter::default()
            },
        );
        let raised = LocatedCapability {
            item: Capability::Causes(Effect::Raise(Raised::at(NodeId::fresh(), ty.clone()))),
            at: None,
        };
        source.record(solver, raised.clone());
        // The demand overlaps the catch, but a later contribution is outside it.
        assert!(downstream.resolved(solver).is_empty());
        constrain_subtype(
            solver,
            &crate::ccl::infer::int_lit_ty(2),
            &ty,
            &mut ConstrainCache::new(),
        )
        .expect("an integer outside the catch");
        assert!(downstream.resolved(solver).contains(&raised));
    }

    #[test]
    fn a_known_set_freshens_its_requirements_type_arguments() {
        use crate::ccl::infer::solver::scheme::PolyScheme;
        use crate::ccl::{BaseType, InferVar, Type};
        let solver = &mut Solver::new();
        let v = InferVar::fresh(solver, 1);
        let r = Requirement::transaction_in(&Type::Infer(Rc::clone(&v)));
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: Capabilities::known(CapabilitySet {
                requires: BTreeSet::from([r]),
                ..CapabilitySet::default()
            }),
        };
        let Type::Fun { capabilities, .. } = PolyScheme::poly(0, ty).instantiate(solver, 0) else {
            panic!("expected a function")
        };
        let set = capabilities.known_set().expect("known capabilities");
        let requirement = set.requires.iter().next().expect("the requirement's copy");
        let Some(Type::Infer(copy)) = requirement.transaction_realm() else {
            panic!("expected a quantified variable's copy")
        };
        assert!(!Rc::ptr_eq(copy, &v));
        assert_eq!(copy.level(solver), 0);
    }

    #[test]
    fn an_ordering_copy_reached_through_its_capabilities_has_one_identity() {
        use crate::ccl::infer::solver::scheme::PolyScheme;
        use crate::ccl::{BaseType, Type};
        let solver = &mut Solver::new();
        let v = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        let r = Requirement::orderable_if_required_by(
            solver,
            Type::Base(BaseType::Int),
            Capabilities::var(Rc::clone(&v)),
            NodeId::PLACEHOLDER,
            NodeId::PLACEHOLDER,
            None,
            Vec::new(),
        );
        v.record(
            solver,
            LocatedCapability {
                item: Capability::Requires(r.clone()),
                at: None,
            },
        );
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: Capabilities::known(CapabilitySet {
                requires: BTreeSet::from([r.clone()]),
                ..CapabilitySet::default()
            }),
        };
        let Type::Fun { capabilities, .. } = PolyScheme::poly(0, ty).instantiate(solver, 0) else {
            panic!("expected a function")
        };
        let set = capabilities.known_set().expect("known capabilities");
        let copied = set.requires.iter().next().expect("the requirement's copy");
        let order = copied.ordering().expect("ordering");
        let Repr::Var(copy) = order.capabilities.repr() else {
            panic!("expected a variable")
        };
        let mut recorded = copy.own(solver).into_iter();
        assert_eq!(recorded.len(), 1);
        assert_eq!(
            recorded.next().unwrap().item,
            Capability::Requires(copied.clone())
        );
        assert_ne!(r.ordering().unwrap().id, order.id);
    }

    /// An ordering requirement made in a run, its proof state in that run's solver.
    fn run_ordering(solver: &mut Solver) -> Requirement {
        let input = CapabilityVar::fresh(solver, 0, &Telescope::empty());
        Requirement::orderable_if_required_by(
            solver,
            crate::ccl::Type::Hole,
            Capabilities::var(input),
            NodeId::PLACEHOLDER,
            NodeId::PLACEHOLDER,
            None,
            Vec::new(),
        )
    }

    /// A renamed or relocated view of an ordering requirement shares its proof state: settling
    /// one settles them all.
    #[test]
    fn views_of_an_ordering_requirement_share_its_proof_state() {
        let solver = &mut Solver::new();
        let r = run_ordering(solver);
        let order = r.ordering().unwrap();
        let renamed = r.with_ordering(order.positions.clone(), order.capabilities.clone());
        let at_use = r.clone().at_use();
        assert_eq!(renamed.ordering().unwrap().decision(solver), None);
        order.decide(solver, true);
        assert_eq!(renamed.ordering().unwrap().decision(solver), Some(true));
        assert_eq!(at_use.ordering().unwrap().decision(solver), Some(true));
    }

    /// Closing an ordering requirement writes the assumptions its run recorded into it, and its
    /// answer, so another run reads both from the requirement alone.
    #[test]
    fn a_closed_ordering_requirement_carries_what_its_run_recorded() {
        let solver = &mut Solver::new();
        let r = run_ordering(solver);
        let order = r.ordering().unwrap();
        let assumed = Rc::new(TraitRequirement {
            trait_: Trait::observe_world(),
            args: Vec::new(),
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            assoc: Vec::new(),
            binders: Vec::new(),
            output_refinement: None,
            at: None,
            obligation_source: None,
        });
        order.assume_more(solver, [Rc::clone(&assumed)]);
        let closed = r.closed(solver, order.positions.clone(), Capabilities::none(), true);

        let other = &mut Solver::new();
        let closed = closed.ordering().unwrap();
        assert_eq!(closed.decision(other), Some(true));
        assert_eq!(closed.assumptions(other), vec![assumed]);
    }

    /// A decided ordering requirement answers its decision, a refusal included, where what its
    /// capabilities say would answer otherwise.
    #[test]
    fn a_decided_ordering_requirement_answers_its_decision() {
        let solver = &mut Solver::new();
        let r = run_ordering(solver);
        assert!(
            r.is_satisfied(solver),
            "an input that causes nothing orders nothing"
        );
        r.ordering().unwrap().decide(solver, false);
        assert!(!r.is_satisfied(solver));
    }

    #[test]
    fn an_ordering_input_remains_open_with_a_non_ordering_contribution() {
        let solver = &mut Solver::new();
        let source = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        let guard = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        guard.flows_from(solver, &source, Filter::default());
        assert!(guard.cannot_order_at_use(solver, 0, &HashSet::new()));
        source.set_open_input(solver, true);
        source.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::RunTransaction),
                at: None,
            },
        );
        assert!(!guard.cannot_order_at_use(solver, 0, &HashSet::new()));
    }

    #[test]
    fn conditional_ordering_keeps_the_witness_and_its_own_effects() {
        use crate::ccl::{BaseType, FunBinder, Type, ty::TypeKind};

        let mut solver = Solver::new();
        let effects = Capabilities::known(CapabilitySet {
            causes: [Effect::AffectWorld].into(),
            ..CapabilitySet::default()
        });
        let collection = Type::sum_over(
            TypeKind::UIntRanges,
            FunBinder::None,
            Type::Base(BaseType::Int),
        )
        .with_capabilities(effects.clone());
        let positions = collection.domain().expect("collection keys");
        let r = Requirement::orderable_if_required_by(
            &mut solver,
            positions,
            effects,
            NodeId::PLACEHOLDER,
            NodeId::PLACEHOLDER,
            Some(collection),
            Vec::new(),
        );
        let order = r.ordering().expect("conditional ordering");
        assert_eq!(order.position_type(&mut solver), Type::Base(BaseType::UInt));
        let carrier = order.iter.as_ref().expect("the source witness");
        assert_eq!(carrier.codomain(), Some(Type::Base(BaseType::Unit)));
        let Type::Fun { capabilities, .. } = carrier else {
            panic!("expected a function witness carrier");
        };
        assert!(capabilities.known_set().unwrap().is_empty());
        assert!(
            order
                .capabilities
                .known_set()
                .unwrap()
                .causes
                .contains(&Effect::AffectWorld)
        );
    }

    #[test]
    fn whole_family_exclusions_can_discharge_ordering_before_a_use() {
        let solver = &mut Solver::new();
        let writes = Capability::Every(Family::Write.top());
        let raises = Capability::Every(Family::Raise.top());
        let both = [writes.clone(), raises];
        let top = Every::of_direction(true).less(solver, both.clone());
        let parameter =
            crate::ccl::ty::TypeParam::declared_except("E", both.into_iter().collect(), None);
        for (item, may_order) in [
            (Capability::Every(Family::Append.top()), false),
            (Capability::Every(top), false),
            (
                Capability::Param(ClauseParam::whole(parameter, true)),
                false,
            ),
            (
                Capability::Every(Every::of_direction(true).less(solver, [writes])),
                true,
            ),
        ] {
            let body = CapabilityVar::fresh(solver, 1, &Telescope::empty());
            assert_eq!(item.may_order_a_loop(solver), may_order);
            body.record(solver, LocatedCapability { item, at: None });
            assert_eq!(
                body.cannot_order_at_use(solver, 0, &HashSet::new()),
                !may_order
            );
        }
    }

    /// An open ordering requirement is read only by the run that made it.
    #[test]
    #[should_panic(expected = "outside the run that made it")]
    fn an_open_ordering_requirement_is_read_only_by_its_run() {
        let solver = &mut Solver::new();
        let r = run_ordering(solver);
        r.ordering().unwrap().decision(&Solver::new());
    }

    #[test]
    fn footprint_coverage_and_overlap_are_distinct() {
        use crate::ccl::{Lit, ProjKey, place::FootprintStep};
        let root: Footprint = Name::from("cell").into();
        let field = |n| Footprint {
            root: root.root.clone(),
            path: vec![FootprintStep::Field(ProjKey::Index(n))],
        };
        let a = field(0);
        let b = field(1);
        let key = |k| Footprint {
            root: root.root.clone(),
            path: vec![FootprintStep::Index(k)],
        };
        let any = key(None);
        let first = key(Some(EvaluatedKey::Literal(Lit::int(1))));
        let second = key(Some(EvaluatedKey::Literal(Lit::int(2))));
        assert!(root.covers(&a));
        assert!(!a.covers(&root));
        assert!(!a.overlaps(&b));
        assert!(a.overlaps(&root));
        assert!(any.covers(&first));
        assert!(!first.covers(&any));
        assert!(!first.overlaps(&second));
        assert!(first.overlaps(&any));
        let mut all_fields = any;
        all_fields
            .path
            .push(FootprintStep::Field(ProjKey::Index(0)));
        let mut exact_field = first.clone();
        exact_field
            .path
            .push(FootprintStep::Field(ProjKey::Index(0)));
        assert_eq!(all_fields.intersection(&first), Some(exact_field));

        let write = |p| Capability::Causes(Effect::WriteCell(p));
        let mut set = CapabilitySet::default();
        set.causes.insert(Effect::WriteCell(a.clone()));
        assert!(set.states(&mut Closed::default(), &write(a.clone())));
        assert!(!set.states(&mut Closed::default(), &write(root.clone())));
        assert!(write(a.clone()).may_include(&mut Closed::default(), &write(root.clone())));
        assert!(!write(a.clone()).may_include(&mut Closed::default(), &write(b.clone())));
        let bound = Family::WriteCell
            .top()
            .less(&mut Closed::default(), [write(a.clone())]);
        assert!(!bound.holds(&mut Closed::default(), &write(root.clone())));
        assert!(!bound.holds(&mut Closed::default(), &write(a)));
        assert!(bound.holds(&mut Closed::default(), &write(b)));
        assert!(bound.overlaps(&write(root.clone())));
        assert!(write(root).may_include(&mut Closed::default(), &Capability::Every(bound)));
    }

    #[test]
    #[expect(
        clippy::mutable_key_type,
        reason = "requirements hash and order by stable identity, as in CapabilityVar::resolved"
    )]
    fn footprint_symbolic_scope_weakens_accesses_but_not_exclusions() {
        let solver = &mut Solver::new();
        let root = Name::fresh("cell");
        let key = Name::fresh("k");
        let region = Footprint {
            root: root.clone(),
            path: vec![FootprintStep::Index(Some(EvaluatedKey::Value(key.clone())))],
        };
        let outer = Telescope::empty().extended(root);
        let inner = outer.extended(key.clone());
        assert!(!outer.contains(&key));
        let access = Capability::Causes(Effect::WriteCell(region.clone()));
        let excluded = Capability::Every(Family::WriteCell.top().less(solver, [access.clone()]));
        let input = CapabilityVar::fresh(solver, 0, &inner);
        input.record(
            solver,
            LocatedCapability {
                item: access.clone(),
                at: None,
            },
        );
        input.record(
            solver,
            LocatedCapability {
                item: excluded.clone(),
                at: None,
            },
        );
        assert!(input.own(solver).iter().any(|c| c.item == access));
        assert!(input.own(solver).iter().any(|c| c.item == excluded));
        let output = CapabilityVar::fresh(solver, 0, &outer);
        output.flows_from(solver, &input, Filter::default());
        let set = output.resolved(solver);
        let wildcard = Footprint {
            path: vec![FootprintStep::Index(None)],
            ..region
        };
        assert!(
            set.iter()
                .any(|c| c.item == Capability::Causes(Effect::WriteCell(wildcard.clone())))
        );
        assert!(
            set.iter()
                .any(|c| c.item == Capability::Every(Family::WriteCell.top()))
        );
    }

    #[test]
    fn footprint_symbolic_nested_exclusions_reverse_weakening() {
        let root = Name::fresh("cell");
        let key = Name::fresh("k");
        let region = Footprint {
            root: root.clone(),
            path: vec![FootprintStep::Index(Some(EvaluatedKey::Value(key.clone())))],
        };
        let inner = Capability::Every(Family::WriteCell.top().less(
            &mut Closed::default(),
            [Capability::Causes(Effect::WriteCell(region))],
        ));
        let outer =
            Capability::Every(Every::of_direction(true).less(&mut Closed::default(), [inner]));
        let renamed = Name::fresh("new_key");
        let mapped = outer.map_names(&mut |name| {
            if name == &key {
                renamed.clone()
            } else {
                name.clone()
            }
        });
        assert!(!mapped.any_key(|name| name == &key));
        assert!(mapped.any_key(|name| name == &renamed));
        let weakened = mapped.within_key_scope(&|_| false);
        let Capability::Every(top) = weakened else {
            unreachable!()
        };
        let Some(Capability::Every(excluded)) = top.except.iter().next() else {
            panic!("nested exclusion was lost")
        };
        let expected = Capability::Causes(Effect::WriteCell(Footprint {
            root,
            path: vec![FootprintStep::Index(None)],
        }));
        assert!(excluded.except.contains(&expected));
    }

    #[test]
    fn a_key_crossing_a_constraint_reads_back_only_a_unique_bound_formal() {
        use crate::ccl::{Lit, TypedExpr, subst::Subst};
        let solver = &mut Solver::new();
        let source = Name::fresh("source");
        let a = Name::fresh("a");
        let b = Name::fresh("b");
        let at_three = |name: &Name| Subst::discharge(name.clone(), TypedExpr::lit(Lit::int(3)));
        let holder = Subst::then(solver, &at_three(&a), &at_three(&b));
        let literal = EvaluatedKey::Literal(Lit::int(3));
        let key = EvaluatedKey::Value(source.clone());
        let unique = KeyTransport::edge(&at_three(&source), &holder, |name| *name == a).unwrap();
        let formal = EvaluatedKey::Value(a.clone());
        assert_eq!(unique.restate(&key), Some(formal.clone()));
        assert_eq!(unique.restate(&literal), Some(formal.clone()));
        assert_eq!(unique.restate(&formal), None);
        let shared = KeyTransport::edge(&at_three(&source), &holder, |_| true).unwrap();
        assert_eq!(shared.restate(&key), Some(literal.clone()));
        assert_eq!(shared.restate(&literal), Some(literal));
        assert_eq!(shared.restate(&formal), None);
    }

    #[test]
    fn footprint_symbolic_keys_are_mapped_by_substitution() {
        use crate::ccl::{Expr, Lit, subst::Subst};
        let key = Name::fresh("k");
        let region = Footprint {
            root: Name::fresh("cell"),
            path: vec![FootprintStep::Index(Some(EvaluatedKey::Value(key.clone())))],
        };
        let mut set = CapabilitySet::default();
        set.causes.insert(Effect::WriteCell(region.clone()));
        let expr = Expr::lit(Lit::Unit).doing_of_its_own(&Capabilities::known(set));
        let replacement = Rc::new(Expr::lit(Lit::int(3)));
        let restated = Subst::discharge(key.clone(), replacement).apply_expr(&expr);
        assert!(!restated.own_capabilities.names(&key));
        let expected = Footprint {
            path: vec![FootprintStep::Index(Some(EvaluatedKey::Literal(Lit::int(
                3,
            ))))],
            ..region
        };
        assert!(
            restated
                .own_capabilities
                .set()
                .causes
                .contains(&Effect::WriteCell(expected))
        );
    }

    #[test]
    fn footprint_symbolic_hash_uses_binder_identity_not_uid() {
        use crate::ccl::{Expr, Lit, content_hash::content_hash};
        let root = Name::from("store");
        let expression = |key| {
            let mut set = CapabilitySet::default();
            let region = Footprint {
                root: root.clone(),
                path: vec![FootprintStep::Index(Some(EvaluatedKey::Value(key)))],
            };
            set.requires
                .insert(Requirement::read_cell_region(region.clone()));
            set.causes.insert(Effect::WriteCell(region));
            Expr::lit(Lit::Unit).doing_of_its_own(&Capabilities::known(set))
        };
        assert_eq!(
            content_hash(&expression(Name::fresh("key"))),
            content_hash(&expression(Name::fresh("key")))
        );
        assert_ne!(
            content_hash(&expression(Name::fresh("key"))),
            content_hash(&expression(Name::fresh("other")))
        );
    }

    #[test]
    fn argument_keys_distinguish_a_tuple_from_an_argument_list() {
        use crate::ccl::{BaseType, Lit, Type, TypedExpr};
        let family = ClauseParam::family("E", true, vec![Type::Base(BaseType::Int)]);
        let apply = |name| {
            let mut effect = ClauseParam::whole(Rc::clone(&family.param), true);
            effect.arguments = vec![Some(EvaluatedKey::Value(name))];
            Capabilities::known(CapabilitySet {
                params: [effect].into(),
                ..Default::default()
            })
        };
        for make in [TypedExpr::tuple, TypedExpr::arguments] {
            let pair = make(vec![
                TypedExpr::lit(Lit::int(1)),
                TypedExpr::lit(Lit::int(2)),
            ]);
            let key = |name| {
                let applied = apply(name).at_argument(&pair);
                applied
                    .known_set()
                    .unwrap()
                    .params
                    .first()
                    .unwrap()
                    .arguments[0]
                    .clone()
            };
            assert_eq!(key(Name::pi_bound_bare(0)), None);
            assert_eq!(
                key(Name::pi_component(0, 1, &Name::raw("y"))),
                Some(EvaluatedKey::Literal(Lit::int(2)))
            );
        }
    }

    #[test]
    fn footprint_nested_function_keys_close_and_open_with_the_outer_binder() {
        use crate::ccl::{BaseType, Expr, FunBinder, Lit, Type, subst::discharge_at_binder};
        let int = Type::Base(BaseType::Int);
        let outer = Name::fresh("outer");
        let inner = Name::fresh("inner");
        let root = Name::fresh("cell");
        let region = |name| Footprint {
            root: root.clone(),
            path: vec![FootprintStep::Index(Some(EvaluatedKey::Value(name)))],
        };
        let mut set = CapabilitySet::default();
        set.causes.insert(Effect::WriteCell(region(outer.clone())));
        set.causes
            .insert(Effect::WriteCell(region(Name::pi_bound(0, &inner))));
        let callback = Type::pi(inner.clone(), int.clone(), int.clone())
            .with_capabilities(Capabilities::known(set));
        let outer_fun = Type::pi(outer.clone(), int.clone(), callback);
        let closed = outer_fun.codomain().unwrap();
        let Type::Fun { capabilities, .. } = &closed else {
            unreachable!()
        };
        assert!(capabilities.names(&Name::pi_bound(1, &outer)));
        assert!(capabilities.names(&Name::pi_bound(0, &inner)));
        assert!(!capabilities.names(&outer));
        let actual = Expr::lit(Lit::int(3)).with_ty(int.clone());
        let opened = discharge_at_binder(&FunBinder::Whole(outer), &actual, &closed);
        let Type::Fun { capabilities, .. } = opened else {
            unreachable!()
        };
        assert!(capabilities.names(&Name::pi_bound(0, &inner)));
        assert!(
            capabilities
                .set()
                .causes
                .contains(&Effect::WriteCell(Footprint {
                    root,
                    path: vec![FootprintStep::Index(Some(EvaluatedKey::Literal(Lit::int(
                        3
                    ))))],
                }))
        );
    }

    #[test]
    fn footprint_parameter_references_hash_by_position() {
        use crate::ccl::{Expr, Lit, content_hash::content_hash};
        let root = Name::from("store");
        let expression = |name: Name| {
            let mut set = CapabilitySet::default();
            let region = Footprint {
                root: root.clone(),
                path: vec![FootprintStep::Index(Some(EvaluatedKey::Value(name)))],
            };
            set.causes.insert(Effect::WriteCell(region));
            Expr::lit(Lit::Unit).doing_of_its_own(&Capabilities::known(set))
        };
        let a = Name::fresh("a");
        let b = Name::fresh("b");
        assert_eq!(
            content_hash(&expression(Name::pi_component(0, 0, &a))),
            content_hash(&expression(Name::pi_component(0, 0, &b)))
        );
        assert_ne!(
            content_hash(&expression(Name::pi_component(0, 0, &a))),
            content_hash(&expression(Name::pi_component(0, 1, &a)))
        );
    }

    #[test]
    fn footprint_normalization_prunes_covered_reads_and_writes() {
        use crate::ccl::ProjKey;
        use crate::ccl::place::FootprintStep;
        let root: Footprint = Name::from("cell").into();
        let field = Footprint {
            root: root.root.clone(),
            path: vec![FootprintStep::Field(ProjKey::Index(0))],
        };
        let mut set = CapabilitySet::default();
        set.requires
            .insert(Requirement::read_cell_region(root.clone()));
        set.requires
            .insert(Requirement::read_cell_region(field.clone()));
        set.causes.insert(Effect::WriteCell(root.clone()));
        set.causes.insert(Effect::WriteCell(field.clone()));
        let normalized = set.normalized(&mut Closed::default());
        assert_eq!(normalized.requires.len(), 1);
        assert_eq!(normalized.causes.len(), 1);
        let read = Capability::Requires(Requirement::read_cell_region(field.clone()));
        let write = Capability::Causes(Effect::WriteCell(field));
        assert!(normalized.states(&mut Closed::default(), &read));
        assert!(normalized.states(&mut Closed::default(), &write));
        assert!(normalized.may_include(&read));
        assert!(normalized.may_include(&write));

        let read_top = Family::ReadCell.top();
        let write_top = Family::WriteCell.top();
        let mut set = normalized;
        set.add_every(read_top.less(&mut Closed::default(), [read]));
        set.add_every(write_top.less(&mut Closed::default(), [write]));
        let normalized = set.normalized(&mut Closed::default());
        assert!(normalized.requires.is_empty());
        assert!(normalized.causes.is_empty());
        assert_eq!(normalized.tops.len(), 2);
        assert!(normalized.tops.iter().all(|top| top.except.is_empty()));
    }

    #[test]
    fn footprint_is_part_of_capability_content_identity() {
        use crate::ccl::{Expr, Lit, ProjKey, content_hash::content_hash, place::FootprintStep};
        let root = Name::from("cell");
        let effectful = |i| {
            let region = Footprint {
                root: root.clone(),
                path: vec![FootprintStep::Field(ProjKey::Index(i))],
            };
            let mut set = CapabilitySet::default();
            set.causes.insert(Effect::WriteCell(region.clone()));
            set.requires.insert(Requirement::read_cell_region(region));
            Expr::lit(Lit::Unit).doing_of_its_own(&Capabilities::known(set))
        };
        assert_ne!(content_hash(&effectful(0)), content_hash(&effectful(1)));
    }

    #[test]
    fn footprint_mapping_composes_the_loan_path() {
        use crate::ccl::{ProjKey, place::FootprintStep};
        let param = Name::from("param");
        let field = FootprintStep::Field(ProjKey::Index(0));
        let region = Footprint {
            root: param.clone(),
            path: vec![field.clone()],
        };
        let prefix = Footprint {
            root: Name::from("cell"),
            path: vec![FootprintStep::Field(ProjKey::Index(1))],
        };
        let mut set = CapabilitySet::default();
        set.requires
            .insert(Requirement::read_region(region.clone()));
        set.causes.insert(Effect::Write(region));
        let c = Capabilities::known(set)
            .mapped(&|_| Some(prefix.clone()), &|n| {
                Some(EvaluatedKey::Value(n.clone()))
            })
            .set();
        let expected = Footprint {
            root: prefix.root.clone(),
            path: vec![prefix.path[0].clone(), field],
        };
        assert!(
            c.requires
                .contains(&Requirement::read_region(expected.clone()))
        );
        assert!(c.causes.contains(&Effect::Write(expected)));
    }

    /// `Effect` and `Context` hold every capability of their direction, a family's top every
    /// capability of the family, and nothing of the other direction.
    #[test]
    fn a_top_holds_its_family() {
        let solver = &mut Solver::new();
        let context = Every::of_direction(false);
        let read = Capability::Requires(Requirement::read(Name::from("x")));
        assert!(effect().holds(solver, &top(Family::Write)));
        assert!(Family::Write.top().holds(solver, &write("x")));
        assert!(
            !Family::Write
                .top()
                .holds(solver, &Capability::Every(effect()))
        );
        assert!(!Family::Write.top().holds(solver, &top(Family::Append)));
        assert!(
            !Family::Write
                .top()
                .holds(solver, &Capability::Causes(Effect::RunTransaction))
        );
        assert!(context.holds(solver, &top(Family::Read)));
        assert!(Family::Read.top().holds(solver, &read));
        assert!(!Family::Read.top().holds(
            solver,
            &Capability::Requires(Requirement::transaction_of_domain(
                &crate::ccl::Type::default_txn_for_tests()
            ))
        ));
        assert!(!effect().holds(solver, &read));
        assert!(!context.holds(solver, &write("x")));
        let transaction = Capability::Requires(Requirement::transaction_of_domain(
            &crate::ccl::Type::default_txn_for_tests(),
        ));
        assert!(context.holds(solver, &top(Family::Transaction)));
        assert!(Family::Transaction.top().holds(solver, &transaction));
        assert!(!Family::Transaction.top().holds(solver, &read));
        let no_transaction = context.less(solver, [top(Family::Transaction)]);
        assert!(!no_transaction.holds(solver, &transaction));
        assert!(!no_transaction.overlaps_in(solver, &top(Family::Transaction)));
        assert!(no_transaction.holds(solver, &read));
    }

    /// A run's top, `WriteCell(h::*)`, holds a write to each root cell of the run
    /// and of the runs it declares, and no other: the global top holds it, and two runs' tops
    /// meet only where one run is within the other.
    #[test]
    fn a_runs_top_holds_its_state() {
        let solver = &mut Solver::new();
        let run = |path: &[&str]| {
            path.iter()
                .fold(crate::ccl::RunPath::default(), |p, s| p.child(*s))
        };
        let var = |path: &[&str]| {
            Name::fresh_in("stock", Some(std::sync::Arc::new(Home::Run(run(path)))))
        };
        let write = |x: Name| Capability::Causes(Effect::WriteCell(x.into()));
        let of = |path: &[&str]| Family::WriteCell.owned_top(Owner::Home(Home::Run(run(path))));
        assert!(of(&["h"]).holds(solver, &write(var(&["h"]))));
        assert!(of(&["h"]).holds(solver, &write(var(&["h", "inv"]))));
        assert!(!of(&["h"]).holds(solver, &write(var(&["l"]))));
        assert!(!of(&["h", "inv"]).holds(solver, &write(var(&["h"]))));
        assert!(!of(&["h"]).holds(solver, &write(Name::from("stock"))));
        assert!(
            Family::WriteCell
                .top()
                .holds(solver, &Capability::Every(of(&["h"])))
        );
        assert!(!of(&["h"]).holds(solver, &top(Family::WriteCell)));
        assert!(of(&["h"]).holds(solver, &Capability::Every(of(&["h", "inv"]))));
        assert_eq!(
            of(&["h"]).meet(solver, &of(&["h", "inv"])),
            Some(of(&["h", "inv"]))
        );
        assert_eq!(of(&["h"]).meet(solver, &of(&["l"])), None);
        let abstract_ = Family::WriteCell.owned_top(Owner::Qualifier("p".into()));
        assert!(!abstract_.holds(solver, &write(var(&["h"]))));
        assert!(abstract_.holds(solver, &Capability::Every(abstract_.clone())));
        assert_eq!(
            Capability::Every(of(&["h", "inv"])).to_string(),
            "WriteCell(h::inv::*)"
        );
    }

    /// `except` takes away within a top what the top holds: a capability, or a family's top and
    /// all it holds; a top taking away one capability of a family still meets the family.
    #[test]
    fn except_takes_away_within_a_top() {
        let solver = &mut Solver::new();
        let no_writes = effect().less(solver, [top(Family::Write)]);
        assert!(!no_writes.holds(solver, &write("x")));
        assert!(!no_writes.overlaps_in(solver, &top(Family::Write)));
        assert!(no_writes.holds(solver, &top(Family::Append)));
        let no_x = effect().less(solver, [write("x")]);
        assert!(!no_x.holds(solver, &write("x")));
        assert!(no_x.holds(solver, &write("y")));
        assert!(no_x.overlaps_in(solver, &top(Family::Write)));
        assert!(!no_x.holds(solver, &top(Family::Write)));
        assert!({
            let less = Family::Write.top().less(solver, [write("x")]);
            no_x.holds(solver, &Capability::Every(less))
        });
        // What lies outside a top is not kept as taken from it.
        assert!(
            Family::Write
                .top()
                .less(solver, [top(Family::Append)])
                .except
                .is_empty()
        );
    }

    /// The meet of two tops holds what both hold, and none where their families differ.
    #[test]
    fn tops_meet_exactly() {
        let solver = &mut Solver::new();
        let met = effect()
            .less(solver, [write("x")])
            .meet(solver, &Family::Write.top());
        assert_eq!(met, Some(Family::Write.top().less(solver, [write("x")])));
        assert_eq!(
            Family::Write.top().meet(solver, &Family::Append.top()),
            None
        );
        assert_eq!(
            effect()
                .less(solver, [top(Family::Write)])
                .meet(solver, &Family::Write.top()),
            None
        );
    }

    /// A set prints what it holds once: a capability or a top another top holds is left out,
    /// and what one top takes away and another holds is held.
    #[test]
    fn a_set_holds_what_its_tops_hold() {
        let solver = &mut Solver::new();
        assert_eq!(
            printed(solver, [write("x"), top(Family::Write)]),
            " causes Write(*)"
        );
        assert_eq!(
            printed(solver, [Capability::Every(effect()), top(Family::Write)]),
            " causes Effect"
        );
        assert_eq!(
            {
                let less = effect().less(solver, [write("x")]);
                printed(solver, [Capability::Every(less), write("x")])
            },
            " causes Effect"
        );
        assert_eq!(
            {
                let first = effect().less(solver, [top(Family::Write)]);
                let second = Family::Write.top().less(solver, [write("x")]);
                printed(
                    solver,
                    [Capability::Every(first), Capability::Every(second)],
                )
            },
            " causes Effect except Write(x)"
        );
        assert_eq!(
            {
                let less = effect().less(solver, [top(Family::Write)]);
                printed(solver, [Capability::Every(less), write("x")])
            },
            " causes Write(x), Effect except Write(*)"
        );
    }

    /// An intersection holds each capability one set lists and the other holds through a top.
    #[test]
    fn an_intersection_is_exact() {
        let solver = &mut Solver::new();
        let set = |solver: &mut Solver, items: Vec<Capability>| set_of(solver, &items_at(items));
        let every = set(solver, vec![Capability::Every(effect())]);
        let x = set(solver, vec![write("x")]);
        let both = every.intersection(solver, &x);
        assert_eq!(both, set(solver, vec![write("x")]));
        let less_x = effect().less(solver, [write("x")]);
        let every_but_x = set(solver, vec![Capability::Every(less_x)]);
        let writes = set(solver, vec![top(Family::Write)]);
        let both = every_but_x.intersection(solver, &writes);
        let writes_but_x = Family::Write.top().less(solver, [write("x")]);
        assert_eq!(both, set(solver, vec![Capability::Every(writes_but_x)]));
    }

    /// A clause variable stands for whatever its bound admits, so a top holds it only where the
    /// bound takes away all the top does.
    #[test]
    fn a_top_holds_a_clause_variable_within_its_bound() {
        let solver = &mut Solver::new();
        let variable = |bound: BTreeSet<Capability>, own: BTreeSet<Capability>| {
            Capability::Param(ClauseParam {
                except: own,
                ..ClauseParam::whole(
                    crate::ccl::ty::TypeParam::declared_except("E", bound, None),
                    true,
                )
            })
        };
        let commits = Capability::Causes(Effect::RunTransaction);
        let none = BTreeSet::new;
        let no_commit = effect().less(solver, [commits.clone()]);
        assert!(effect().holds(solver, &variable(none(), none())));
        assert!(!no_commit.holds(solver, &variable(none(), none())));
        assert!(no_commit.holds(solver, &variable([commits.clone()].into(), none())));
        assert!(no_commit.holds(solver, &variable(none(), [commits.clone()].into())));
        assert!(!Family::Write.top().holds(solver, &variable(none(), none())));
    }

    #[test]
    fn a_stated_clause_bound_is_directional_and_keeps_exclusions() {
        use crate::ccl::{Type, ty::TypeParam};

        let solver = &mut Solver::new();
        let upper = TypeParam::opened("E", 1, None, None);
        let middle = TypeParam::opened("F", 1, Some(Type::Param(Rc::clone(&upper))), None);
        let lower = TypeParam::opened("G", 1, Some(Type::Param(middle)), None);
        let e = ClauseParam::whole(upper, true);
        let g = ClauseParam::whole(lower, true);
        let set = |p: &ClauseParam| CapabilitySet {
            params: [p.clone()].into(),
            ..Default::default()
        };
        let less = ClauseParam {
            except: [Capability::Causes(Effect::RunTransaction)].into(),
            ..e.clone()
        };
        assert!(set(&e).states(solver, &Capability::Param(g.clone())));
        assert!(!set(&g).states(solver, &Capability::Param(e)));
        assert!(!set(&less).states(solver, &Capability::Param(g)));
    }

    /// A clause variable holds itself less more: `E` holds `E except RunTransaction`, and not the
    /// other way round.
    #[test]
    fn a_clause_variable_holds_itself_less_more() {
        let solver = &mut Solver::new();
        let param = crate::ccl::ty::TypeParam::declared("E");
        let whole = ClauseParam::whole(Rc::clone(&param), true);
        let less = ClauseParam {
            except: [Capability::Causes(Effect::RunTransaction)].into(),
            ..whole.clone()
        };
        let set = |p: &ClauseParam| BTreeSet::from([Capability::Param(p.clone())]);
        assert!(taken_away(
            solver,
            &Capability::Param(less.clone()),
            &set(&whole)
        ));
        assert!(!taken_away(
            solver,
            &Capability::Param(whole.clone()),
            &set(&less)
        ));
        assert_eq!(
            printed(solver, [Capability::Param(whole), Capability::Param(less)]),
            " causes E"
        );
    }

    /// What `except` takes away is kept once: an item another item holds is left out.
    #[test]
    fn except_keeps_what_no_other_item_holds() {
        let solver = &mut Solver::new();
        let less = effect().less(solver, [write("x"), top(Family::Write)]);
        assert_eq!(less.except, [top(Family::Write)].into());
    }

    /// An edge taking a family away stops that family's top and passes `Effect` less it.
    #[test]
    fn an_edge_taking_a_family_away_stops_its_top() {
        let solver = &mut Solver::new();
        let filter = Filter {
            except: [top(Family::Write)].into(),
            ..Filter::default()
        };
        let at = |item| LocatedCapability { item, at: None };
        let (write_top, every) = (at(top(Family::Write)), at(Capability::Every(effect())));
        let scope = Telescope::empty();
        assert!(filter.pass(solver, &write_top, &scope).is_none());
        let passed = filter
            .pass(solver, &every, &scope)
            .expect("`Effect` passes less writes");
        assert_eq!(
            passed.item,
            Capability::Every(effect().less(solver, [top(Family::Write)]))
        );
    }
}
