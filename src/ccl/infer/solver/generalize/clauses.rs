//! Elimination of capability flow variables expressible as clause parameters.

use super::super::held::{HeldRewriter, HeldVisitor, rewrite_held_term, visit_handles};
use super::super::transport::Side;
use super::{Held, HoldsSolverState, Solver, fresh_clause_spelling};
use crate::ccl::capabilities::{
    Blame, Capabilities, Capability, CapabilityClause, CapabilityFlow, CapabilityPremise,
    CapabilitySet, CapabilityVar, CapabilityVarId, Catch, ClauseParam, Effect, Every, Family,
    Filter, LocatedCapability, Sent, Upper, sent,
};
use crate::ccl::ccl_utils::PredMemo;
use crate::ccl::infer_var::Telescope;
use crate::ccl::place::EvaluatedKey;
use crate::ccl::ty::{HeldTerm, PolyParam, PolyType, TermHolder, TypeParam, TypeParamId};
use crate::ccl::{Name, Type};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

type Id = CapabilityVarId;
type Ports = (Id, Id);
type ReadSlots = BTreeMap<Id, BTreeSet<Id>>;

fn read_slots(slots: &ReadSlots, accepted: Id) -> impl Iterator<Item = Ports> + '_ {
    slots
        .get(&accepted)
        .into_iter()
        .flatten()
        .map(move |&provided| (accepted, provided))
}

struct Position {
    ports: Ports,
    side: Side,
    exact: bool,
    indices: Vec<(Name, Type)>,
}

struct ClauseUses<'a, V> {
    empty_clauses: &'a HashSet<Ports>,
    declarations: &'a HashMap<Id, &'a Rc<CapabilityVar>>,
    expression_sets: &'a mut ReadSlots,
    inferred_types: &'a mut HashSet<Ports>,
    effect_sets: &'a mut ReadSlots,
    expression_types: Vec<bool>,
    visit: V,
}

impl<V: HeldVisitor> HeldVisitor for ClauseUses<'_, V> {
    fn held(&mut self, held: Held) {
        self.visit.held(held);
    }

    fn enter_capabilities(&mut self, capabilities: &Capabilities) -> bool {
        let Some(pair) = ports(capabilities) else {
            return true;
        };
        if self.expression_types.last() == Some(&true)
            && self.declarations.contains_key(&pair.0)
            && self.declarations.contains_key(&pair.1)
        {
            self.inferred_types.insert(pair);
            self.expression_sets
                .entry(pair.0)
                .or_default()
                .insert(pair.1);
            return false;
        }
        !self.empty_clauses.contains(&pair)
    }

    fn enter_effect_set(&mut self, capabilities: &Capabilities) -> bool {
        !read_effects(self.declarations, self.effect_sets, capabilities)
    }

    fn enter_expression_capabilities(&mut self, capabilities: &Capabilities) -> bool {
        if let Some((accepted, provided)) = ports(capabilities)
            && accepted == provided
            && self.declarations.contains_key(&accepted)
        {
            self.expression_sets
                .entry(accepted)
                .or_default()
                .insert(provided);
            return false;
        }
        true
    }

    fn enter_expression_type(&mut self, inferred: bool) {
        self.expression_types.push(inferred);
    }

    fn leave_expression_type(&mut self) {
        self.expression_types.pop();
    }

    fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
        self.visit.enter_term(term)
    }
}

fn ports(capabilities: &Capabilities) -> Option<Ports> {
    capabilities
        .variable_positions()
        .map(|(accepted, provided)| (accepted.uid, provided.uid))
}

/// The expression of a provided effect set is an output of the same flow
/// graph as a function's clauses. Both ports must belong to this graph before
/// its read can replace their handles.
fn read_effects(
    declarations: &HashMap<Id, &Rc<CapabilityVar>>,
    reads: &mut ReadSlots,
    capabilities: &Capabilities,
) -> bool {
    let Some(pair) = ports(capabilities) else {
        return false;
    };
    if !declarations.contains_key(&pair.0) || !declarations.contains_key(&pair.1) {
        return false;
    }
    reads.entry(pair.0).or_default().insert(pair.1);
    true
}

/// A value cannot be the storage root of a capability. A use as an
/// access key travels with the clause or its argument transport.
pub(super) fn binds_value(solver: &Solver, name: &Name) -> bool {
    if let Some((_, mode)) = solver.parameter_groups.get(name) {
        return *mode == crate::ccl::place::ParameterMode::Value;
    }
    solver.binder_domains.get(name).is_some_and(|domain| {
        let ty = domain.former();
        matches!(ty, Type::Fun { .. }) || (ty.has_no_fun_kind() && !ty.is_place())
    })
}

fn positions(
    solver: &Solver,
    ty: &Type,
    side: Side,
    binders: &[(Name, Type)],
    out: &mut Vec<Position>,
) {
    side.walk_scheme_positions(solver, ty, &mut |ty, side| {
        if let Type::Fun {
            binder,
            domain,
            capabilities,
            ..
        } = ty
            && let Some((accepted, provided)) = capabilities.variable_positions()
            && !binders.iter().any(|(name, _)| {
                (accepted.telescope().contains(name) || provided.telescope().contains(name))
                    && !binds_value(solver, name)
            })
        {
            let indices = binder
                .parameter_refs()
                .into_iter()
                .filter_map(|(_, reference)| {
                    if !accepted.binds_key(&reference) {
                        return None;
                    }
                    let ty = if let Some(component) = reference.pi_bound_component() {
                        match domain.former() {
                            Type::Tuple(parts) => parts.get(component as usize)?,
                            Type::DepTuple(parts) => &parts.get(component as usize)?.1,
                            _ => return None,
                        }
                    } else {
                        domain.as_ref()
                    };
                    if crate::ccl::subst::references_binder_within(ty, u32::MAX) {
                        return None;
                    }
                    Some((reference, ty.clone()))
                })
                .collect();
            out.push(Position {
                ports: (accepted.uid, provided.uid),
                side,
                exact: false,
                indices,
            });
        }
    });
}

#[derive(Default)]
struct Vertex<'a> {
    neighbors: Vec<Id>,
    outgoing: Vec<(Id, &'a Filter, Option<usize>)>,
    checks: Vec<usize>,
    facts: Vec<&'a LocatedCapability>,
    parameter: Option<&'a ClauseParam>,
    member: Option<(usize, TypeParamId)>,
    position: Option<usize>,
    input: bool,
    incoming: bool,
    empty: [bool; 2],
    bounds: [Option<&'a Upper>; 2],
    limits: Vec<&'a Upper>,
    input_proxies: Vec<Id>,
    defined: [bool; 2],
    open_effect: bool,
    at: Option<chl_parser::ast::Span>,
    observed: bool,
}

fn connect(vertices: &mut HashMap<Id, Vertex<'_>>, a: Id, b: Id) {
    vertices.get_mut(&a).unwrap().neighbors.push(b);
    vertices.get_mut(&b).unwrap().neighbors.push(a);
}

fn observe(vertices: &mut HashMap<Id, Vertex<'_>>, held: Held) {
    if let Held::Capability(v) = held
        && let Some(vertex) = vertices.get_mut(&v.uid)
    {
        vertex.observed = true;
    }
}

/// Payload reads of a generated fact. The component supplying a symbolic
/// effect read must be reduced with its consuming fact, or both stay native.
struct FactUses<'a, 'v> {
    vertices: &'a mut HashMap<Id, Vertex<'v>>,
    declarations: &'a HashMap<Id, &'v Rc<CapabilityVar>>,
    effects: ReadSlots,
}

impl HeldVisitor for FactUses<'_, '_> {
    fn held(&mut self, held: Held) {
        observe(self.vertices, held);
    }

    fn enter_effect_set(&mut self, capabilities: &Capabilities) -> bool {
        !read_effects(self.declarations, &mut self.effects, capabilities)
    }
}

fn record<'a>(
    vertices: &mut HashMap<Id, Vertex<'a>>,
    declarations: &HashMap<Id, &'a Rc<CapabilityVar>>,
    effect_sets: &mut ReadSlots,
    catches: &mut Vec<Rc<Catch>>,
    premise: &'a CapabilityPremise,
) {
    let mut remember = |catch: &Rc<Catch>| {
        if let Some(i) = catches.iter().position(|other| Rc::ptr_eq(other, catch)) {
            return i;
        }
        catches.push(Rc::clone(catch));
        catches.len() - 1
    };
    match premise {
        CapabilityPremise::Flows(CapabilityFlow {
            source,
            target,
            filter,
        }) if vertices.contains_key(&source.uid)
            && vertices.contains_key(&target.uid)
            && filter.when_data.is_none() =>
        {
            connect(vertices, source.uid, target.uid);
            vertices.get_mut(&source.uid).unwrap().outgoing.push((
                target.uid,
                filter,
                filter.catches.as_ref().map(&mut remember),
            ));
            vertices.get_mut(&target.uid).unwrap().incoming = true;
            filter.walk_held(&mut |held| observe(vertices, held));
        }
        CapabilityPremise::Within { owner, upper }
            if vertices.contains_key(&owner.uid)
                && matches!(upper.blame, Blame::Written(_) | Blame::Signature(None))
                && upper.forbidden.is_empty()
                && (upper.allowed.known_set().is_some_and(|allowed| {
                    allowed.vars.is_empty() && allowed.params.is_empty()
                }) || upper
                    .allowed
                    .provided_var()
                    .is_some_and(|v| vertices.contains_key(&v.uid))) =>
        {
            if let Some(v) = upper.allowed.provided_var() {
                connect(vertices, owner.uid, v.uid);
            }
            let vertex = vertices.get_mut(&owner.uid).unwrap();
            for (direction, active) in [upper.of_requires, upper.of_causes].into_iter().enumerate()
            {
                if !active {
                    continue;
                }
                vertex.observed |= vertex.bounds[direction].is_some_and(|old| old != upper);
                vertex.bounds[direction] = Some(upper);
                vertex.empty[direction] = upper.allowed.known_set().is_some_and(|allowed| {
                    !allowed
                        .item_refs()
                        .any(|item| item.of_causes() == (direction == 1))
                });
            }
            if let Blame::Written(at) = upper.blame {
                vertex.observed |= vertex.at.is_some_and(|previous| previous != at);
                vertex.at = Some(at);
            }
            if let Some(allowed) = upper.allowed.known_set() {
                allowed.walk_held(&mut |held| observe(vertices, held));
            }
        }
        CapabilityPremise::Within { owner, upper }
            if vertices.contains_key(&owner.uid)
                && (upper
                    .allowed
                    .known_set()
                    .is_some_and(|set| set.vars.is_empty() && set.params.is_empty())
                    || (upper.forbidden.is_empty()
                        && upper
                            .allowed
                            .provided_var()
                            .is_some_and(|v| vertices.contains_key(&v.uid)))) =>
        {
            if let Some(v) = upper.allowed.provided_var() {
                connect(vertices, owner.uid, v.uid);
            } else {
                upper.walk_held(&mut |held| observe(vertices, held));
            }
            vertices.get_mut(&owner.uid).unwrap().limits.push(upper);
        }
        CapabilityPremise::OpenInput(owner) if let Some(vertex) = vertices.get_mut(&owner.uid) => {
            vertex.open_effect = true;
        }
        CapabilityPremise::InputProxy { source, proxy }
            if vertices.contains_key(&source.uid) && vertices.contains_key(&proxy.uid) =>
        {
            connect(vertices, source.uid, proxy.uid);
            vertices
                .get_mut(&source.uid)
                .unwrap()
                .input_proxies
                .push(proxy.uid);
        }
        CapabilityPremise::Defined { owner, of_causes }
            if let Some(vertex) = vertices.get_mut(&owner.uid) =>
        {
            vertex.defined[usize::from(*of_causes)] = true;
        }
        CapabilityPremise::Catchable { input, catch }
            if let Some(v) = input.provided_var()
                && let Some(vertex) = vertices.get_mut(&v.uid) =>
        {
            vertex.checks.push(remember(catch));
            for ty in catch.clauses() {
                ty.walk_held(&mut |held| observe(vertices, held));
            }
        }
        CapabilityPremise::Contains { owner, value }
            if let Some(vertex) = vertices.get_mut(&owner.uid)
                && let Capability::Param(parameter) = &value.item =>
        {
            vertex.observed |= vertex.parameter.replace(parameter).is_some();
            parameter.walk_held(&mut |held| observe(vertices, held));
        }
        CapabilityPremise::TraitEffect {
            owner,
            premise,
            assoc,
        } if let Some(vertex) = vertices.get_mut(&owner.uid) => {
            vertex.observed |= vertex.member.replace((*premise, *assoc)).is_some();
        }
        CapabilityPremise::Contains { owner, value }
            if vertices.contains_key(&owner.uid)
                && !matches!(&value.item, Capability::Param(_))
                && !matches!(&value.item, Capability::Requires(r) if r.ordering().is_some_and(|order| !order.quantified)) =>
        {
            vertices.get_mut(&owner.uid).unwrap().facts.push(value);
            let mut uses = FactUses {
                vertices,
                declarations,
                effects: ReadSlots::new(),
            };
            value.item.walk_held(&mut uses);
            for (a, provided) in uses.effects {
                connect(vertices, owner.uid, a);
                effect_sets.entry(a).or_default().extend(provided);
            }
        }
        _ => premise.walk_held(&mut |held| observe(vertices, held)),
    }
}

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum Source {
    Input(Id),
    Parameter(Id),
    Member(usize, TypeParamId),
}

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
struct Contribution {
    source: Source,
    effect: bool,
    catch: Option<usize>,
    except: BTreeSet<Capability>,
    arguments: Vec<Option<EvaluatedKey>>,
}

impl Contribution {
    fn restate_arguments(&mut self, map: impl Fn(&EvaluatedKey) -> Option<EvaluatedKey>) {
        for argument in &mut self.arguments {
            *argument = argument.as_ref().and_then(&map);
        }
    }

    fn includes(&self, other: &Self) -> bool {
        self.source == other.source
            && self.effect == other.effect
            && ClauseParam::covers_arguments(&self.arguments, &other.arguments)
            && (self.catch.is_none() || self.catch == other.catch)
            && self.except.is_subset(&other.except)
    }
}

struct Solution {
    clauses: HashMap<Id, BTreeSet<Contribution>>,
    checks: BTreeSet<(Contribution, usize)>,
    facts: HashMap<Id, BTreeSet<Rc<LocatedCapability>>>,
    checked_outputs: HashSet<Id>,
    input_bounds: BTreeMap<(Id, bool), Id>,
}

fn same_fixed_set<'a>(
    vars: &mut dyn super::super::Vars,
    allowed: &CapabilitySet,
    facts: impl IntoIterator<Item = &'a Rc<LocatedCapability>>,
    includes: impl Fn(&Capability) -> bool,
) -> bool {
    CapabilitySet::from_items(vars, allowed.items().filter(&includes))
        == CapabilitySet::from_items(
            vars,
            facts
                .into_iter()
                .map(|fact| fact.item.clone())
                .filter(includes),
        )
}

fn fixed_catch_decision(
    vars: &mut dyn super::super::Vars,
    catch: &Catch,
    item: &Capability,
) -> bool {
    match item {
        Capability::Causes(Effect::Raise(raised)) => {
            // An exception and its handlers must be decidable without facts supplied at a use.
            let fixed = |ty: &Type| {
                let mut has_handles = false;
                ty.walk_held(&mut visit_handles(1, |_| has_handles = true));
                !has_handles
                    && !crate::ccl::subst::type_contains_infer(ty)
                    && crate::ccl::free_names::names_in_type(ty).is_empty()
            };
            fixed(&raised.ty)
                && catch.clauses().iter().all(fixed)
                && !matches!(sent(vars, catch.clauses(), &raised.ty), Sent::Partly(_))
        }
        Capability::Every(top) => !top.overlaps_in(vars, &Capability::Every(Family::Raise.top())),
        _ => true,
    }
}

fn feeds_parameter(
    vertices: &HashMap<Id, Vertex<'_>>,
    provided: Id,
    target: Id,
    filter: &Filter,
    catch: Option<usize>,
) -> bool {
    let Some(parameter) = vertices[&target].parameter else {
        return false;
    };
    let facts = &vertices[&provided].facts;
    catch.is_none()
        && filter.of_causes == Some(parameter.of_causes)
        && filter.except.is_empty()
        && filter.discharges.is_empty()
        && filter.stated.len() == facts.len()
        && facts.iter().all(|fact| filter.stated.contains(&fact.item))
        && vertices[&target]
            .outgoing
            .iter()
            .any(|(to, edge, _)| *to == provided && edge.of_causes == Some(parameter.of_causes))
}

fn exact_position(vertices: &HashMap<Id, Vertex<'_>>, p: &Position) -> bool {
    let (a, d) = p.ports;
    let accepted = &vertices[&a];
    let provided = &vertices[&d];
    a != d
        && accepted.bounds.iter().all(|bound| {
            bound.is_some_and(|upper| {
                p.side == Side::Neg || upper.allowed.provided_var().is_none_or(|v| v.uid == d)
            })
        })
        && provided.defined == [true; 2]
        && accepted.checks.is_empty()
        && !accepted.open_effect
        && accepted.outgoing.iter().all(|&(target, filter, catch)| {
            // Reinstating the declared top also reinstates its operand flow.
            (target == d
                && provided.facts.iter().any(|fact| {
                    matches!(&fact.item, Capability::Every(top)
                    if Filter::supplied_through(top).as_ref() == Some(filter))
                }))
                || feeds_parameter(vertices, d, target, filter, catch)
        })
}

/// An exposed result only gets a fixed clause when all of its flows are
/// supplied inside the component. A private source has no caller, and a
/// known empty bound closes an exposed source.
fn closed_outputs(
    vertices: &HashMap<Id, Vertex<'_>>,
    component: &[Id],
    positions: &[&Position],
) -> bool {
    if component.iter().any(|id| {
        let v = &vertices[id];
        v.input || v.open_effect || v.parameter.is_some() || v.member.is_some()
    }) {
        return false;
    }
    let exposed: HashSet<_> = positions
        .iter()
        .flat_map(|p| [p.ports.0, p.ports.1])
        .collect();
    [false, true].into_iter().all(|effects| {
        let targets = |id: Id| {
            vertices[&id]
                .outgoing
                .iter()
                .filter_map(move |(target, filter, _)| {
                    filter
                        .of_causes
                        .is_none_or(|direction| direction == effects)
                        .then_some(*target)
                })
        };
        let mut incoming: HashMap<_, usize> = component.iter().map(|&id| (id, 0)).collect();
        for &id in component {
            for target in targets(id) {
                *incoming
                    .get_mut(&target)
                    .expect("a flow stays in its component") += 1;
            }
        }
        let mut pending: Vec<_> = component
            .iter()
            .copied()
            .filter(|id| {
                vertices[id].empty[usize::from(effects)]
                    || (incoming[id] == 0 && !exposed.contains(id))
            })
            .collect();
        let mut closed = HashSet::new();
        while let Some(id) = pending.pop() {
            if !closed.insert(id) {
                continue;
            }
            for target in targets(id) {
                let remaining = incoming.get_mut(&target).unwrap();
                *remaining -= 1;
                if *remaining == 0 {
                    pending.push(target);
                }
            }
        }
        positions.iter().all(|p| closed.contains(&p.ports.1))
    })
}

/// For each direction the least solution is the union of inputs that reach the
/// vertex. The reduction requires equal admitted and provided sets at a negative
/// position. Other observations of the solution keep the component's premises
/// in the scheme.
fn solve(
    vertices: &HashMap<Id, Vertex<'_>>,
    declarations: &HashMap<Id, &Rc<CapabilityVar>>,
    component: &[Id],
    positions: &[&Position],
    catches: &[Rc<Catch>],
    member_effect: impl Fn(usize, TypeParamId) -> Option<bool>,
) -> Option<Solution> {
    if positions.len() > 1
        && positions.iter().all(|p| p.side == Side::Pos)
        && !closed_outputs(vertices, component, positions)
    {
        return None;
    }
    if component.iter().any(|id| {
        let v = &vertices[id];
        // A negative proxy already supplies its source through an ordinary flow.
        // Its separate premise carries only the open-input marker in reverse.
        if v.input_proxies.iter().any(|proxy| {
            let proxy = &vertices[proxy];
            v.open_effect != proxy.open_effect
                || !proxy.outgoing.iter().any(|(target, filter, _)| {
                    target == id
                        && **filter
                            == (Filter {
                                at: filter.at,
                                ..Default::default()
                            })
                })
        }) {
            return true;
        }
        if v.input {
            if positions.iter().any(|p| p.ports.0 == *id && p.exact) {
                return v.incoming || v.defined != [false; 2] || !v.limits.is_empty();
            }
            v.incoming
                || !v.limits.is_empty()
                || v.defined != [false; 2]
                || v.bounds
                    .iter()
                    .zip(v.empty)
                    .any(|(bound, empty)| bound.is_some() && !empty)
                || v.open_effect == v.empty[1]
                || v.empty == [true; 2]
        } else {
            v.open_effect && !v.incoming && v.parameter.is_none()
        }
    }) {
        return None;
    }

    let mut clauses: HashMap<_, BTreeSet<_>> =
        component.iter().map(|&id| (id, BTreeSet::new())).collect();
    let mut facts: HashMap<_, BTreeSet<_>> =
        component.iter().map(|&id| (id, BTreeSet::new())).collect();
    let mut pending = component
        .iter()
        .flat_map(|&id| {
            vertices[&id]
                .facts
                .iter()
                .map(move |item| (id, Rc::new((*item).clone())))
        })
        .collect::<Vec<_>>();
    let vars = &mut super::super::Closed::default();
    while let Some((id, fact)) = pending.pop() {
        let vertex = &vertices[&id];
        let conditional = matches!(&fact.item, Capability::Requires(r) if r.ordering().is_some());
        // An abstract proof is a value the graph can carry. A bound that
        // would inspect its decision must remain an ordinary solver premise.
        if vertex.input
            || (conditional
                && (vertex.bounds.iter().any(Option::is_some) || !vertex.limits.is_empty()))
        {
            return None;
        }
        if !facts.get_mut(&id).unwrap().insert(Rc::clone(&fact)) {
            continue;
        }
        if vertex
            .checks
            .iter()
            .any(|&check| !fixed_catch_decision(vars, &catches[check], &fact.item))
        {
            return None;
        }
        for &(target, filter, catch) in &vertex.outgoing {
            if !declarations[&target].in_scope(&fact.item) {
                continue;
            }
            if catch.is_some_and(|index| {
                filter
                    .of_causes
                    .is_none_or(|direction| direction == fact.item.of_causes())
                    && !fixed_catch_decision(vars, &catches[index], &fact.item)
            }) {
                return None;
            }
            if conditional
                && filter
                    .stated
                    .iter()
                    .any(|item| matches!(item, Capability::Requires(r) if r.ordering().is_some()))
            {
                // Implication of two conditional proofs can depend on the
                // effect sets supplied at a use.
                return None;
            }
            if let Some(passed) = filter.pass(vars, &fact, declarations[&target].telescope()) {
                pending.push((target, Rc::new(passed)));
            }
        }
    }

    let mut checks = BTreeSet::new();
    let mut exposed = HashSet::new();
    let mut pending: Vec<_> = positions
        .iter()
        .filter(|p| p.side == Side::Pos)
        .map(|p| p.ports.1)
        .collect();
    while let Some(id) = pending.pop() {
        if exposed.insert(id) {
            pending.extend(vertices[&id].outgoing.iter().map(|(target, _, _)| *target));
        }
    }
    let mut origins = Vec::new();
    for p in positions.iter().filter(|p| vertices[&p.ports.0].input) {
        let id = p.ports.0;
        if !p.exact {
            for (direction, empty) in vertices[&id].empty.into_iter().enumerate() {
                if !empty {
                    origins.push((
                        id,
                        Contribution {
                            source: Source::Input(id),
                            effect: direction == 1,
                            catch: None,
                            except: BTreeSet::new(),
                            arguments: p
                                .indices
                                .iter()
                                .map(|(name, _)| Some(EvaluatedKey::Value(name.clone())))
                                .collect(),
                        },
                    ));
                }
            }
        }
    }
    for &id in component {
        let vertex = &vertices[&id];
        if let Some(p) = vertex.parameter {
            if p.catches.is_some() {
                return None;
            }
            origins.push((
                id,
                Contribution {
                    source: Source::Parameter(id),
                    effect: p.of_causes,
                    catch: None,
                    except: p.except.clone(),
                    arguments: p.arguments.clone(),
                },
            ));
        }
        if let Some((premise, assoc)) = vertex.member {
            origins.push((
                id,
                Contribution {
                    source: Source::Member(premise, assoc),
                    effect: member_effect(premise, assoc)?,
                    catch: None,
                    except: BTreeSet::new(),
                    arguments: Vec::new(),
                },
            ));
        }
    }
    // An open clause still feeds the parameters it names. Its direct input is a separate
    // contribution to its provided port. The regenerated clause supplies both routes.
    let open_inputs: HashMap<_, _> = positions
        .iter()
        .filter(|p| p.side == Side::Neg && !p.exact)
        .map(|p| p.ports)
        .collect();
    let mut pending = origins.clone();
    while let Some((id, contribution)) = pending.pop() {
        let vertex = &vertices[&id];
        if !clauses.get_mut(&id).unwrap().insert(contribution.clone()) {
            continue;
        }
        let effect = contribution.effect;
        if effect {
            for &check in &vertex.checks {
                if contribution.catch.is_some() || !contribution.except.is_empty() {
                    return None;
                }
                checks.insert((contribution.clone(), check));
            }
        }
        for &(target, filter, catch) in &vertex.outgoing {
            if filter.of_causes.is_some_and(|d| d != effect) {
                continue;
            }
            if contribution.source == Source::Input(id)
                && open_inputs.get(&id).is_some_and(|&provided| {
                    feeds_parameter(vertices, provided, target, filter, catch)
                })
            {
                continue;
            }
            let mut next = contribution.clone();
            let scope = declarations[&target];
            let at_target = |key: &EvaluatedKey| {
                filter.key_at_target(key).filter(|key| match key {
                    EvaluatedKey::Value(name) => scope.binds_key(name),
                    EvaluatedKey::Literal(_) => true,
                })
            };
            next.restate_arguments(at_target);
            next.except = next
                .except
                .iter()
                .map(|cap| cap.map_exclusion_keys(&at_target))
                .collect::<Option<_>>()?;
            if !filter.stated.is_empty() {
                // Subtracting listed items when feeding the same parameter can only
                // deliver part of the parameter's own contribution.
                if next.source == Source::Parameter(target) && catch.is_none() {
                    continue;
                }
                return None;
            }
            if let Some(catch) = catch.filter(|_| effect) {
                if next.catch.is_some()
                    || !next.except.is_empty()
                    || filter.exclusions(effect).next().is_some()
                {
                    return None;
                }
                checks.insert((next.clone(), catch));
                next.catch = Some(catch);
            }
            next.except.extend(filter.exclusions(effect));
            pending.push((target, next));
        }
    }
    if origins.iter().any(|(id, origin)| {
        !matches!(origin.source, Source::Input(_))
            && (!facts[id].is_empty() || clauses[id].iter().any(|c| !origin.includes(c)))
    }) {
        return None;
    }
    let parameter_contribution = |c: &Contribution| {
        let Source::Parameter(id) = c.source else {
            return None;
        };
        if c.catch.is_some() {
            return None;
        }
        let mut parameter = vertices[&id].parameter.unwrap().clone();
        parameter.except = c.except.clone();
        parameter.arguments = c.arguments.clone();
        Some(parameter)
    };
    let within =
        |vars: &mut dyn super::super::Vars, upper: &Upper, id: Id, target: Id, of_causes: bool| {
            let symbolic = clauses[&id]
                .iter()
                .filter(|c| c.effect == of_causes)
                .all(|c| {
                    clauses[&target].iter().any(|upper| {
                        upper.includes(c)
                            || parameter_contribution(upper)
                                .zip(parameter_contribution(c))
                                .is_some_and(|(upper, lower)| upper.includes(vars, &lower))
                    })
                });
            if !symbolic {
                return false;
            }
            let mut required = facts[&id]
                .iter()
                .filter(|f| f.item.of_causes() == of_causes)
                .peekable();
            if required.peek().is_none() {
                return true;
            }
            let fixed =
                CapabilitySet::from_items(vars, facts[&target].iter().map(|f| f.item.clone()));
            required.all(|f| upper.admits_in(vars, &fixed, &f.item))
        };
    let mut checked_outputs = HashMap::<Id, [bool; 2]>::new();
    for &id in component {
        let vertex = &vertices[&id];
        if vertex.input {
            continue;
        }
        for upper in &vertex.limits {
            let exposed = exposed.contains(&id);
            if exposed
                && (!matches!(upper.blame, Blame::Clause(_))
                    || !upper.forbidden.is_empty()
                    || !vertex.outgoing.is_empty()
                    || !vertex.checks.is_empty()
                    || !positions
                        .iter()
                        .any(|p| p.side == Side::Pos && p.ports == (id, id)))
            {
                return None;
            }
            let directions = [(false, upper.of_requires), (true, upper.of_causes)]
                .into_iter()
                .filter_map(|(direction, active)| active.then_some(direction));
            if let Some(target) = upper.allowed.provided_var() {
                if !directions.clone().all(|d| {
                    within(vars, upper, id, target.uid, d)
                        && (!exposed || within(vars, upper, target.uid, id, d))
                }) {
                    return None;
                }
                if exposed {
                    checked_outputs.entry(id).or_default();
                }
            } else if !facts[&id].iter().all(|f| upper.admits(vars, &f.item))
                || !clauses[&id].iter().all(|c| {
                    let bound = match c.source {
                        Source::Parameter(id) => {
                            Some(&vertices[&id].parameter.unwrap().param.clause_except)
                        }
                        _ => None,
                    };
                    let allowed = Every::of_direction(c.effect).less(
                        vars,
                        c.except.iter().chain(bound.into_iter().flatten()).cloned(),
                    );
                    upper.admits(vars, &Capability::Every(allowed))
                })
            {
                return None;
            } else if exposed {
                // The stated set covers every contribution to this terminal output.
                // At a use the ordinary clause checks against the same set.
                let allowed = upper.allowed.known_set().expect("a fixed limit");
                for direction in directions {
                    if !same_fixed_set(vars, allowed, &facts[&id], |item| {
                        item.of_causes() == direction
                    }) {
                        return None;
                    }
                    checked_outputs.entry(id).or_default()[usize::from(direction)] = true;
                }
            }
        }
        for (direction, upper) in vertex.bounds.iter().enumerate() {
            let Some(upper) = upper else { continue };
            if exposed.contains(&id) {
                return None;
            }
            let of_causes = direction == 1;
            if let Some(target) = upper.allowed.provided_var() {
                if !within(vars, upper, id, target.uid, of_causes) {
                    return None;
                }
            } else if clauses[&id].iter().any(|c| c.effect == of_causes)
                || !facts[&id]
                    .iter()
                    .filter(|f| f.item.of_causes() == of_causes)
                    .all(|f| upper.admits(vars, &f.item))
            {
                return None;
            }
        }
    }
    let mut input_bounds = BTreeMap::new();
    let equivalent = positions.iter().all(|p| {
        let (a, d) = p.ports;
        if clauses[&d]
            .iter()
            .any(|c| c.except.iter().any(|item| !declarations[&d].in_scope(item)))
        {
            return false;
        }
        if p.exact {
            return vertices[&a]
                .bounds
                .iter()
                .enumerate()
                .all(|(direction, upper)| {
                    let upper = upper.unwrap();
                    let of_causes = direction == 1;
                    let mut contributions = clauses[&d].iter().filter(|c| c.effect == of_causes);
                    if let Some(allowed) = upper.allowed.provided_var() {
                        if allowed.uid != d {
                            // This port checks its actual input against a separately
                            // determined parameter. The input must not feed that parameter.
                            let Some(Contribution {
                                source: Source::Parameter(parameter),
                                catch: None,
                                except,
                                arguments,
                                ..
                            }) = contributions.next()
                            else {
                                return false;
                            };
                            if p.side != Side::Neg
                                || contributions.next().is_some()
                                || !arguments.is_empty()
                                || !except.is_empty()
                                || facts[&d].iter().any(|f| f.item.of_causes() == of_causes)
                                || vertices[&a].outgoing.iter().any(|(_, filter, _)| {
                                    filter.of_causes.is_none_or(|f| f == of_causes)
                                })
                                || !within(vars, upper, d, allowed.uid, of_causes)
                                || !within(vars, upper, allowed.uid, d, of_causes)
                            {
                                return false;
                            }
                            input_bounds.insert((a, of_causes), *parameter);
                            return true;
                        }
                        if p.side == Side::Pos
                            && vertices[&a].outgoing.iter().all(|(_, filter, _)| {
                                filter.of_causes.is_some_and(|d| d != of_causes)
                            })
                        {
                            return true;
                        }
                        // Emitting this ordinary type infers each parameter in the clause
                        // from the actual callback. Preserve exactly the original feeds.
                        let feeds = |id| {
                            vertices[&a].outgoing.iter().any(|(target, filter, _)| {
                                *target == id && filter.of_causes == Some(direction == 1)
                            })
                        };
                        return contributions.clone().all(|c| {
                            c.catch.is_none()
                                && matches!(c.source, Source::Parameter(id) if feeds(id))
                        }) && vertices[&a].outgoing.iter().all(|(target, filter, _)| {
                            filter.of_causes != Some(direction == 1)
                                || contributions
                                    .clone()
                                    .any(|c| c.source == Source::Parameter(*target))
                        });
                    }
                    if contributions.count() != 0 {
                        return false;
                    }
                    same_fixed_set(
                        vars,
                        upper.allowed.known_set().expect("a fixed allowance"),
                        &facts[&d],
                        |item| item.of_causes() == of_causes,
                    )
                });
        }
        let feeds = vertices[&a]
            .outgoing
            .iter()
            .filter_map(|&(target, filter, catch)| {
                (open_inputs.contains_key(&a)
                    && feeds_parameter(vertices, d, target, filter, catch))
                .then_some(Source::Parameter(target))
            });
        let provided = &clauses[&d];
        facts[&a] == facts[&d]
            && clauses[&a].iter().all(|c| provided.contains(c))
            && provided
                .iter()
                .all(|c| clauses[&a].contains(c) || feeds.clone().any(|source| source == c.source))
            && feeds
                .clone()
                .all(|source| provided.iter().any(|c| c.source == source))
    });
    if !equivalent {
        return None;
    }
    for (&id, fixed) in &checked_outputs {
        clauses
            .get_mut(&id)
            .unwrap()
            .retain(|c| !fixed[usize::from(c.effect)]);
    }
    Some(Solution {
        clauses,
        checks,
        facts,
        checked_outputs: checked_outputs.into_keys().collect(),
        input_bounds,
    })
}

pub(super) fn generalize(
    solver: &mut Solver,
    definition: Option<&Telescope>,
    poly: &mut PolyType,
) -> bool {
    if poly.capability_scheme.parameters.is_empty() {
        return false;
    }
    // Ordinary bounds expose variant positions just as the scheme's body does.
    // A quantified position must expose the same storage roots as its enclosing scope.
    let mut scheme_positions = Vec::new();
    positions(solver, &poly.body, Side::Pos, &[], &mut scheme_positions);
    for p in &poly.params {
        for (lower, _) in &p.lower {
            positions(solver, lower, Side::Pos, &[], &mut scheme_positions);
        }
        for upper in p
            .bound()
            .or_else(|| p.kind.family_bound())
            .into_iter()
            .chain(p.upper.iter().map(|(upper, _)| upper))
        {
            positions(solver, upper, Side::Neg, &[], &mut scheme_positions);
        }
    }
    for relation in &poly.subtypes {
        let Some(binders) = relation.pointwise_binders() else {
            continue;
        };
        positions(
            solver,
            &relation.lower,
            Side::Pos,
            binders,
            &mut scheme_positions,
        );
        positions(
            solver,
            &relation.upper,
            Side::Neg,
            binders,
            &mut scheme_positions,
        );
    }
    for requirement in &poly.requires {
        if !requirement.terms.is_empty() {
            continue;
        }
        for operand in &requirement.args {
            positions(
                solver,
                operand,
                Side::Pos,
                &requirement.binders,
                &mut scheme_positions,
            );
        }
        for (_, bound) in &requirement.assoc {
            positions(
                solver,
                bound,
                Side::Neg,
                &requirement.binders,
                &mut scheme_positions,
            );
        }
    }
    let mut scheme = std::mem::take(&mut poly.capability_scheme);
    let declarations: HashMap<_, &Rc<CapabilityVar>> =
        scheme.parameters.iter().map(|v| (v.uid, v)).collect();
    let mut vertices: HashMap<_, Vertex> = declarations
        .keys()
        .map(|&id| (id, Vertex::default()))
        .collect();
    let mut catches = Vec::new();
    let mut effect_sets = ReadSlots::new();
    for premise in &scheme.premises {
        record(
            &mut vertices,
            &declarations,
            &mut effect_sets,
            &mut catches,
            premise,
        );
    }
    scheme_positions
        .retain(|p| vertices.contains_key(&p.ports.0) && vertices.contains_key(&p.ports.1));
    let mut empty_clauses = HashSet::new();
    for p in &mut scheme_positions {
        p.exact = exact_position(&vertices, p);
        if p.exact && vertices[&p.ports.0].empty == [true; 2] {
            empty_clauses.insert(p.ports);
        }
    }
    // One clause family needs a consistent telescope at every occurrence of
    // its ports. Closed empty clauses have no indices to transport.
    let mut placements = HashMap::<Id, &Position>::new();
    let mut expected = HashMap::<Id, usize>::new();
    for p in &scheme_positions {
        let (a, d) = p.ports;
        let occurrence = usize::from(!empty_clauses.contains(&p.ports));
        for id in std::iter::once(a).chain((a != d).then_some(d)) {
            *expected.entry(id).or_default() += occurrence;
            if placements.insert(id, p).is_some_and(|old| {
                old.ports != p.ports
                    || old.side != p.side
                    || occurrence != 0 && !super::same_binders(&old.indices, &p.indices)
            }) {
                vertices.get_mut(&id).unwrap().observed = true;
            }
        }
    }
    let mut pairs = HashSet::new();
    scheme_positions.retain(|p| pairs.insert(p.ports));
    let mut observations = HashMap::<Id, usize>::new();
    let mut expression_sets = ReadSlots::new();
    let mut inferred_types = HashSet::new();
    // A closed empty clause can be written at every occurrence of its pair. A use
    // of either port outside the pair still observes the variable itself.
    let mut observe = ClauseUses {
        empty_clauses: &empty_clauses,
        declarations: &declarations,
        expression_sets: &mut expression_sets,
        inferred_types: &mut inferred_types,
        effect_sets: &mut effect_sets,
        expression_types: Vec::new(),
        visit: visit_handles(2, |held| {
            if let Held::Capability(v) = held
                && declarations.contains_key(&v.uid)
            {
                *observations.entry(v.uid).or_default() += 1;
            }
        }),
    };
    poly.walk_held(&mut observe);
    for r in &scheme.orderings {
        r.walk_held(&mut observe);
    }
    drop(observe);
    for (&accepted, provided) in effect_sets.iter().chain(&expression_sets) {
        for &provided in provided {
            if accepted != provided {
                connect(&mut vertices, accepted, provided);
            }
        }
    }

    for (&id, vertex) in &mut vertices {
        vertex.observed |=
            observations.get(&id).copied().unwrap_or(0) != expected.get(&id).copied().unwrap_or(0);
    }
    for (index, p) in scheme_positions.iter().enumerate() {
        let (a, d) = p.ports;
        let accepted = vertices.get_mut(&a).unwrap();
        accepted.position = Some(index);
        accepted.input = p.side == Side::Neg || (a != d && !p.exact);
        if a != d {
            connect(&mut vertices, a, d);
        }
    }

    let mut visited = HashSet::new();
    let mut eliminated = HashSet::new();
    let mut catch_bounds = Vec::new();
    let mut replacements = HashMap::new();
    let mut effect_replacements = HashMap::new();
    let mut names = crate::ccl::free_names::HeldNames::default();
    let mut spellings = poly
        .params
        .iter()
        .map(|p| p.param.spelling.clone())
        .collect();
    // The same proof can discharge a private component without a type position.
    // Start with positions to keep the order of named parameters stable.
    for seed in scheme_positions
        .iter()
        .map(|p| p.ports.0)
        .chain(scheme.parameters.iter().map(|v| v.uid))
    {
        let mut pending = vec![seed];
        let mut component = Vec::new();
        while let Some(id) = pending.pop() {
            if visited.insert(id) {
                component.push(id);
                pending.extend(&vertices[&id].neighbors);
            }
        }
        if component.is_empty()
            || component.iter().any(|id| {
                let vertex = &vertices[id];
                if vertex.observed || !vertex.input {
                    return vertex.observed;
                }
                let Some(definition) = definition else {
                    return true;
                };
                let position = vertex.position.map(|i| &scheme_positions[i]);
                if position.is_some_and(|p| p.exact) {
                    return false;
                }
                let indices = position.map_or(&[][..], |p| p.indices.as_slice());
                // A new clause family is declared outside the relation that exposed its input.
                if indices.iter().any(|(_, domain)| {
                    names
                        .in_type(
                            domain,
                            crate::ccl::free_names::Reads {
                                capabilities: true,
                                ..crate::ccl::free_names::EVERY_READ
                            },
                        )
                        .iter()
                        .any(|name| !definition.contains(name))
                }) {
                    return true;
                }
                declarations[id].telescope.iter().any(|name| {
                    !definition.contains(name)
                        && !indices.iter().any(|(index, _)| index == name)
                        && !binds_value(solver, name)
                })
            })
        {
            continue;
        }
        let mut indices: Vec<_> = component
            .iter()
            .filter_map(|id| vertices[id].position)
            .collect();
        indices.sort_unstable();
        let positions: Vec<_> = indices.iter().map(|&i| &scheme_positions[i]).collect();
        let Some(Solution {
            clauses,
            checks,
            facts,
            checked_outputs,
            input_bounds,
        }) = solve(
            &vertices,
            &declarations,
            &component,
            &positions,
            &catches,
            |premise, assoc| {
                let requirement = poly.requires.get(premise)?;
                // An outer member does not stand for a proof applied to a
                // family of operands under its own binders.
                if !requirement.binders.is_empty() {
                    return None;
                }
                requirement
                    .trait_
                    .effect_assocs
                    .iter()
                    .find(|p| p.param.id == assoc)
                    .map(|p| p.of_causes)
            },
        )
        else {
            continue;
        };
        // Without a type position, only a fixed solution can remove the
        // entire component. A symbolic check still has to run at each use.
        if positions.is_empty()
            && (!checks.is_empty() || clauses.values().any(|items| !items.is_empty()))
        {
            continue;
        }
        // An inferred expression reads a set. Its accepting and providing
        // positions must agree, including the arguments of each clause.
        let declared = |c: &Contribution| match c.source {
            Source::Parameter(id) => {
                let parameter = vertices[&id].parameter.unwrap().param.id;
                poly.params.iter().any(|p| p.param.id == parameter)
            }
            Source::Input(_) | Source::Member(..) => true,
        };
        let expressions = || {
            component
                .iter()
                .flat_map(|&accepted| read_slots(&expression_sets, accepted))
        };
        if expressions().any(|pair @ (a, b)| {
            // A type can itself accept arguments. Only an evaluation
            // annotation is a pure read of a symbolic clause.
            facts[&a] != facts[&b]
                || clauses[&a] != clauses[&b]
                || inferred_types.contains(&pair) && !clauses[&a].is_empty()
                || !clauses[&a].iter().all(declared)
        }) {
            continue;
        }
        let effects: Vec<_> = component
            .iter()
            .flat_map(|&accepted| read_slots(&effect_sets, accepted))
            .collect();
        let ordering_is_discharged = |order: &crate::ccl::capabilities::OrderableIfRequiredBy| {
            order.capabilities.cannot_order_statically()
                || ports(&order.capabilities).is_some_and(|(accepted, provided)| {
                    effect_sets
                        .get(&accepted)
                        .is_some_and(|reads| reads.contains(&provided))
                        && clauses.get(&provided).is_some_and(|contributions| {
                            contributions.iter().all(|c| !c.effect)
                                && facts[&provided]
                                    .iter()
                                    .all(|fact| !fact.item.may_order_by_family())
                        })
                })
        };
        let mut in_definition = |item: &Capability| {
            names
                .in_capability(item.as_ref())
                .iter()
                .all(|name| definition.is_some_and(|scope| scope.contains(name)))
        };
        if positions
            .iter()
            .map(|p| p.ports.1)
            .chain(expressions().map(|(_, provided)| provided))
            .any(|id| {
                facts[&id].iter().any(|fact| {
                    let Capability::Requires(requirement) = &fact.item else {
                        return false;
                    };
                    requirement.ordering().is_some_and(|order| {
                        !ordering_is_discharged(order) && !in_definition(&fact.item)
                    })
                })
            })
        {
            // The native proof can name an iteration's private types. An
            // ordinary capability clause cannot move those names out of scope.
            continue;
        }
        // A projected set is a type-level read at a use. It may name declared
        // parameters and captured places, not an iteration's private places.
        if effects.iter().any(|&(_, d)| {
            facts[&d]
                .iter()
                .any(|fact| fact.item.of_causes() && !in_definition(&fact.item))
                || clauses[&d].iter().any(|c| {
                    c.effect && (!declared(c) || c.except.iter().any(|item| !in_definition(item)))
                })
        }) {
            continue;
        }
        // Fixed items cross a flow edge only if the target binds the names they read.
        // A clause parameter can later supply any item from the definition's scope.
        if component.iter().any(|id| {
            !clauses[id].is_empty()
                && !definition.is_some_and(|definition| {
                    definition
                        .iter()
                        .all(|name| declarations[id].telescope.contains(name))
                })
        }) {
            continue;
        }
        if checks.iter().any(|&(_, catch)| {
            catches[catch].clauses().iter().any(|ty| {
                crate::ccl::free_names::names_in_type(ty)
                    .iter()
                    .any(|name| !definition.is_some_and(|definition| definition.contains(name)))
            })
        }) {
            continue;
        }

        let mut parameters = HashMap::new();
        let mut shared = BTreeSet::new();
        for p in &positions {
            for c in &clauses[&p.ports.1] {
                let key = (c.source, c.effect);
                if c.source != Source::Input(p.ports.0) || c.catch.is_some() || !c.except.is_empty()
                {
                    shared.insert(key);
                }
            }
        }
        for (_, provided) in expressions() {
            shared.extend(clauses[&provided].iter().map(|c| (c.source, c.effect)));
        }
        for &(_, d) in &effects {
            shared.extend(
                clauses[&d]
                    .iter()
                    .filter(|c| c.effect)
                    .map(|c| (c.source, true)),
            );
        }
        for (input, _) in &checks {
            shared.insert((input.source, true));
        }
        for &(input, effect) in input_bounds.keys() {
            shared.insert((Source::Input(input), effect));
        }
        if shared.iter().any(|(source, _)| {
            let Source::Input(id) = source else {
                return false;
            };
            let index = vertices[id].position.expect("an input is a type position");
            scheme_positions[index].side == Side::Pos
        }) {
            continue;
        }
        for (source, effect) in shared {
            let parameter = match source {
                Source::Parameter(id) => {
                    ClauseParam::whole(Rc::clone(&vertices[&id].parameter.unwrap().param), effect)
                }
                Source::Member(premise, assoc) => {
                    let requirement = Rc::make_mut(&mut poly.requires[premise]);
                    if let Some((_, member)) =
                        requirement.effect_assoc.iter().find(|(id, _)| *id == assoc)
                    {
                        member.clone()
                    } else {
                        let declared = requirement
                            .trait_
                            .effect_assocs
                            .iter()
                            .find(|p| p.param.id == assoc)
                            .unwrap();
                        let parameter = TypeParam::declared_except(
                            format!("_::{}", declared.param.spelling),
                            declared.param.clause_except.clone(),
                            declared.param.bound_at,
                        );
                        let kind = if effect {
                            crate::ccl::nominal::effect()
                        } else {
                            crate::ccl::nominal::context()
                        };
                        poly.params.push(PolyParam::with_bound(
                            Rc::clone(&parameter),
                            Some(Type::Nominal(kind, Vec::new())),
                            declared.param.bound_at,
                        ));
                        let member = ClauseParam::whole(parameter, effect);
                        requirement.effect_assoc.push((assoc, member.clone()));
                        member
                    }
                }
                Source::Input(id) => {
                    let (stem, kind) = if effect {
                        ("E", crate::ccl::nominal::effect())
                    } else {
                        ("R", crate::ccl::nominal::context())
                    };
                    let spelling = fresh_clause_spelling(&mut spellings, stem);
                    let position = vertices[&id].position.expect("an input is a type position");
                    let indices = &scheme_positions[position].indices;
                    // A checked input with no outgoing flow contributes only
                    // a whole-set bound F <: E. There is no call at an index.
                    let declaration =
                        if indices.is_empty() || input_bounds.contains_key(&(id, effect)) {
                            PolyParam::with_bound(
                                TypeParam::declared(spelling),
                                Some(Type::Nominal(kind, Vec::new())),
                                None,
                            )
                        } else {
                            ClauseParam::family(
                                spelling,
                                effect,
                                indices.iter().map(|(_, domain)| domain.clone()).collect(),
                            )
                        };
                    let parameter = ClauseParam::whole(Rc::clone(&declaration.param), effect);
                    poly.params.push(declaration);
                    parameter
                }
            };
            parameters.insert((source, effect), parameter);
        }
        let materialize = |c: &Contribution| {
            let mut parameter = parameters[&(c.source, c.effect)].clone();
            parameter.arguments = c.arguments.clone();
            parameter.except.extend(c.except.iter().cloned());
            parameter.except.extend(
                c.catch
                    .into_iter()
                    .flat_map(|catch| catches[catch].excluded_raises()),
            );
            parameter
        };
        let binder = match poly.body.former() {
            Type::Fun { binder, .. } => binder,
            _ => &crate::ccl::FunBinder::None,
        };
        for (mut input, catch) in checks {
            // A handler checks the call before its effects leave the local
            // scope. Its exported premise can only name keys visible there.
            input.restate_arguments(|key| {
                key.mapped_names(&|name| {
                    (binder.binds(name) || definition.is_some_and(|scope| scope.contains(name)))
                        .then(|| EvaluatedKey::Value(name.clone()))
                })
            });
            catch_bounds.push(CapabilityPremise::catchable_by(
                materialize(&input),
                Rc::clone(&catches[catch]),
                binder,
            ));
        }
        for (&(input, effect), &bound) in &input_bounds {
            let lower = &parameters[&(Source::Input(input), effect)].param;
            let upper = &parameters[&(Source::Parameter(bound), effect)].param;
            poly.params
                .iter_mut()
                .find(|p| p.param.id == lower.id)
                .unwrap()
                .upper
                .push((Type::Param(Rc::clone(upper)), vertices[&input].at));
        }
        let fixed_at = |id, effects_only: bool| {
            CapabilitySet::from_items(
                &mut super::super::Closed::default(),
                facts[&id].iter().filter_map(|fact| match &fact.item {
                    item if effects_only && !item.of_causes() => None,
                    Capability::Requires(r)
                        if r.ordering()
                            .is_some_and(|order| ordering_is_discharged(order)) =>
                    {
                        None
                    }
                    item => Some(item.clone()),
                }),
            )
        };
        let read = |provided, effects_only: bool| {
            let mut set = fixed_at(provided, effects_only);
            let clauses = &clauses[&provided];
            set.params.extend(
                clauses
                    .iter()
                    .filter(|c| {
                        (!effects_only || c.effect)
                            && !clauses.iter().any(|other| *c != other && other.includes(c))
                    })
                    .map(materialize),
            );
            Capabilities::known(set)
        };
        for pair @ (_, provided) in expressions() {
            replacements.insert(pair, read(provided, false));
        }
        for pair @ (_, provided) in effects {
            effect_replacements.insert(pair, read(provided, true));
        }
        for p in positions {
            let fixed = fixed_at(p.ports.1, false);
            let clauses = &clauses[&p.ports.1];
            let params = clauses
                .iter()
                .filter(|c| {
                    parameters.contains_key(&(c.source, c.effect))
                        && !clauses.iter().any(|other| *c != other && other.includes(c))
                        && !input_bounds.contains_key(&(p.ports.0, c.effect))
                })
                .map(materialize)
                .chain(
                    [false, true]
                        .into_iter()
                        .filter(|effect| input_bounds.contains_key(&(p.ports.0, *effect)))
                        .map(|effect| parameters[&(Source::Input(p.ports.0), effect)].clone()),
                )
                .collect();
            replacements.insert(
                p.ports,
                Capabilities::from_clause(CapabilityClause {
                    set: CapabilitySet { params, ..fixed },
                    at: vertices[&p.ports.0].at,
                    check_input: p.exact || checked_outputs.contains(&p.ports.0),
                    open_requires: clauses
                        .iter()
                        .any(|c| !c.effect && !parameters.contains_key(&(c.source, false))),
                    open_causes: clauses
                        .iter()
                        .any(|c| c.effect && !parameters.contains_key(&(c.source, true))),
                    ..Default::default()
                }),
            );
        }
        eliminated.extend(component);
    }

    if !eliminated.is_empty() {
        scheme.parameters.retain(|v| !eliminated.contains(&v.uid));
        scheme.premises.retain(|p| {
            let mut keep = true;
            p.walk_held(&mut |held| {
                if let Held::Capability(v) = held {
                    keep &= !eliminated.contains(&v.uid);
                }
            });
            keep
        });
    }
    scheme.premises.extend(catch_bounds);
    poly.capability_scheme = scheme;
    if !replacements.is_empty() || !effect_replacements.is_empty() {
        let mut replace = ReplaceClauses {
            solver,
            replacements: &replacements,
            effect_replacements: &effect_replacements,
            terms: PredMemo::default(),
        };
        poly.rewrite_held(&mut replace);
    }
    !eliminated.is_empty()
}

struct ReplaceClauses<'a> {
    solver: &'a mut Solver,
    replacements: &'a HashMap<Ports, Capabilities>,
    effect_replacements: &'a HashMap<Ports, Capabilities>,
    terms: PredMemo,
}

impl HeldRewriter for ReplaceClauses<'_> {
    fn finish_type(&mut self, ty: &mut Type) -> bool {
        super::close_projected_type(self.solver, ty)
    }

    fn capabilities(&mut self, capabilities: &Capabilities) -> Option<Capabilities> {
        self.replacements.get(&ports(capabilities)?).cloned()
    }

    fn effect_set(&mut self, capabilities: &Capabilities) -> Option<Capabilities> {
        self.effect_replacements.get(&ports(capabilities)?).cloned()
    }

    fn held_term(&mut self, held: &mut dyn TermHolder) -> bool {
        let terms = self.terms.clone();
        rewrite_held_term(&terms, held, |term| term.rewrite_held(self))
    }
}
