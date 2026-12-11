//! Generalization of the checked constraint graph.

use super::Solver;
use super::held::{Held, HeldKey, HeldRewriter, HeldVisitor, HoldsSolverState, visit_handles};
use super::traits::{InstanceTable, entails_value_comparison};
use super::transport::Side;
use crate::ccl::capabilities::{
    Capability, CapabilityFlow, CapabilityPremise, CapabilityScheme, CapabilityVar,
    CapabilityVarId, Requirement, registered_ordering,
};
use crate::ccl::free_names::{EVERY_READ, HeldNames, POSSIBLE_READS};
use crate::ccl::infer_var::{InferBounds, Telescope, has_suspended_memberships};
use crate::ccl::subst::Subst;
use crate::ccl::ty::{
    FunKindVar, FunKindVarId, FunctionKindBound, FunctionKindScheme, HeldTerm, KindPin, PolyType,
    SubtypeContext, SubtypeRequirement, TraitRequirement, TypeLetExit, TypeParam, TypeParamId,
    TypeParameterBinding,
};
use crate::ccl::{Bound, InferVar, InferVarId, Level, Name, Type};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

mod clauses;
mod entailment;

pub(super) fn fresh_clause_spelling(
    taken: &mut HashSet<smol_str::SmolStr>,
    stem: &str,
) -> smol_str::SmolStr {
    (0..)
        .map(|i| match i {
            0 => smol_str::SmolStr::new(stem),
            i => smol_str::SmolStr::new(format!("{stem}{i}")),
        })
        .find(|s| taken.insert(s.clone()))
        .expect("an unbounded supply of spellings")
}

/// The native constraints of a scheme after elimination.
#[derive(Debug, Default)]
pub(super) struct Reduction {
    representatives: HashMap<InferVarId, Replacement>,
    bounds: HashMap<InferVarId, InferBounds>,
    term_type_witnesses: HashMap<InferVarId, Type>,
}

/// The witness for an eliminated variable, with the substitution into its scope.
#[derive(Debug, Clone)]
struct Replacement {
    variable: Rc<InferVar>,
    into: Subst,
}

impl Reduction {
    #[cfg(test)]
    pub(super) fn of<'t>(
        solver: &mut Solver,
        cutoff: Level,
        roots: impl IntoIterator<Item = &'t Type>,
    ) -> Self {
        let inventory = Inventory::of(solver, cutoff, roots);
        Self::from_inventory(solver, cutoff, &Telescope::empty(), &inventory)
    }

    fn from_inventory(
        solver: &mut Solver,
        cutoff: Level,
        definition: &Telescope,
        inventory: &Inventory,
    ) -> Self {
        let mut originals = inventory.variables.clone();
        let mut graph = Graph::of(solver, cutoff, definition, inventory);
        let mut reduction = Self::default();
        let allows_element_view = |solver: &Solver, v: &InferVar| {
            inventory.has_only_subtype_bounds(solver, v) && !v.names_domain(solver)
        };
        let mut constrained_views = HashSet::new();
        for mut class in graph.equality_components(|relation, a, b| {
            relation.lower.subst.is_id()
                && relation.upper.subst.is_id()
                && a.level(solver) > cutoff
                && b.level(solver) > cutoff
                && !a.is_barrier()
                && !b.is_barrier()
                && a.telescope.iter().eq(b.telescope.iter())
                && a.has_same_witness_scope(solver, b)
        }) {
            class.sort_unstable_by_key(|id| (graph.vertices[id].variable.level(solver), *id));
            let representative = Rc::clone(&graph.vertices[&class[0]].variable);
            if representative
                .telescope
                .iter()
                .any(|n| n.elem_index().is_some())
                && class
                    .iter()
                    .any(|id| !allows_element_view(solver, &graph.vertices[id].variable))
            {
                constrained_views.insert(representative.uid);
            }
            for &id in &class[1..] {
                let replacement = Replacement {
                    variable: Rc::clone(&representative),
                    into: Subst::id(),
                };
                graph.identify(solver, id, &replacement);
                reduction.representatives.insert(id, replacement);
            }
        }
        // An element index belongs to the stored refinement. A suspension that names
        // it uses the source parameter at the substituted arguments.
        let mut views: Vec<_> = originals
            .iter()
            .filter(|view| {
                view.level(solver) > cutoff
                    && view
                        .telescope
                        .iter()
                        .any(|name| name.elem_index().is_some())
                    && allows_element_view(solver, view)
            })
            .filter_map(|view| element_view(solver, view).map(|source| (view, source)))
            .collect();
        views.sort_unstable_by_key(|(view, _)| view.uid);
        for (view, (mut variable, mut into)) in views {
            let id = reduction.representative(view).uid;
            if constrained_views.contains(&id) || reduction.representatives.contains_key(&id) {
                continue;
            }
            // Whole-variable equalities may already have moved the view or its source.
            while let Some(earlier) = reduction.representatives.get(&variable.uid) {
                into = Subst::then_in(solver, &earlier.into, &into, &earlier.variable.telescope);
                variable = Rc::clone(&earlier.variable);
            }
            if variable.level(solver) <= cutoff
                || !reduction.can_place(solver, cutoff, definition, id, &variable)
            {
                continue;
            }
            let replacement = Replacement { variable, into };
            graph.identify(solver, id, &replacement);
            reduction.representatives.insert(id, replacement);
        }
        while let Some(id) = graph.pending.pop_first() {
            let Some(vertex) = graph.vertices.get(&id) else {
                continue;
            };
            if !vertex.private {
                continue;
            }
            // An extremal bound witnesses an existential variable when it entails
            // the other bounds on its side and fits the original's scope.
            let candidate = [
                (&vertex.incidences.below, true),
                (&vertex.incidences.above, false),
            ]
            .into_iter()
            .filter(|&(_, below)| below || vertex.result_source.is_none())
            .find_map(|(side, below)| graph.witness(solver, cutoff, vertex, side, below));
            let Some(candidate) = candidate else { continue };
            if (vertex.result_source.is_some()
                || vertex.independent_kind
                || vertex.variable.stands_for(solver).is_some()
                || !vertex.variable.suspensions(solver).is_empty())
                && !vertex
                    .variable
                    .telescope
                    .iter()
                    .eq(candidate.variable.telescope.iter())
                && !reduction.can_place(solver, cutoff, definition, id, &candidate.variable)
            {
                continue;
            }
            graph.identify(solver, id, &candidate);
            reduction.representatives.insert(id, candidate);
        }
        let representatives: HashSet<_> = reduction
            .representatives
            .values()
            .map(|r| r.variable.uid)
            .collect();
        for mut class in graph.equality_components(|relation, a, b| {
            a.level(solver) > cutoff
                && b.level(solver) > cutoff
                && !a.is_barrier()
                && !b.is_barrier()
                && a.has_same_witness_scope(solver, b)
                && same_typed_telescope(solver, definition, relation, a, b)
        }) {
            class.sort_unstable_by_key(|id| (graph.vertices[id].variable.level(solver), *id));
            // Every family in the cycle is equal pointwise. Choose a representative
            // for each kind so identifying families preserves their kind incidences.
            let mut by_kind = HashMap::new();
            for id in class {
                let variable = &graph.vertices[&id].variable;
                let representative = by_kind
                    .entry(variable.fun_kind().uid)
                    .or_insert_with(|| Rc::clone(variable));
                if id == representative.uid {
                    continue;
                }
                if representatives.contains(&id)
                    || !inventory.has_only_subtype_bounds(solver, variable)
                    || variable.names_domain(solver)
                    || variable.stands_for(solver).is_some()
                    || variable
                        .suspensions(solver)
                        .iter()
                        .any(|(_, reading)| has_suspended_memberships(solver, reading))
                    || !reduction.can_place(solver, cutoff, definition, id, representative)
                {
                    continue;
                }
                let replacement = Replacement {
                    variable: Rc::clone(representative),
                    into: telescope_rename(representative, variable),
                };
                graph.identify(solver, id, &replacement);
                reduction.representatives.insert(id, replacement);
            }
        }
        // Resolve and shorten each chain before transporting the stored incidences.
        for id in reduction
            .representatives
            .keys()
            .copied()
            .collect::<Vec<_>>()
        {
            let mut path = Vec::new();
            let mut at = id;
            while let Some(next) = reduction.representatives.get(&at) {
                path.push((at, next.clone()));
                at = next.variable.uid;
            }
            let mut tail: Option<Replacement> = None;
            for (id, mut replacement) in path.into_iter().rev() {
                if let Some(next) = &tail {
                    replacement.into = Subst::then_in(
                        solver,
                        &next.into,
                        &replacement.into,
                        &next.variable.telescope,
                    );
                    replacement.variable = Rc::clone(&next.variable);
                }
                tail = Some(replacement.clone());
                reduction.representatives.insert(id, replacement);
            }
        }
        reduction.find_term_type_witnesses(solver, cutoff, inventory, &graph, &originals);
        if !reduction.representatives.is_empty() {
            let mut changed: HashSet<_> = reduction
                .representatives
                .values()
                .map(|r| r.variable.uid)
                .collect();
            for v in &originals {
                if v.level(solver) > cutoff
                    && has_eliminated_neighbor(v.bounds(solver), &reduction.representatives)
                {
                    changed.insert(reduction.representative(v).uid);
                }
            }
            originals.sort_unstable_by_key(|v| {
                let representative = reduction.representative(v).uid;
                (representative, v.uid != representative, v.uid)
            });
            for v in originals {
                if v.level(solver) <= cutoff {
                    continue;
                }
                let mut bounds = v.bounds(solver).clone();
                let owner = reduction.representative(&v);
                if !changed.contains(&owner.uid) {
                    continue;
                }
                transport_bounds(solver, &mut bounds, &v, &reduction.representatives);
                reduction
                    .bounds
                    .entry(owner.uid)
                    .or_default()
                    .conjoin(&bounds);
            }
            for (id, bounds) in &mut reduction.bounds {
                if !graph.vertices[id].variable.is_barrier() {
                    canonicalize(bounds, *id);
                }
            }
        }
        reduction
    }

    /// A private expression type with one closed lower bound can use that type
    /// to witness the already-checked expression.
    fn find_term_type_witnesses(
        &mut self,
        solver: &Solver,
        cutoff: Level,
        inventory: &Inventory,
        graph: &Graph,
        originals: &[Rc<InferVar>],
    ) {
        let mut candidates: HashSet<_> = inventory
            .observed
            .iter()
            .filter(|(_, only_expression_types)| **only_expression_types)
            .map(|(&id, _)| self.representatives.get(&id).map_or(id, |r| r.variable.uid))
            .filter(|id| graph.vertices[id].variable.level(solver) > cutoff)
            .collect();
        if candidates.is_empty() {
            return;
        }
        for variable in originals {
            let id = self.representative(variable).uid;
            if candidates.contains(&id)
                && (inventory.observed.get(&variable.uid) == Some(&false)
                    || !inventory.has_only_subtype_bounds(solver, variable)
                    || variable.names_domain(solver)
                    || variable.stands_for(solver).is_some()
                    || !variable.witness_scopes(solver).is_empty()
                    || variable.fun_kind().has_constraints(solver))
            {
                candidates.remove(&id);
            }
        }
        self.term_type_witnesses = candidates
            .into_iter()
            .filter_map(|id| {
                let vertex = &graph.vertices[&id];
                if !vertex.incidences.above.is_empty() {
                    return None;
                }
                let mut lowers = vertex.incidences.below.iter().map(|&i| &graph.relations[i]);
                let bound = lowers.next()?;
                let EndpointType::Structure(i) = bound.lower.ty else {
                    return None;
                };
                if !bound.lower.subst.is_id()
                    || !bound.upper.subst.is_id()
                    || !lowers.all(|other| other == bound)
                {
                    return None;
                }
                let ty = &graph.structures[i];
                closed_witness(ty).then(|| (id, ty.clone()))
            })
            .collect();
    }

    /// Quantifying the representative reads the types of its indices. Those types
    /// must remain expressible after replacing the variable they may refer to.
    fn can_place(
        &self,
        solver: &Solver,
        cutoff: Level,
        definition: &Telescope,
        eliminated: InferVarId,
        representative: &Rc<InferVar>,
    ) -> bool {
        let mut pending = vec![Rc::clone(representative)];
        let mut seen = HashSet::new();
        let mut indices = HashSet::new();
        while let Some(variable) = pending.pop() {
            if variable.uid == eliminated {
                return false;
            }
            if variable.level(solver) <= cutoff || !seen.insert(variable.uid) {
                continue;
            }
            let mut read = |held| {
                if let Held::Infer(v) = held {
                    pending.push(v);
                }
            };
            if let Some(replacement) = self.representatives.get(&variable.uid) {
                replacement
                    .into
                    .walk_held_payloads(&mut visit_handles(1, &mut read));
                read(Held::Infer(Rc::clone(&replacement.variable)));
                continue;
            }
            for name in variable.telescope.iter().filter(|name| {
                !definition.contains(name)
                    && !variable
                        .opaque()
                        .is_some_and(|opaque| opaque.contains(name))
            }) {
                if indices.insert(name.clone()) {
                    let Some(domain) = solver.binder_domains.get(name) else {
                        return false;
                    };
                    domain.walk_held(&mut visit_handles(1, &mut read));
                }
            }
        }
        true
    }

    pub(super) fn contains(&self, var: &InferVar) -> bool {
        self.representatives.contains_key(&var.uid)
            || self.term_type_witnesses.contains_key(&var.uid)
    }

    fn representative<'a>(&'a self, var: &'a Rc<InferVar>) -> &'a Rc<InferVar> {
        self.representatives
            .get(&var.uid)
            .map_or(var, |replacement| &replacement.variable)
    }

    pub(super) fn bounds<'a>(&'a self, var: &InferVar) -> Option<&'a InferBounds> {
        self.bounds.get(&var.uid)
    }

    #[cfg(test)]
    pub(super) fn is_empty(&self) -> bool {
        self.representatives.is_empty() && self.term_type_witnesses.is_empty()
    }
}

/// A structural witness independent of inference handles and witness ranges.
fn concrete_witness(ty: &Type) -> bool {
    ty.names_no_variable()
        && !super::held::has_solver_handles(ty)
        && crate::ccl::ty::witness_references(ty).is_empty()
}

pub(in crate::ccl::infer) fn closed_witness(ty: &Type) -> bool {
    concrete_witness(ty) && crate::ccl::subst::type_free_vars(ty).is_empty()
}

/// The defining equality of a suspension in a stored refinement's scope.
fn element_view(solver: &Solver, view: &InferVar) -> Option<(Rc<InferVar>, Subst)> {
    view.term_views(solver).find_map(|(source, frame)| {
        (frame.binders().all(|name| {
            !source.telescope.contains(name)
                || frame
                    .renamed(name)
                    .is_none_or(|to| to.elem_index().is_some())
        }) || source
            .suspensions(solver)
            .iter()
            .any(|(subst, target)| target.uid == view.uid && subst == frame))
        .then(|| (Rc::clone(source), frame.clone()))
    })
}

fn has_eliminated_neighbor(
    bounds: &InferBounds,
    representatives: &HashMap<InferVarId, Replacement>,
) -> bool {
    bounds
        .lower()
        .iter()
        .chain(bounds.upper().iter())
        .filter_map(Bound::variable)
        .chain(bounds.incoming_variables())
        .any(|v| representatives.contains_key(&v.uid))
}

/// Move each endpoint's substitution along its witness. An incoming adjacency
/// is an identity-frame relation; when that frame changes it becomes a lower bound.
fn transport_bounds(
    solver: &mut Solver,
    bounds: &mut InferBounds,
    owner: &Rc<InferVar>,
    representatives: &HashMap<InferVarId, Replacement>,
) {
    let identity = Subst::id();
    let new_owner = representatives.get(&owner.uid);
    let owner_id = new_owner.map_or(owner.uid, |r| r.variable.uid);
    let own = new_owner.map_or(&identity, |r| &r.into);
    let owner_scope = new_owner.map_or(&owner.telescope, |r| &r.variable.telescope);
    let transport = |solver: &mut Solver, bound: &mut Bound| {
        if !own.is_id() {
            bound.self_subst = Subst::then_in(solver, own, &bound.self_subst, owner_scope);
            bound.rendered = Default::default();
        }
        if let Some(var) = bound.variable()
            && let Some(r) = representatives.get(&var.uid)
        {
            bound.ty = Type::Infer(Rc::clone(&r.variable));
            if !r.into.is_id() {
                bound.ty_subst =
                    Subst::then_in(solver, &r.into, &bound.ty_subst, &r.variable.telescope);
                bound.rendered = Default::default();
            }
        }
    };
    for bound in bounds.lower_mut() {
        transport(solver, bound);
    }
    for bound in bounds.upper_mut() {
        transport(solver, bound);
    }
    let mut scoped = Vec::new();
    bounds.map_incoming(
        |var| {
            let r = representatives.get(&var.uid);
            let content = r.map_or(&identity, |r| &r.into);
            let var = r.map_or(var, |r| &r.variable);
            if own.is_id() && content.is_id() {
                Some(Rc::clone(var))
            } else {
                scoped.push(Bound {
                    origin: None,
                    self_subst: own.clone(),
                    ty: Type::Infer(Rc::clone(var)),
                    ty_subst: content.clone(),
                    rendered: Default::default(),
                });
                None
            }
        },
        owner_id,
    );
    bounds.lower_mut().extend(scoped);
}

/// A reflexive relation contributes nothing. Keep distinct origins of plain edges and
/// keep a barrier's bound indices in order.
fn canonicalize(bounds: &mut InferBounds, owner: InferVarId) {
    fn side(records: &mut Vec<Bound>, owner: InferVarId) {
        let mut seen = HashMap::<InferVarId, Vec<_>>::new();
        records.retain(|bound| {
            let Some(var) = bound.variable() else {
                return true;
            };
            if var.uid == owner && bound.self_subst == bound.ty_subst {
                return false;
            }
            if !bound.same_scope() {
                return true;
            }
            let origins = seen.entry(var.uid).or_default();
            if origins.contains(&bound.origin) {
                false
            } else {
                origins.push(bound.origin);
                true
            }
        });
    }
    side(bounds.lower_mut(), owner);
    side(bounds.upper_mut(), owner);
}

/// A bound throughout the variable's scope entails the same bound at any typed argument.
fn subtype_bounds<'a>(
    solver: &mut Solver,
    bounds: &'a [Bound],
) -> impl Iterator<Item = &'a Bound> + use<'a> {
    let mut omitted = Vec::new();
    for (i, asked) in bounds.iter().enumerate() {
        if asked.self_subst.is_id()
            || !asked.self_subst.is_term_substitution()
            || asked.self_subst.invert().is_some()
        {
            continue;
        }
        let implied = solver.read(|solver| {
            bounds.iter().any(|given| {
                crate::ccl::ty::cmp_type_for_term(&given.ty, &asked.ty).is_eq()
                    && given
                        .instance_subst(solver, &asked.self_subst)
                        .is_some_and(|at| at.cmp_for_scheme(&asked.ty_subst).is_eq())
            })
        });
        if implied {
            omitted.push(i);
        }
    }
    bounds
        .iter()
        .enumerate()
        .filter_map(move |(i, bound)| omitted.binary_search(&i).is_err().then_some(bound))
}

/// The source definitions demanded by values a scheme's type positions read.
struct LexicalReads {
    outer: Telescope,
    pending: BTreeSet<Name>,
    seen: HashSet<Name>,
}

#[derive(Default)]
struct Inventory {
    pending: Vec<Held>,
    expression_capabilities: Option<Vec<Held>>,
    seen: HashSet<HeldKey>,
    /// Whether all direct reads of a variable are in inferred expression types.
    observed: HashMap<InferVarId, bool>,
    expression_types: Vec<bool>,
    result: Option<(InferVarId, InferVarId)>,
    kind_uses: HashMap<FunKindVarId, u8>,
    parameters: HashSet<TypeParamId>,
    oldest_opened_parameter: Option<Level>,
    terms: HashSet<*const HeldTerm>,
    ordering_views: HashSet<*const crate::ccl::capabilities::OrderableIfRequiredBy>,
    variables: Vec<Rc<InferVar>>,
    kinds: Vec<Rc<FunKindVar>>,
    capability_variables: Vec<Rc<CapabilityVar>>,
    /// The same premises supply the inventory's dependencies and the exported scheme.
    capability_premises: HashMap<CapabilityVarId, Vec<CapabilityPremise>>,
    orderings: Vec<Requirement>,
    obligations: Vec<Rc<super::traits::TraitObligation>>,
    term_obligations: HashSet<super::traits::TraitObligationId>,
    let_exits: HashSet<Name>,
    omitted_indices: HashSet<Name>,
    reads: HashSet<Name>,
    /// Whether a term reads a positional binder when considering removal of formal indices.
    reads_indices: Option<bool>,
    lexical_reads: Option<LexicalReads>,
    names: HeldNames,
}

impl Inventory {
    fn of<'t>(solver: &Solver, cutoff: Level, roots: impl IntoIterator<Item = &'t Type>) -> Self {
        let mut out = Self::default();
        for ty in roots {
            ty.walk_held(&mut out);
        }
        out.finish(solver, cutoff, None, |_, _| true)
    }

    fn for_scheme(
        solver: &Solver,
        cutoff: Level,
        definition: &Telescope,
        poly: &PolyType,
        checks: &[TraitRequirement],
        instances: &InstanceTable,
    ) -> Self {
        Self::with_omitted_indices(
            solver,
            cutoff,
            definition,
            poly,
            checks,
            instances,
            (HashSet::new(), false),
        )
    }

    fn with_omitted_indices(
        solver: &Solver,
        cutoff: Level,
        definition: &Telescope,
        poly: &PolyType,
        checks: &[TraitRequirement],
        instances: &InstanceTable,
        (omitted_indices, track_indices): (HashSet<Name>, bool),
    ) -> Self {
        let mut roots = Self {
            expression_capabilities: Some(Vec::new()),
            omitted_indices,
            reads_indices: track_indices.then_some(false),
            lexical_reads: (!solver.lexical_definitions.is_empty()).then(|| LexicalReads {
                outer: definition.clone(),
                pending: BTreeSet::new(),
                seen: HashSet::new(),
            }),
            ..Self::default()
        };
        if let Type::Fun {
            fun_kind: crate::ccl::FunKind::Compute,
            domain,
            codomain,
            ..
        } = &poly.body
            && let (Type::Infer(input), Type::Infer(result)) = (&**domain, &**codomain)
        {
            roots.result = Some((result.uid, input.uid));
        }
        poly.walk_held(&mut roots);
        for operand in checks.iter().flat_map(|join| &join.args) {
            operand.walk_held(&mut roots);
        }
        let mut domains = HashSet::new();
        roots.finish(solver, cutoff, Some(instances), |inventory, held| {
            if let Held::Infer(variable) = held {
                inventory.walk_index_types(solver, cutoff, definition, variable, &mut domains);
            }
            if let Held::FunKind(kind) = held
                && !kind.is_quantified()
                && kind.level(solver) > cutoff
            {
                let names = kind_bounds(solver, kind, carries_witness_ranges(solver, kind))
                    .flat_map(|(_, other, frame)| kind_frame_names(kind, &other, &frame));
                for name in names {
                    if !definition.contains(&name)
                        && domains.insert(name.clone())
                        && let Some(domain) = solver.binder_domains.get(&name)
                    {
                        domain.walk_held(inventory);
                    }
                }
            }
            true
        })
    }

    fn project_indices(
        self,
        solver: &Solver,
        cutoff: Level,
        (definition, opaque): (&Telescope, &HashMap<Name, Type>),
        poly: &PolyType,
        checks: &[TraitRequirement],
        instances: &InstanceTable,
    ) -> Self {
        // A lexical binder indexes a type family when a constraint observes its value.
        // Start with the parameters and local definitions, including
        // private names checked by result barriers. Restore each index
        // read by a retained constraint or another index type. A positional
        // read can name any parameter, so keep them all in that case.
        let mut omitted = self.let_exits.clone();
        let mut telescope_entries = crate::ccl::infer_var::TelescopeEntries::default();
        for variable in self.variables.iter().filter(|v| v.level(solver) > cutoff) {
            omitted.extend(
                variable
                    .opaque()
                    .into_iter()
                    .flat_map(|scope| scope.iter().cloned()),
            );
            telescope_entries.visit(&variable.telescope, |name| {
                // A place identifies storage. Its reads have their own
                // value binders. As with a transparent definition, retain
                // the place itself only where a constraint reads it.
                if solver.lexical_definitions.contains_key(name)
                    || opaque.contains_key(name)
                    || solver.binder_domains.get(name).is_some_and(Type::is_place)
                {
                    omitted.insert(name.clone());
                }
            });
        }
        let formals: HashSet<_> = match poly.body.former() {
            Type::Fun { binder, .. } => binder.names().cloned().collect(),
            _ => HashSet::new(),
        };
        omitted.extend(formals.iter().cloned());
        // An ambient binder cannot become a local index, but its exit can
        // still carry the whole definition into an unrelated scheme. Subject
        // those exits to the same read check as local ones.
        omitted.retain(|name| !definition.contains(name) || self.let_exits.contains(name));
        while !omitted.is_empty() {
            let projected = Self::with_omitted_indices(
                solver,
                cutoff,
                definition,
                poly,
                checks,
                instances,
                (omitted.clone(), !formals.is_empty()),
            );
            let before = omitted.len();
            omitted.retain(|name| {
                !projected.reads.contains(name)
                    && !(formals.contains(name) && projected.reads_indices == Some(true))
            });
            if omitted.len() == before {
                return projected;
            }
        }
        self
    }

    fn finish(
        mut self,
        solver: &Solver,
        cutoff: Level,
        instances: Option<&InstanceTable>,
        mut enter: impl FnMut(&mut Self, &Held) -> bool,
    ) -> Self {
        let project = instances.is_some();
        let mut comparison = None;
        let out = &mut self;
        let mut boundary = HashSet::new();
        let mut deferred = Vec::new();
        let mut reading_boundary = project;
        let mut captured = crate::ccl::infer_var::TelescopeEntries::default();
        let mut collection_watches = HashMap::new();
        loop {
            let Some(held) = out.pending.pop() else {
                if out.walk_lexical_reads(solver) {
                    continue;
                }
                if !reading_boundary {
                    break;
                }
                reading_boundary = false;
                // Evaluation reads its effect sources. A type can independently expose
                // the same variable as an input, which was discovered above.
                deferred.extend(out.expression_capabilities.take().unwrap_or_default());
                out.pending = std::mem::take(&mut deferred);
                continue;
            };
            // Discover the capability positions in the type graph before following the
            // generating premises of any capability variable.
            if reading_boundary && let Held::Capability(c) = &held {
                if boundary.insert(c.uid) {
                    deferred.push(held);
                }
                continue;
            }
            if !out.seen.insert(held.key()) || !enter(out, &held) {
                continue;
            }
            if let Held::Infer(v) = &held {
                // A captured variable can acquire bounds later in its original
                // scope. Count each shared scope once, including barrier names.
                if v.level(solver) <= cutoff && !out.omitted_indices.is_empty() {
                    captured.visit(&v.telescope, |name| out.read_names([name]));
                    if let Some(private) = v.opaque() {
                        out.read_names(private.iter());
                    }
                }
                out.variables.push(Rc::clone(v));
            }
            if let Held::FunKind(k) = &held
                && !k.is_quantified()
            {
                out.kinds.push(Rc::clone(k));
            }
            if let Held::Capability(c) = &held
                && !c.is_quantified()
            {
                out.capability_variables.push(Rc::clone(c));
                if c.level(solver) > cutoff {
                    let mut premises = c.generating_premises(solver);
                    if let Some(instances) = instances {
                        premises.retain(|p| match p {
                            CapabilityPremise::Contains { value, .. } => match &value.item {
                                Capability::Requires(r) => {
                                    !r.discharged_in_scheme(solver, cutoff, &boundary, |order| {
                                        known_orderable_positions(
                                            solver,
                                            order,
                                            instances,
                                            &mut comparison,
                                        )
                                    })
                                }
                                _ => true,
                            },
                            _ => true,
                        });
                    }
                    for p in &premises {
                        p.walk_held(out);
                    }
                    if project {
                        out.capability_premises.insert(c.uid, premises);
                    }
                    for dependent in c.upper_dependents(solver) {
                        out.held(Held::Capability(dependent));
                    }
                    for (obligation, _) in c.trait_effects(solver) {
                        out.held(Held::Obligation(obligation));
                    }
                }
                continue;
            }
            if let Held::Ordering(r) = &held
                && !held.is_quantified()
            {
                let id = r.ordering().expect("ordering handle").id;
                let canonical = registered_ordering(solver, id).unwrap_or(r).clone();
                canonical.walk_held(out);
                out.orderings.push(canonical);
            }
            if let Held::Obligation(o) = &held {
                out.obligations.push(Rc::clone(o));
                if let Some(relation) = o.scheme_relation() {
                    relation.walk_held(out);
                }
                continue;
            }
            if held.level(solver).is_none_or(|level| level > cutoff) {
                if project && let Held::FunKind(kind) = &held {
                    if kind.is_quantified() {
                        continue;
                    }
                    let edges = kind_bounds(solver, kind, carries_witness_ranges(solver, kind))
                        .map(|(_, other, frame)| (other, frame));
                    Held::walk_kind_records(kind, edges, out);
                } else {
                    held.walk_records(solver, out, |obligation| {
                        !project
                            || !*collection_watches
                                .entry(obligation.uid)
                                .or_insert_with(|| obligation.collection_bound_answers(solver))
                    });
                }
            }
        }
        self
    }

    fn walk_lexical_reads(&mut self, solver: &Solver) -> bool {
        let Some(reads) = &mut self.lexical_reads else {
            return false;
        };
        let definitions: Vec<_> = std::mem::take(&mut reads.pending)
            .into_iter()
            .filter(|name| !reads.outer.contains(name) && reads.seen.insert(name.clone()))
            .filter_map(|name| {
                solver
                    .lexical_definitions
                    .get(&name)
                    .map(|definition| definition.held())
            })
            .collect();
        for definition in &definitions {
            if self.enter_term(definition) {
                definition.walk_held(self);
                self.leave_term(definition);
            }
        }
        !definitions.is_empty()
    }

    /// Index types can observe a suspension or kind even when the current premises do not read it.
    fn index_uses(&self, solver: &Solver, cutoff: Level, definition: &Telescope) -> Self {
        let mut uses = Self {
            omitted_indices: self.omitted_indices.clone(),
            ..Self::default()
        };
        let mut domains = HashSet::new();
        let mut read = |uses: &mut Self, variable: &InferVar| {
            uses.walk_index_types(solver, cutoff, definition, variable, &mut domains);
        };
        for variable in &self.variables {
            read(&mut uses, variable);
        }
        uses.finish(solver, cutoff, None, |uses, held| {
            if self.seen.contains(&held.key()) {
                return false;
            }
            if let Held::Infer(variable) = held {
                read(uses, variable);
            }
            true
        })
    }

    /// A scheme projects index domains as types. Their handles and call proofs
    /// are dependencies just like the ones in its endpoints.
    fn walk_index_types(
        &mut self,
        solver: &Solver,
        cutoff: Level,
        definition: &Telescope,
        variable: &InferVar,
        visited: &mut HashSet<Name>,
    ) {
        if variable.level(solver) <= cutoff {
            return;
        }
        let mut pending: Vec<_> = scheme_indices(variable, definition, &self.omitted_indices)
            .cloned()
            .collect();
        while let Some(name) = pending.pop() {
            if definition.contains(&name) {
                continue;
            }
            if let Some(domain) = solver.binder_domains.get(&name)
                && !matches!(domain, Type::Infer(v) if v.uid == variable.uid)
                && visited.insert(name)
            {
                pending.extend(self.names.in_type(domain, EVERY_READ));
                domain.walk_held(self);
            }
        }
    }

    fn has_only_subtype_bounds(&self, solver: &Solver, variable: &InferVar) -> bool {
        variable.has_only_subtype_bounds(solver, |watch| {
            self.seen.contains(&HeldKey::Obligation(watch.uid))
        })
    }

    fn read_names<'n>(&mut self, names: impl IntoIterator<Item = &'n Name>) {
        if !self.omitted_indices.is_empty() {
            self.reads.extend(
                names
                    .into_iter()
                    .filter(|name| self.omitted_indices.contains(*name))
                    .cloned(),
            );
        }
    }

    fn parameter(&mut self, p: &TypeParam) {
        if self.parameters.insert(p.id) {
            if let Some(level) = p.opened_at {
                self.oldest_opened_parameter = Some(
                    self.oldest_opened_parameter
                        .map_or(level, |previous| previous.min(level)),
                );
                for domain in p.index_domains() {
                    domain.walk_held(self);
                }
            }
            for t in p
                .bound
                .iter()
                .chain(p.lower.iter().map(|(t, _)| t))
                .chain(p.upper.iter().map(|(t, _)| t))
            {
                t.walk_held(self);
            }
        }
    }
}

/// A proved key type can discharge a conditional ordering premise
/// without consulting the effects supplying that condition.
fn known_orderable_positions(
    solver: &Solver,
    order: &crate::ccl::capabilities::OrderableIfRequiredBy,
    instances: &InstanceTable,
    comparison: &mut Option<Solver>,
) -> bool {
    use crate::ccl::ty::WitnessContext;

    let binders = order.iter.as_ref().map_or_else(Vec::new, Type::sum_binders);
    let witnesses = WitnessContext::default().extended(&binders);
    let Some(types) =
        super::traits::exact_comparison_key_types(solver, &order.positions, &witnesses)
    else {
        return false;
    };
    // Every type the witness can name must be orderable. These types have no
    // live state, so the ordinary comparison proof can run in a closed scope.
    let orderable = instances.std_trait(super::traits::StdTrait::Orderable);
    let solver = comparison.get_or_insert_with(Solver::new);
    types
        .iter()
        .all(|ty| entails_value_comparison(solver, &orderable, ty, &[], instances))
}

fn scheme_indices<'v>(
    variable: &'v InferVar,
    definition: &'v Telescope,
    omitted_indices: &'v HashSet<Name>,
) -> impl Iterator<Item = &'v Name> {
    variable.telescope.iter().filter(|name| {
        !definition.contains(name)
            && !omitted_indices.contains(name)
            && !variable
                .opaque()
                .is_some_and(|opaque| opaque.contains(name))
    })
}

fn carries_witness_ranges(solver: &Solver, kind: &FunKindVar) -> bool {
    !matches!(kind.resolved_in(solver), KindPin::Plain | KindPin::Compute)
}

/// The term binders used when a kind's frame carries a range between two scopes.
fn kind_frame_names(
    kind: &FunKindVar,
    other: &crate::ccl::ty::FunKind,
    frame: &Subst,
) -> BTreeSet<Name> {
    let mut names = frame.mentioned_names();
    names.retain(|name| {
        kind.telescope.contains(name)
            || matches!(other, crate::ccl::ty::FunKind::Var(kind) if kind.telescope.contains(name))
    });
    names
}

/// The same edges supply the scheme's dependencies and its kind premises.
fn kind_bounds(
    solver: &Solver,
    kind: &FunKindVar,
    carries_ranges: bool,
) -> impl Iterator<Item = (bool, crate::ccl::ty::FunKind, Subst)> {
    use crate::ccl::ty::FunKind;
    [true, false].into_iter().flat_map(move |lower| {
        kind.recorded_bounds(solver, lower)
            .iter()
            .filter_map(move |bound| {
                let other = bound.other.clone();
                if carries_ranges {
                    let frame = bound.frame();
                    // A range is read from the other kind, whose telescope limits
                    // the entries the substitution can apply to it.
                    let mut frame = match &other {
                        FunKind::Var(source) => frame.binders_in(&source.telescope).into_owned(),
                        _ => frame.into_owned(),
                    };
                    frame.normalize_witness_operations(solver);
                    Some((lower, other, frame))
                } else if matches!(other, FunKind::Data(None) | FunKind::Compute) {
                    None
                } else {
                    Some((lower, other, Subst::id()))
                }
            })
    })
}

impl HeldVisitor for Inventory {
    fn held(&mut self, held: Held) {
        if let Held::Infer(v) = &held {
            let inferred = self.expression_types.last() == Some(&true);
            match self.observed.entry(v.uid) {
                std::collections::hash_map::Entry::Vacant(entry) => {
                    entry.insert(inferred);
                }
                std::collections::hash_map::Entry::Occupied(mut entry) => {
                    *entry.get_mut() &= inferred;
                    if self.result.is_some_and(|(result, _)| result == v.uid) {
                        self.result = None;
                    }
                }
            }
        }
        if let Held::FunKind(kind) = &held {
            let count = self.kind_uses.entry(kind.uid).or_default();
            *count = (*count + 1).min(2);
        }
        if let Held::Obligation(o) = &held
            && !self.expression_types.is_empty()
        {
            self.term_obligations.insert(o.uid);
        }
        self.pending.push(held);
    }

    fn subtype_neighbor(&mut self, variable: Rc<InferVar>) {
        self.pending.push(Held::Infer(variable));
    }

    fn project_bound_frame(&mut self, frame: &Subst) -> Option<Subst> {
        self.let_exits.extend(frame.let_binders().cloned());
        match frame.omit_let_binders(&self.omitted_indices) {
            std::borrow::Cow::Borrowed(_) => None,
            std::borrow::Cow::Owned(frame) => Some(frame),
        }
    }

    fn substitution(&mut self, frame: &Subst) {
        if !self.omitted_indices.is_empty() {
            // A mapping's source lives at the endpoint. Only its image
            // can read a value in the comparison's scope.
            frame.visit_context_reads(EVERY_READ, |name| {
                if name.pi_bound_index().is_some()
                    && let Some(reads_indices) = &mut self.reads_indices
                {
                    *reads_indices = true;
                }
                if self.omitted_indices.contains(&name) {
                    self.reads.insert(name);
                }
            });
        }
    }

    fn trait_requirement(&mut self, requirement: &TraitRequirement) {
        self.read_names(&requirement.terms);
    }

    // The place itself and a channel's domain name identify storage. It
    // is the value selecting an entry that can index a type family.
    fn capability_key(&mut self, key: &Name) {
        self.read_names([key]);
    }

    fn type_node(&mut self, ty: &Type) {
        match ty {
            Type::Param(p) => self.parameter(p),
            Type::FamilyApp(app) => self.parameter(&app.param),
            Type::Let(binding) => self.read_names([&binding.name]),
            Type::BarrierHole(private) => self.read_names(private.iter()),
            Type::Poly(poly) => {
                let names = poly
                    .result_barriers
                    .iter()
                    .flat_map(|barrier| barrier.private.iter())
                    .chain(poly.params.iter().flat_map(|p| p.param.index_names()));
                self.read_names(names);
            }
            _ => {}
        }
    }

    fn enter_ordering(&mut self, requirement: &Requirement) -> bool {
        self.ordering_views.insert(Rc::as_ptr(
            requirement.ordering().expect("ordering requirement"),
        ))
    }

    fn enter_expression_type(&mut self, inferred: bool) {
        self.expression_types.push(inferred);
    }

    fn leave_expression_type(&mut self) {
        self.expression_types.pop();
    }

    fn enter_expression_capabilities(
        &mut self,
        capabilities: &crate::ccl::capabilities::Capabilities,
    ) -> bool {
        if let Some(pending) = &mut self.expression_capabilities
            && let crate::ccl::capabilities::Repr::Var(var) = capabilities.repr()
        {
            pending.push(Held::Capability(Rc::clone(var)));
            return false;
        }
        true
    }

    fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
        if !self.terms.insert(Rc::as_ptr(term)) {
            return false;
        }
        if let Some(reads) = &mut self.lexical_reads {
            reads.pending.extend(
                self.names
                    .read(term, crate::ccl::free_names::VALUE_READS)
                    .iter()
                    .cloned(),
            );
        }
        if self.reads_indices == Some(false) && crate::ccl::ty::reads_an_index(term) {
            self.reads_indices = Some(true);
        }
        if !self.omitted_indices.is_empty() {
            let reads = crate::ccl::free_names::Reads {
                capabilities: true,
                ..EVERY_READ
            };
            let names = self.names.read(term, reads);
            self.read_names(&*names);
        }
        true
    }
}

/// Selecting a witness for a type variable must preserve its kind constraints too.
/// A kind that remains in the representative's native records is copied, with all its
/// facts, even though its type variable goes away.
fn carries_kind(
    solver: &mut Solver,
    representative: &Rc<InferVar>,
    eliminated: &Rc<InferVar>,
    into: &Subst,
) -> bool {
    let (keep, gone) = (representative.fun_kind(), eliminated.fun_kind());
    if keep.uid == gone.uid {
        return into.binders_in(&keep.telescope).is_id();
    }
    let back = match into.invert() {
        Some(back) => back,
        None if into.respelling_target().is_some() => Bound::render_comparison(
            solver,
            into,
            &Type::Infer(Rc::clone(eliminated)),
            &Subst::id(),
        ),
        None => return false,
    };
    keep.level(solver) == gone.level(solver)
        && keep
            .lower_edges(solver)
            .into_iter()
            .chain(keep.upper_edges(solver))
            .any(|(k, edge)| {
                matches!(k, crate::ccl::FunKind::Var(v) if v.uid == gone.uid)
                    && edge == *back.binders_in(&gone.telescope)
            })
}

/// Incidence index of the stored subtype relations.
struct Graph {
    vertices: HashMap<InferVarId, Vertex>,
    structures: Vec<Type>,
    relations: Vec<Relation>,
    pending: BTreeSet<InferVarId>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum EndpointType {
    Variable(InferVarId),
    Structure(usize),
}

impl EndpointType {
    fn variable(self) -> Option<InferVarId> {
        match self {
            Self::Variable(id) => Some(id),
            Self::Structure(_) => None,
        }
    }
}

#[derive(Clone, PartialEq)]
struct Endpoint {
    ty: EndpointType,
    subst: Subst,
}

impl Endpoint {
    fn same_view(&self, other: &Self) -> bool {
        self.ty == other.ty && self.subst.cmp_for_scheme(&other.subst).is_eq()
    }
}

#[derive(Clone, PartialEq)]
struct Relation {
    lower: Endpoint,
    upper: Endpoint,
}

impl Relation {
    fn endpoints(&self, reverse: bool) -> (&Endpoint, &Endpoint) {
        if reverse {
            (&self.upper, &self.lower)
        } else {
            (&self.lower, &self.upper)
        }
    }

    fn replace(&mut self, solver: &mut Solver, original: InferVarId, replacement: &Replacement) {
        for endpoint in [&mut self.lower, &mut self.upper] {
            if endpoint.ty == EndpointType::Variable(original) {
                endpoint.ty = EndpointType::Variable(replacement.variable.uid);
                endpoint.subst = Subst::then_in(
                    solver,
                    &replacement.into,
                    &endpoint.subst,
                    &replacement.variable.telescope,
                );
            }
        }
    }
}

fn telescope_rename(from: &InferVar, to: &InferVar) -> Subst {
    from.telescope
        .iter()
        .zip(to.telescope.iter())
        .fold(Subst::id(), |rename, (a, b)| rename.extended_rename(a, b))
}

/// Compare types in one scope using structural equality or a matching pair of stored bounds.
fn same_type_from_bounds(solver: &mut Solver, left: &Type, right: &Type) -> bool {
    use crate::ccl::ty::cmp_type_for_term;
    if cmp_type_for_term(left, right).is_eq() {
        return true;
    }
    [(left, right), (right, left)]
        .into_iter()
        .any(|(ty, other)| {
            let Type::Infer(variable) = ty else {
                return false;
            };
            let bounds = variable.bounds(solver);
            let (lower, upper) = (Rc::clone(bounds.lower()), Rc::clone(bounds.upper()));
            let mut holds_throughout = |bounds: &[Bound]| {
                bounds.iter().any(|bound| {
                    // A holder rename can come from comparison under a narrower domain.
                    // Read facts stated in the holder's own scope.
                    bound.self_subst.is_id()
                        && cmp_type_for_term(
                            &bound.ty_subst.apply_type_in(solver, &bound.ty),
                            other,
                        )
                        .is_eq()
                })
            };
            holds_throughout(&lower) && holds_throughout(&upper)
        })
}

/// Two bounds in the collection's own scope establish its domain after the
/// witness names are put in that scope. Projecting both domains through the
/// same collection replaces each of those names by the same positional witness.
fn same_projected_domain(
    solver: &Solver,
    domain: &Type,
    owner: &Rc<FunKindVar>,
    source: &Type,
    source_kind: &Rc<FunKindVar>,
) -> bool {
    use crate::ccl::ty::cmp_type_for_term;
    let owner = owner.shared_binders_owner(solver);
    if Rc::ptr_eq(owner, source_kind) && cmp_type_for_term(domain, source).is_eq() {
        return true;
    }
    let Type::Infer(domain) = domain else {
        return false;
    };
    if !owner.same_component(solver, source_kind) {
        return false;
    }
    let bounds = domain.bounds(solver);
    let reads_source = |bound: &Bound| {
        bound.self_subst.is_id()
            && cmp_type_for_term(&bound.ty, source).is_eq()
            && bound
                .ty_subst
                .respelling_target()
                .is_some_and(|kind| Rc::ptr_eq(kind.shared_binders_owner(solver), owner))
    };
    bounds.lower().iter().any(reads_source) && bounds.upper().iter().any(reads_source)
}

/// Whether the loop's positions are the collection's invariant domain in the
/// loop's witness scope. A one-way bound on those positions cannot prove this.
pub(crate) fn reads_collection_domain(
    solver: &Solver,
    collection: &Type,
    positions: &Type,
) -> bool {
    use crate::ccl::ty::FunKind;

    let Type::Infer(positions_var) = positions else {
        return false;
    };
    let targets = positions_var
        .bounds(solver)
        .lower()
        .iter()
        .filter_map(|edge| edge.ty_subst.respelling_target());
    collection
        .find_same_scope_bound(solver, false, |shape| {
            let Type::Fun {
                fun_kind: FunKind::Var(kind),
                domain,
                ..
            } = shape.peel_refinements()
            else {
                return None;
            };
            (kind.resolved_in(solver).is_data()
                && targets
                    .clone()
                    .any(|target| same_projected_domain(solver, positions, target, domain, kind)))
            .then_some(())
        })
        .is_some()
}

/// The two endpoint maps enumerate the same typed indices in the comparison's scope.
fn same_typed_telescope(
    solver: &mut Solver,
    definition: &Telescope,
    relation: &Relation,
    lower: &InferVar,
    upper: &InferVar,
) -> bool {
    let (left, right) = (&relation.lower.subst, &relation.upper.subst);
    let is_rename = |frame: &Subst, variable: &InferVar| {
        frame.is_term_substitution()
            && frame
                .binders()
                .all(|name| variable.telescope.contains(name) && frame.renamed(name).is_some())
    };
    if !is_rename(left, lower) || !is_rename(right, upper) {
        return false;
    }
    if lower.telescope.iter().count() != upper.telescope.iter().count() {
        return false;
    }
    let mut compared = HashSet::new();
    for (a, b) in lower.telescope.iter().zip(upper.telescope.iter()) {
        let at = left.renamed(a).unwrap_or(a);
        if at != right.renamed(b).unwrap_or(b)
            || !compared.insert(at)
            || ((definition.contains(a) || definition.contains(b)) && (a != b || a != at))
        {
            return false;
        }
    }
    let into = telescope_rename(lower, upper);
    into.is_id()
        || solver.read(|solver| {
            lower
                .telescope
                .iter()
                .zip(upper.telescope.iter())
                .all(|(a, b)| {
                    if definition.contains(a) {
                        return true;
                    }
                    let Some(left) = solver.binder_domains.get(a).cloned() else {
                        return false;
                    };
                    let Some(right) = solver.binder_domains.get(b).cloned() else {
                        return false;
                    };
                    let left = into.apply_type_in(solver, &left);
                    same_type_from_bounds(solver, &left, &right)
                })
        })
}

struct Vertex {
    variable: Rc<InferVar>,
    private: bool,
    result_source: Option<InferVarId>,
    independent_kind: bool,
    incidences: Incidences,
}

#[derive(Default)]
struct Incidences {
    below: BTreeSet<usize>,
    above: BTreeSet<usize>,
}

impl Incidences {
    fn outgoing(&self, reverse: bool) -> &BTreeSet<usize> {
        if reverse { &self.below } else { &self.above }
    }

    fn views<'a>(&'a self, relations: &'a [Relation]) -> impl Iterator<Item = &'a Endpoint> {
        self.above
            .iter()
            .map(|&i| &relations[i].lower)
            .chain(self.below.iter().map(|&i| &relations[i].upper))
    }
}

impl Vertex {
    /// A respelling can witness an existential in the destination scope when
    /// every bound meets the same two views. Other incidences can impose
    /// constraints on the source scope through this existential.
    fn accepts_witness(&self, relations: &[Relation], into: &Subst, chosen: &Relation) -> bool {
        if into.respelling_target().is_some() {
            return self
                .incidences
                .below
                .iter()
                .chain(&self.incidences.above)
                .all(|&idx| {
                    let other = &relations[idx];
                    (chosen.lower.same_view(&other.lower) && chosen.upper.same_view(&other.upper))
                        || (chosen.lower.same_view(&other.upper)
                            && chosen.upper.same_view(&other.lower))
                });
        }
        let accepts = |own: &Endpoint, neighbor: &Endpoint| {
            own.ty != neighbor.ty && neighbor.subst.is_term_substitution()
        };
        self.incidences.below.iter().all(|&idx| {
            let rel = &relations[idx];
            accepts(&rel.upper, &rel.lower)
        }) && self.incidences.above.iter().all(|&idx| {
            let rel = &relations[idx];
            accepts(&rel.lower, &rel.upper)
        })
    }
}

impl Graph {
    fn of(solver: &Solver, cutoff: Level, definition: &Telescope, inventory: &Inventory) -> Self {
        let mut vertices = HashMap::new();
        let indices = inventory.index_uses(solver, cutoff, definition);
        for variable in &inventory.variables {
            let id = variable.uid;
            let result_source = inventory
                .result
                .and_then(|(result, input)| (result == id).then_some(input));
            let private = variable.level(solver) > cutoff
                && (result_source.is_some() || !inventory.observed.contains_key(&id))
                && !indices.seen.contains(&HeldKey::Infer(id))
                && inventory.has_only_subtype_bounds(solver, variable)
                && variable.suspensions(solver).iter().all(|(_, view)| {
                    let key = HeldKey::Infer(view.uid);
                    !inventory.seen.contains(&key) && !indices.seen.contains(&key)
                })
                && !variable.names_domain(solver);
            let kind = variable.fun_kind();
            let independent_kind = private
                && inventory.kind_uses.get(&kind.uid) == Some(&1)
                && !indices.seen.contains(&HeldKey::FunKind(kind.uid))
                && !kind.has_constraints(solver);
            vertices.insert(
                id,
                Vertex {
                    variable: Rc::clone(variable),
                    private,
                    result_source,
                    independent_kind,
                    incidences: Incidences::default(),
                },
            );
        }
        let mut graph = Self {
            vertices,
            structures: Vec::new(),
            relations: Vec::new(),
            pending: BTreeSet::new(),
        };
        graph.pending.extend(
            graph
                .vertices
                .iter()
                .filter_map(|(&id, v)| v.private.then_some(id)),
        );
        let mut ids: Vec<_> = graph.vertices.keys().copied().collect();
        ids.sort_unstable();
        #[expect(
            clippy::mutable_key_type,
            reason = "type identity does not read solver state"
        )]
        let mut structural_ids = HashMap::<&Type, usize>::new();
        let frame = |original: &Subst| {
            let mut frame = original.clone();
            frame.normalize_witness_operations(solver);
            frame
        };
        for id in ids {
            let v = &graph.vertices[&id];
            if v.variable.level(solver) <= cutoff {
                continue;
            }
            let b = v.variable.bounds(solver);
            for (lower, bounds) in [(true, b.lower()), (false, b.upper())] {
                for bound in bounds.iter() {
                    let ty = match bound.variable() {
                        Some(var) => EndpointType::Variable(var.uid),
                        None => EndpointType::Structure(
                            *structural_ids.entry(&bound.ty).or_insert_with(|| {
                                let id = graph.structures.len();
                                graph.structures.push(bound.ty.clone());
                                id
                            }),
                        ),
                    };
                    let other = Endpoint {
                        ty,
                        subst: frame(&bound.ty_subst),
                    };
                    let owner = Endpoint {
                        ty: EndpointType::Variable(id),
                        subst: frame(&bound.self_subst),
                    };
                    let (lower, upper) = if lower {
                        (other, owner)
                    } else {
                        (owner, other)
                    };
                    graph.relations.push(Relation { lower, upper });
                }
            }
            graph
                .relations
                .extend(b.incoming_variables().iter().map(|other| Relation {
                    lower: Endpoint {
                        ty: EndpointType::Variable(other.uid),
                        subst: Subst::id(),
                    },
                    upper: Endpoint {
                        ty: EndpointType::Variable(id),
                        subst: Subst::id(),
                    },
                }));
        }
        for idx in 0..graph.relations.len() {
            graph.index(idx);
        }
        graph
    }

    /// Mutual subtyping over whole variable scopes identifies every member of a cycle.
    fn equality_components(
        &self,
        mut relates: impl FnMut(&Relation, &InferVar, &InferVar) -> bool,
    ) -> Vec<Vec<InferVarId>> {
        let mut ids: Vec<_> = self.vertices.keys().copied().collect();
        ids.sort_unstable();
        let index: HashMap<_, _> = ids.iter().enumerate().map(|(i, id)| (*id, i)).collect();
        let mut edges = vec![Vec::new(); ids.len()];
        for relation in &self.relations {
            let (EndpointType::Variable(a), EndpointType::Variable(b)) =
                (relation.lower.ty, relation.upper.ty)
            else {
                continue;
            };
            let (Some(a), Some(b)) = (self.vertices.get(&a), self.vertices.get(&b)) else {
                continue;
            };
            let (a, b) = (&a.variable, &b.variable);
            if a.uid != b.uid && relates(relation, a, b) {
                edges[index[&a.uid]].push(index[&b.uid]);
            }
        }
        crate::util::strongly_connected(&edges)
            .into_iter()
            .filter(|c| c.len() > 1)
            .map(|component| component.into_iter().map(|i| ids[i]).collect())
            .collect()
    }

    fn index(&mut self, idx: usize) {
        let rel = &self.relations[idx];
        if rel.lower == rel.upper {
            return;
        }
        let (lower, upper) = (rel.lower.ty, rel.upper.ty);
        if let Some(incidences) = self.incidences_mut(lower) {
            incidences.above.insert(idx);
        }
        if let Some(incidences) = self.incidences_mut(upper) {
            incidences.below.insert(idx);
        }
    }

    fn incidences(&self, ty: EndpointType) -> Option<&Incidences> {
        self.vertices.get(&ty.variable()?).map(|v| &v.incidences)
    }

    fn incidences_mut(&mut self, ty: EndpointType) -> Option<&mut Incidences> {
        self.vertices
            .get_mut(&ty.variable()?)
            .map(|v| &mut v.incidences)
    }

    fn witness(
        &self,
        solver: &mut Solver,
        cutoff: Level,
        vertex: &Vertex,
        side: &BTreeSet<usize>,
        below: bool,
    ) -> Option<Replacement> {
        side.iter().find_map(|&idx| {
            let relation = &self.relations[idx];
            let candidate = self.witness_for(solver, cutoff, vertex, relation, below)?;
            // Every other lower must already be below the witness (or above it for
            // an upper witness). A relation retained between their endpoints may
            // establish this without another solver query.
            side.iter()
                .all(|&other| {
                    if other == idx {
                        return true;
                    }
                    let mut projected = self.relations[other].clone();
                    projected.replace(solver, vertex.variable.uid, &candidate);
                    self.entails(solver, &projected)
                })
                .then_some(candidate)
        })
    }

    /// Compose stored bounds through equal typed views of their shared endpoint.
    /// A uniform bound can be used at a typed instance already in the graph.
    fn entails(&self, solver: &mut Solver, relation: &Relation) -> bool {
        // Start at the variable when the lower bound is structural. Its recorded
        // instance supplies the typed arguments for the bounds reached in reverse.
        let reverse = matches!(relation.lower.ty, EndpointType::Structure(_));
        let (start, goal) = relation.endpoints(reverse);
        let mut pending = vec![start];
        let mut visited = HashMap::<EndpointType, Vec<&Subst>>::new();
        while let Some(view) = pending.pop() {
            if view.same_view(goal) {
                return true;
            }
            let frames = visited.entry(view.ty).or_default();
            if frames
                .iter()
                .any(|frame| frame.cmp_for_scheme(&view.subst).is_eq())
            {
                continue;
            }
            frames.push(&view.subst);
            let Some(incidences) = self.incidences(view.ty) else {
                continue;
            };
            let mut typed_instance = None;
            for &idx in incidences.outgoing(reverse) {
                let (from, to) = self.relations[idx].endpoints(reverse);
                if from.same_view(view) {
                    pending.push(to);
                    continue;
                }
                let EndpointType::Variable(holder) = from.ty else {
                    continue;
                };
                if !from.subst.is_id()
                    || !to.subst.is_term_substitution()
                    || !*typed_instance.get_or_insert_with(|| {
                        view.subst.is_term_substitution()
                            && incidences
                                .views(&self.relations)
                                .any(|at| at.same_view(view))
                    })
                {
                    continue;
                }
                let scope = &self.vertices[&holder].variable.telescope;
                let Some(next) = self.instantiate_endpoint(solver, view, to, scope) else {
                    continue;
                };
                if next.same_view(goal) {
                    return true;
                }
                // Indexing the next step by a recorded view keeps the search finite
                // even where a relation maps one argument to a term in the next.
                let Some(other) = self.incidences(to.ty) else {
                    continue;
                };
                if let Some(next) = other.views(&self.relations).find(|at| at.same_view(&next)) {
                    pending.push(next);
                }
            }
        }
        false
    }

    fn instantiate_endpoint(
        &self,
        solver: &mut Solver,
        view: &Endpoint,
        to: &Endpoint,
        scope: &Telescope,
    ) -> Option<Endpoint> {
        let ty = match to.ty {
            EndpointType::Variable(id) => Type::Infer(Rc::clone(&self.vertices.get(&id)?.variable)),
            EndpointType::Structure(id) => self.structures[id].clone(),
        };
        let bound = Bound::edge(solver, Subst::id(), ty, to.subst.clone());
        if !bound
            .reachable_names(solver)
            .iter()
            .all(|name| scope.contains(name))
        {
            return None;
        }
        solver.read(|solver| {
            let frame = bound
                .instance_subst(solver, &view.subst)
                .expect("the premise's holder is in its own scope");
            let subst = match bound.variable() {
                Some(var) => frame.acting_on(solver, var).into_owned(),
                None => frame.acting_on_type(&bound.ty),
            };
            Some(Endpoint { ty: to.ty, subst })
        })
    }

    fn witness_for(
        &self,
        solver: &mut Solver,
        cutoff: Level,
        vertex: &Vertex,
        relation: &Relation,
        below: bool,
    ) -> Option<Replacement> {
        let (neighbor, own) = if below {
            (&relation.lower, &relation.upper)
        } else {
            (&relation.upper, &relation.lower)
        };
        let other = &self.vertices.get(&neighbor.ty.variable()?)?.variable;
        let original = &vertex.variable;
        if own.ty == neighbor.ty
            || original.level(solver) != other.level(solver)
            || original.level(solver) <= cutoff
            || other.is_barrier()
        {
            return None;
        }
        // The holder's frame must be invertible to witness the whole variable.
        // The witness may itself be a family's value at particular arguments.
        let inverse = own.subst.invert()?;
        let into = Subst::then_in(solver, &neighbor.subst, &inverse, &other.telescope);
        if let Some(source) = vertex.result_source
            && source != other.uid
        {
            return None;
        }
        let carries_kind = carries_kind(solver, other, original, &into);
        if (vertex.result_source.is_some()
            || original.stands_for(solver).is_some()
            || !original.suspensions(solver).is_empty()
            || !carries_kind)
            && (!below || !into.is_id())
        {
            return None;
        }
        if !moves_between_witness_scopes(solver, other, original, &into)
            || !vertex.accepts_witness(&self.relations, &into, relation)
            || !into
                .names_after(other.telescope.iter().cloned())
                .iter()
                .all(|name| original.telescope.contains(name))
            || !(vertex.independent_kind || carries_kind)
        {
            return None;
        }
        Some(Replacement {
            variable: Rc::clone(other),
            into,
        })
    }

    fn identify(&mut self, solver: &mut Solver, original: InferVarId, replacement: &Replacement) {
        let old = self.vertices.remove(&original).unwrap();
        let new = replacement.variable.uid;
        let new_vertex = self.vertices.get_mut(&new).expect("representative remains");
        new_vertex.private &= old.private;
        new_vertex.result_source = new_vertex.result_source.or(old.result_source);
        for idx in old.incidences.below.into_iter().chain(old.incidences.above) {
            let relation = &mut self.relations[idx];
            relation.replace(solver, original, replacement);
            self.pending.extend(
                [relation.lower.ty.variable(), relation.upper.ty.variable()]
                    .into_iter()
                    .flatten(),
            );
            if relation.lower == relation.upper {
                if let Some(v) = self.vertices.get_mut(&new) {
                    v.incidences.above.remove(&idx);
                    v.incidences.below.remove(&idx);
                }
            } else {
                self.index(idx);
            }
        }
    }
}

fn moves_between_witness_scopes(
    solver: &Solver,
    from: &InferVar,
    to: &InferVar,
    subst: &Subst,
) -> bool {
    use crate::ccl::infer_var::WitnessScope;

    let (source, target) = (from.witness_scopes(solver), to.witness_scopes(solver));
    let can_bind = |scope: &&WitnessScope| scope.may_bind_any(solver);
    if subst.is_term_substitution() {
        return source == target
            || source
                .iter()
                .filter(can_bind)
                .eq(target.iter().filter(can_bind));
    }
    match (source, target) {
        ([WitnessScope::Kind(from)], [WitnessScope::Kind(to)]) => subst
            .respelling_target()
            .is_some_and(|target| target.uid == to.uid && from.same_component(solver, to)),
        _ => false,
    }
}

/// Check that the codomain is supplied by a single lower bound at each
/// forwarded result slot. Inside a type we need equality: for example, a lower
/// bound on a nominal's invariant argument does not determine that argument.
fn determined_result(
    solver: &mut Solver,
    cutoff: Level,
    definition: &Telescope,
    binder: &crate::ccl::FunBinder,
    ty: &Type,
    inventory: &Inventory,
) -> Option<Type> {
    let Type::Infer(root) = ty else {
        return None;
    };
    let mut pending = vec![(Rc::clone(root), false)];
    let mut seen = HashSet::new();
    let mut live_substitutions = false;
    let mut reads_substitutions = false;
    while let Some((variable, exact)) = pending.pop() {
        if !seen.insert((variable.uid, exact)) {
            continue;
        }
        let bounds = variable.bounds(solver);
        let [lower] = bounds.lower().as_slice() else {
            return None;
        };
        if variable.level(solver) <= cutoff
            || !variable.has_only_subtype_bounds(solver, |_| true)
            || !variable.suspensions(solver).is_empty()
            || variable.names_domain(solver)
            || !bounds.incoming_variables().is_empty()
            || variable.fun_kind().has_constraints(solver)
            || !lower.self_subst.is_id()
            || !lower.ty_subst.is_term_substitution()
        {
            return None;
        }
        match bounds.upper().as_slice() {
            // A parameter instance can restrict binder use until its type is
            // known. Substitute it only when the bounds give an exact type.
            [] if !exact && variable.stands_for(solver).is_none() => {}
            [upper]
                if upper.self_subst.is_id()
                    && upper.ty_subst.cmp_for_scheme(&lower.ty_subst).is_eq()
                    && upper.ty == lower.ty => {}
            _ => return None,
        }
        // A term substitution cannot change a closed source type. The
        // frame's argument types matter only when a source can read one of
        // the names being substituted.
        if !live_substitutions {
            lower
                .ty_subst
                .walk_held_payloads(&mut visit_handles(1, |_| live_substitutions = true));
        }
        let mut has_live_state = false;
        if let Some(other) = lower.variable() {
            pending.push((Rc::clone(other), exact));
        } else {
            reads_substitutions |= !crate::ccl::subst::type_free_vars(&lower.ty).is_empty();
            lower.ty.walk_held(&mut visit_handles(1, |held| match held {
                Held::Infer(v) => pending.push((v, true)),
                _ => has_live_state = true,
            }));
        }
        if has_live_state || (live_substitutions && reads_substitutions) {
            return None;
        }
    }
    // A bound deposited by a trait can describe the candidates currently
    // visible at a use. Keep the result connected to the obligation while
    // an operand is still determined by the caller.
    let open_producer = solver.read(|solver| {
        inventory.obligations.iter().any(|obligation| {
            let Some(relation) = obligation.relation() else {
                return false;
            };
            let mut supplies_result = false;
            for (_, associated) in &relation.assoc {
                associated.walk_held(&mut visit_handles(1, |held| {
                    if let Held::Infer(v) = held {
                        supplies_result |=
                            seen.contains(&(v.uid, false)) || seen.contains(&(v.uid, true));
                    }
                }));
            }
            supplies_result
                && relation.args.iter().any(|operand| {
                    !super::super::solve::value_type(solver, operand)
                        .is_some_and(|ty| ty.names_no_variable())
                })
        })
    });
    if open_producer {
        return None;
    }
    let result = super::super::solve::value_type(solver, ty)?;
    (!super::held::has_solver_handles(&result)
        && !crate::ccl::ty::has_free_witness_ref(&result, &[])
        && crate::ccl::subst::type_free_vars(&result)
            .iter()
            .all(|name| definition.contains(name) || binder.binds(name)))
    .then_some(result)
}

/// Members whose parameter is supplied by a single written requirement.
pub(in crate::ccl::infer) fn inherited_member_bounds(poly: &PolyType) -> HashSet<TypeParamId> {
    let mut members = HashMap::new();
    for r in &poly.requires {
        for (assoc, ty) in &r.assoc {
            let Some((parameter, args)) = ty.applied_parameter() else {
                continue;
            };
            let inherited = r.written_at().is_some()
                && r.obligation_source.is_none()
                && r.output_refinement.is_none()
                && r.trait_.assocs_in_bounds().any(|name| name == assoc)
                && args.len() == r.binders.len()
                && args.iter().zip(&r.binders).all(|(arg, (name, _))| {
                    matches!(&arg.term.node, crate::ccl::TypedExprNode::Var(n) if n == name)
                });
            // Two slots sharing a parameter relate their associated types.
            members
                .entry(parameter.id)
                .and_modify(|single| *single = false)
                .or_insert(inherited);
        }
    }
    members
        .into_iter()
        .filter_map(|(id, inherited)| inherited.then_some(id))
        .collect()
}

/// Reduce a declaration in the same position as the bound of its member in the
/// resulting scheme. Keep the proof only if the type expresses every premise.
pub(in crate::ccl::infer) fn written_member_bound(
    solver: &mut Solver,
    definition: &Telescope,
    parameter: &Rc<TypeParam>,
    bound: &Type,
) -> Option<Type> {
    let declared = super::traits::DeclaredAssocBound::capture(solver, bound)?;
    if !declared.kinds.is_empty() {
        return None;
    }
    if declared.capabilities.is_empty() {
        return Some(declared.ty);
    }
    let mut proof = Rc::unwrap_or_clone(
        super::scheme::PolyScheme::poly(0, Type::Tuple(Vec::new())).polymorphic,
    );
    proof.params.push(crate::ccl::ty::PolyParam::with_bound(
        Rc::clone(parameter),
        Some(declared.ty),
        None,
    ));
    proof.capability_scheme = declared.capabilities;
    clauses::generalize(solver, Some(definition), &mut proof);
    if proof.params.len() != 1 || !proof.capability_scheme.is_empty() {
        return None;
    }
    proof.params[0].bound().cloned()
}

/// The trait supplies its default bounds at every use. Keep explicitly
/// stated bounds, including tighter bounds on an associated type family.
pub(in crate::ccl::infer) fn omit_inherited_bounds(poly: &mut PolyType) {
    let inherited = inherited_member_bounds(poly);
    remove_member_bounds(poly, |p| {
        p.bound_at.is_none() && inherited.contains(&p.param.id)
    });
}

/// Remove the bound from the declaration and from each reference to its
/// parameter. A family keeps the domains of its indices.
fn remove_member_bounds(poly: &mut PolyType, omit: impl Fn(&crate::ccl::ty::PolyParam) -> bool) {
    let mut replace = BoundSubstitutions::default();
    for p in &mut poly.params {
        if omit(p) {
            let mut param = (*p.param).clone();
            param.bound = None;
            p.kind = match p.kind.family_domains() {
                Some(domains) => crate::ccl::ty::TypeKind::family(domains.to_vec(), None),
                None => crate::ccl::ty::TypeKind::Type,
            };
            replace.members.insert(p.param.id, Rc::new(param));
        }
    }
    if !replace.members.is_empty() {
        poly.rewrite_held(&mut replace);
    }
}

/// A retained member still gets its trait's bound when replayed. Its checking
/// declaration only needs to survive where the scheme reads a private argument
/// of that bound or the graph added another constraint on it.
fn project_inherited_member_bounds(
    solver: &Solver,
    cutoff: Level,
    definition: &Telescope,
    poly: &mut PolyType,
    checks: &[TraitRequirement],
    declared: &HashMap<TypeParamId, Type>,
    instances: &InstanceTable,
) -> bool {
    if declared.is_empty() {
        return false;
    }
    let inherited = inherited_member_bounds(poly);
    let implicit: HashSet<_> = poly
        .params
        .iter()
        .filter(|p| p.param.anonymous || p.param.bound_hole)
        .map(|p| p.param.id)
        .collect();
    let mut candidates = HashMap::new();
    for p in &poly.params {
        let Some(proof) = declared.get(&p.param.id) else {
            continue;
        };
        if !inherited.contains(&p.param.id)
            || !p
                .bound()
                .is_some_and(|bound| crate::ccl::ty::cmp_type_for_term(bound, proof).is_eq())
        {
            continue;
        }
        let mut reads = ParameterReads::default();
        proof.walk_held(&mut reads);
        let private: Vec<_> = reads
            .seen
            .into_iter()
            .filter(|id| implicit.contains(id))
            .collect();
        candidates.insert(p.param.id, private);
    }
    while !candidates.is_empty() {
        let mut projected = poly.clone();
        remove_member_bounds(&mut projected, |p| candidates.contains_key(&p.param.id));
        let reads =
            Inventory::for_scheme(solver, cutoff, definition, &projected, checks, instances);
        let before = candidates.len();
        candidates.retain(|_, candidate| candidate.iter().all(|id| !reads.parameters.contains(id)));
        if candidates.len() == before {
            let private: HashSet<_> = candidates.values().flatten().copied().collect();
            projected.params.retain(|p| !private.contains(&p.param.id));
            *poly = projected;
            return true;
        }
    }
    false
}

/// Keep a written requirement's member only when the scheme reads it or
/// constrains it beyond the trait declaration. The definition and its
/// specialization still have the original parameters for checking the body.
fn scheme_inventory(
    solver: &Solver,
    cutoff: Level,
    definition: &Telescope,
    poly: &mut PolyType,
    checks: &[TraitRequirement],
    instances: &InstanceTable,
) -> Inventory {
    let members = inherited_member_bounds(poly);
    let private: HashSet<_> = poly
        .params
        .iter()
        .filter(|p| {
            // Lowering puts the trait's default in the member's kind. A
            // bound from the clause has a span, including for member families.
            // A parameter for a hole in an inherited bound has no
            // independent declaration once the bound has been discharged.
            p.param.anonymous
                || p.param.bound_hole
                || members.contains(&p.param.id)
                    && p.bound_at.is_none()
                    && p.lower.is_empty()
                    && p.upper.is_empty()
        })
        .map(|p| p.param.id)
        .filter(|id| {
            !poly.result_barriers.iter().any(|b| b.parameter == *id)
                && !poly
                    .function_kinds
                    .bindings
                    .iter()
                    .any(|b| b.parameter == *id)
        })
        .collect();
    if private.is_empty() {
        return Inventory::for_scheme(solver, cutoff, definition, poly, checks, instances);
    }

    let without_members = |r: &Rc<TraitRequirement>, omit: &dyn Fn(TypeParamId) -> bool| {
        let removes = |t: &Type| t.applied_parameter().is_some_and(|(p, _)| omit(p.id));
        if !r.assoc.iter().any(|(_, ty)| removes(ty)) {
            return Rc::clone(r);
        }
        let mut r = (**r).clone();
        r.assoc.retain(|(_, ty)| !removes(ty));
        Rc::new(r)
    };
    let params = std::mem::take(&mut poly.params);
    let requires = std::mem::take(&mut poly.requires);
    poly.params.extend(
        params
            .iter()
            .filter(|p| !private.contains(&p.param.id))
            .cloned(),
    );
    poly.requires.extend(
        requires
            .iter()
            .map(|r| without_members(r, &|id| private.contains(&id))),
    );
    let inventory = Inventory::for_scheme(solver, cutoff, definition, poly, checks, instances);
    let omitted = |id| private.contains(&id) && !inventory.parameters.contains(&id);
    poly.params = params
        .into_iter()
        .filter(|p| !omitted(p.param.id))
        .collect();
    poly.requires = requires
        .iter()
        .map(|r| without_members(r, &omitted))
        .collect();
    if private.iter().any(|id| !omitted(*id)) {
        Inventory::for_scheme(solver, cutoff, definition, poly, checks, instances)
    } else {
        inventory
    }
}

/// Form the type and its premises from the checked graph. The reduction and the
/// inventory exist only during generalization, not in the resulting type.
pub(super) fn generalize(
    solver: &mut Solver,
    cutoff: Level,
    (definition, opaque): (&Telescope, &HashMap<Name, Type>),
    mut poly: PolyType,
    checks: &[TraitRequirement],
    pending: Vec<SubtypeRequirement>,
    instances: &InstanceTable,
) -> (PolyType, Option<Rc<ReductionScope>>) {
    let written_bounds = if solver.written_associated_bounds.is_empty() {
        HashMap::new()
    } else {
        poly.params
            .iter()
            .filter_map(|p| solver.written_associated_bounds.remove_entry(&p.param.id))
            .collect()
    };
    // A signature with no type parameters or inference variables cannot
    // take type information from its caller for a join in its body. The
    // definition's own check decides those joins.
    let checks = if poly.params.is_empty()
        && !checks.is_empty()
        && !crate::ccl::subst::type_contains_infer(&poly.body)
    {
        &[]
    } else {
        checks
    };
    poly.expand_subtype_kind_bounds();
    // An unresolved comparison is a root just like a written constraint. Its
    // live endpoints still need the same scope projection as recorded bounds.
    let declared = poly.subtypes.len();
    poly.subtypes.extend(pending);
    let inventory = scheme_inventory(solver, cutoff, definition, &mut poly, checks, instances);
    let before = solver.capability_revision();
    for c in &inventory.capability_variables {
        if c.level(solver) > cutoff {
            c.constrain_definite_raises(solver);
        }
    }
    let reduced_result = if let Type::Fun {
        binder, codomain, ..
    } = &mut poly.body
        && let Some(result) =
            determined_result(solver, cutoff, definition, binder, codomain, &inventory)
    {
        **codomain = result;
        true
    } else {
        false
    };
    let inventory = if reduced_result || before != solver.capability_revision() {
        Inventory::for_scheme(solver, cutoff, definition, &poly, checks, instances)
    } else {
        inventory
    }
    .project_indices(
        solver,
        cutoff,
        (definition, opaque),
        &poly,
        checks,
        instances,
    );
    let reduction = Reduction::from_inventory(solver, cutoff, definition, &inventory);
    let mut captured_kind_binders = HashMap::new();
    let captured_kinds = inventory.kinds.iter().chain(
        inventory
            .variables
            .iter()
            .filter(|v| v.level(solver) <= cutoff)
            .flat_map(|v| v.witness_scopes(solver))
            .filter_map(|scope| match scope {
                crate::ccl::infer_var::WitnessScope::Kind(kind) => Some(kind),
                crate::ccl::infer_var::WitnessScope::Binders(_) => None,
            }),
    );
    for kind in captured_kinds {
        if !kind.is_quantified()
            && kind.level(solver) <= cutoff
            && let Some(owner) = kind.binders_of()
            && owner.binders_owner().level(solver) > cutoff
        {
            let anchor = captured_kind_binders
                .entry(owner.binders_owner().uid)
                .or_insert_with(|| Rc::clone(kind));
            if (kind.level(solver), kind.uid) < (anchor.level(solver), anchor.uid) {
                *anchor = Rc::clone(kind);
            }
        }
    }
    let mut local_names = HashSet::new();
    for v in &inventory.variables {
        if v.level(solver) > cutoff {
            local_names.extend(
                v.telescope
                    .iter()
                    .filter(|n| !definition.contains(n))
                    .cloned(),
            );
        }
    }
    for k in &inventory.kinds {
        if k.level(solver) > cutoff {
            local_names.extend(
                k.telescope
                    .iter()
                    .filter(|n| !definition.contains(n))
                    .cloned(),
            );
        }
    }
    for c in &inventory.capability_variables {
        if c.level(solver) > cutoff {
            local_names.extend(
                c.telescope
                    .iter()
                    .filter(|n| !definition.contains(n))
                    .cloned(),
            );
        }
    }
    // Each call proof in the type refers to its actual premise, never to the
    // definition's watch list or narrowed candidate rows.
    let effect_proofs: HashSet<_> = inventory
        .capability_variables
        .iter()
        .filter(|c| !c.is_quantified() && c.level(solver) > cutoff)
        .flat_map(|c| c.trait_effects(solver).into_iter().map(|(o, _)| o.uid))
        .collect();
    let mut obligations: Vec<_> = inventory
        .obligations
        .iter()
        .filter(|o| {
            inventory.term_obligations.contains(&o.uid)
                || effect_proofs.contains(&o.uid)
                || !o.effect_is_fixed()
        })
        .filter_map(|o| o.scheme_relation().map(|r| (o, r)))
        .collect();
    obligations.sort_by_key(|(proof, _)| proof.uid);
    // The trait requirement repeats the contribution it made to its own
    // fresh position. Retain independent producers, including any bounds of
    // a variable merged into this one, and all transformed contributions.
    let mut supplied = HashMap::new();
    for (obligation, requirement) in &obligations {
        for (member, slot) in &requirement.assoc {
            if let Type::Infer(v) = slot
                && reduction.bounds(v).is_none()
                && let Some(answer) = obligation.deposited_member(member)
                && closed_witness(&answer)
            {
                supplied.insert(v.uid, answer);
            }
        }
    }
    let proof_indices = obligations
        .iter()
        .enumerate()
        .map(|(i, (proof, _))| (proof.uid, i + poly.requires.len()))
        .collect();
    let join_outputs: HashSet<_> = checks
        .iter()
        .flat_map(|join| &join.assoc)
        .filter_map(|(_, ty)| match ty {
            Type::Infer(v) if inventory.observed.get(&v.uid) == Some(&false) => {
                let representative = reduction.representative(v);
                (representative.uid == v.uid).then_some(v.uid)
            }
            _ => None,
        })
        .collect();
    let mut project = Project {
        solver,
        join_outputs,
        cutoff,
        definition,
        omitted_indices: &inventory.omitted_indices,
        reduction: &reduction,
        local_names,
        parameters: Vec::new(),
        values: HashMap::new(),
        placing: HashSet::new(),
        proof_indices,
        kind_formals: HashMap::new(),
        captured_kind_binders,
        capability_formals: HashMap::new(),
        ordering_formals: HashMap::new(),
        capability_scheme: CapabilityScheme::default(),
        function_kinds: FunctionKindScheme::default(),
        result_barriers: Vec::new(),
        memo: Default::default(),
        names: HeldNames::default(),
    };
    let pending = poly.subtypes.split_off(declared);
    poly.rewrite_held(&mut project);
    for r in pending {
        let id = Subst::id();
        let (sl, sr) = r
            .context
            .as_deref()
            .map_or((&id, &id), |c| (&c.lower, &c.upper));
        poly.subtypes.extend(
            project
                .subtype((&r.lower, sl), (&r.upper, sr), None)
                .map(|premise| premise.at(r.origins)),
        );
    }
    let mut variables = inventory.variables;
    variables.sort_by_key(|v| v.uid);
    for v in variables {
        if v.level(project.solver) <= cutoff || reduction.contains(&v) {
            continue;
        }
        let bounds = reduction
            .bounds(&v)
            .unwrap_or_else(|| v.bounds(project.solver))
            .clone();
        let owner = Type::Infer(Rc::clone(&v));
        // The graph carries the edges once in each incident variable; both
        // directions and delegated incoming adjacency state the same relation.
        for bound in subtype_bounds(project.solver, bounds.lower()) {
            if let Some(answer) = supplied.get(&v.uid)
                && bound.self_subst.is_id()
                && bound.ty_subst.is_id()
                && crate::ccl::ty::cmp_type_for_term(answer, &bound.ty).is_eq()
            {
                continue;
            }
            poly.subtypes.extend(
                project
                    .subtype(
                        (&bound.ty, &bound.ty_subst),
                        (&owner, &bound.self_subst),
                        None,
                    )
                    .map(|premise| premise.at((bound.origin, None))),
            );
        }
        for bound in subtype_bounds(project.solver, bounds.upper()) {
            poly.subtypes.extend(
                project
                    .subtype(
                        (&owner, &bound.self_subst),
                        (&bound.ty, &bound.ty_subst),
                        None,
                    )
                    .map(|premise| premise.at((None, bound.origin))),
            );
        }
        for below in bounds.incoming_variables() {
            let lower = project.ty(&Type::Infer(Rc::clone(below)));
            let upper = project.ty(&owner);
            poly.subtypes.extend(project.relation(lower, upper));
        }
        for guarded in &bounds.guarded_upper {
            let bound = &guarded.bound;
            poly.subtypes.extend(
                project
                    .subtype(
                        (&owner, &bound.self_subst),
                        (&bound.ty, &bound.ty_subst),
                        Some(&guarded.guard),
                    )
                    .map(|premise| premise.at((None, bound.origin))),
            );
        }
        for kind in &bounds.type_kinds {
            let ty = project.ty(&owner);
            let kind = kind.map_children(|child| project.ty(child));
            let binders = project.scope(std::iter::once(&ty).chain(kind.children()));
            poly.memberships
                .push(crate::ccl::ty::MembershipRequirement { ty, kind, binders });
        }
    }
    let mut kinds = inventory.kinds;
    let mut range_free_kinds = HashSet::new();
    let mut kind_binders = BTreeSet::new();
    #[expect(
        clippy::mutable_key_type,
        reason = "premise identity does not read solver state"
    )]
    let mut seen_kind_bounds = HashSet::new();
    kinds.sort_by_key(|k| k.uid);
    for k in kinds {
        if k.level(project.solver) <= cutoff {
            continue;
        }
        let owner = project.kind(&k);
        let carries_ranges = carries_witness_ranges(project.solver, &k);
        if !carries_ranges {
            range_free_kinds.insert(owner.uid);
        }
        let edges: Vec<_> = kind_bounds(project.solver, &k, carries_ranges).collect();
        for (lower, mut other, mut frame) in edges {
            kind_binders.extend(kind_frame_names(&k, &other, &frame));
            other.rewrite_held(&mut project);
            frame.rewrite_held_payloads(&mut project);
            if frame.is_id()
                && matches!(&other, crate::ccl::ty::FunKind::Var(k) if k.uid == owner.uid)
            {
                continue;
            }
            let bound = FunctionKindBound {
                owner: Rc::clone(&owner),
                other,
                lower,
                frame,
                reciprocal_at: None,
            };
            if seen_kind_bounds.insert(bound.clone()) {
                project.function_kinds.bounds.push(bound);
            }
        }
    }
    let mut capabilities = inventory.capability_variables;
    let mut capability_premises = inventory.capability_premises;
    capabilities.sort_by_key(|c| c.uid);
    #[expect(
        clippy::mutable_key_type,
        reason = "premise identity does not read solver state"
    )]
    let mut seen_capability_premises = HashSet::new();
    for c in capabilities {
        if c.level(project.solver) <= cutoff {
            continue;
        }
        project.capability(&c);
        for mut premise in capability_premises
            .remove(&c.uid)
            .expect("the scheme inventory recorded this variable's premises")
        {
            premise.rewrite_held(&mut project);
            if seen_capability_premises.insert(premise.clone()) {
                project.capability_scheme.premises.push(premise);
            }
        }
        for (obligation, assoc) in c.trait_effects(project.solver) {
            let premise = *project
                .proof_indices
                .get(&obligation.uid)
                .expect("an associated effect names a generalized trait judgment");
            let owner = project.capability(&c);
            let premise = CapabilityPremise::TraitEffect {
                owner,
                premise,
                assoc,
            };
            if seen_capability_premises.insert(premise.clone()) {
                project.capability_scheme.premises.push(premise);
            }
        }
    }
    let mut orderings = inventory.orderings;
    orderings.sort_by_key(|r| r.ordering().expect("ordering").id);
    for r in orderings {
        let formal = project
            .ordering(&r)
            .expect("an original ordering becomes a declaration");
        project.capability_scheme.orderings.push(formal);
    }
    let mut non_functions = HashSet::new();
    let mut declared_bounds = DeclaredAssocBounds::new();
    for (obligation, mut r) in obligations {
        r.rewrite_held(&mut project);
        if let Some(source) = r.obligation_source {
            for (member, bound) in obligation.declared_bounds() {
                if let Some(bound) = project.declared_assoc_bound(&bound) {
                    declared_bounds.entry(source).or_default().push((
                        r.trait_.clone(),
                        member.clone(),
                        bound,
                    ));
                }
            }
        }
        for (position, operand) in r.args.iter().enumerate() {
            if let Type::Param(parameter) = operand.peel_refinements()
                && obligation.excludes_function_operand(position)
            {
                non_functions.insert(parameter.id);
            }
        }
        let names = project.names.in_trait_operands(&r, EVERY_READ);
        r.binders.extend(project.scope_names(names));
        poly.requires.push(Rc::new(r));
    }
    let mut replayed_kind_edges = HashSet::new();
    let mut anonymous_join_kinds = HashMap::new();
    for join in checks {
        let operands = join.join_alternatives().expect("a join check");
        let mut distinct = Vec::new();
        for operand in operands {
            let ty = project.ty(operand);
            if !distinct.contains(&ty) {
                distinct.push(ty);
            }
        }
        if distinct.len() <= 1 {
            continue;
        }
        let mut premise = join.clone();
        premise.args = vec![Type::Tuple(distinct)];
        premise.assoc.retain_mut(|(_, ty)| {
            if matches!(ty, Type::Infer(v) if project.join_outputs.contains(&v.uid)) {
                *ty = project.ty(ty);
                true
            } else {
                false
            }
        });
        premise.binders = project.scope(
            premise
                .args
                .iter()
                .chain(premise.assoc.iter().map(|(_, ty)| ty)),
        );
        // A join replays each operand below its result, including the kind
        // edge. For a family the comparison must cover all declared indices
        // in their own coordinates. Framed edges keep their witness mappings.
        let direct = |ty: &Type| {
            ty.applied_parameter().is_some_and(|(p, args)| {
                args.len() == premise.binders.len()
                    && at_declared_indices(p, args, &premise.binders)
            })
        };
        if let [(_, Type::Infer(output))] = join.assoc.as_slice()
            && let Some(kind) = project.kind_formals.get(&output.fun_kind().uid)
        {
            let output_kind = kind.uid;
            let mut inputs = BTreeSet::new();
            for operand in operands {
                if let Type::Infer(input) = operand
                    && direct(&project.ty(operand))
                    && let Some(kind) = project.kind_formals.get(&input.fun_kind().uid)
                {
                    inputs.insert(kind.uid);
                }
            }
            match premise.assoc.as_slice() {
                [(_, ty)] if direct(ty) => {
                    replayed_kind_edges.extend(inputs.into_iter().map(|kind| (kind, output_kind)));
                }
                [] if premise.binders.is_empty() && !inputs.is_empty() => {
                    anonymous_join_kinds.insert(output_kind, inputs);
                }
                _ => {}
            }
        }
        poly.requires.push(Rc::new(premise));
    }
    project.function_kinds.bounds.retain(|bound| {
        let crate::ccl::ty::FunKind::Var(other) = &bound.other else {
            return true;
        };
        let edge = if bound.lower {
            (other.uid, bound.owner.uid)
        } else {
            (bound.owner.uid, other.uid)
        };
        !bound.frame.is_id() || !replayed_kind_edges.contains(&edge)
    });
    let existing: HashSet<_> = poly
        .function_kinds
        .term_binders
        .iter()
        .map(|(name, _)| name)
        .collect();
    kind_binders.retain(|name| !existing.contains(name));
    poly.function_kinds
        .term_binders
        .extend(project.scope_names(kind_binders));
    // Inferred clause parameters are added later, when their inputs are
    // known. They can precede a written parameter whose bound needs them.
    let generated = project.parameters.iter().map(|p| p.param.id).collect();
    poly.result_barriers.append(&mut project.result_barriers);
    poly.params.append(&mut project.parameters);
    poly.function_kinds.expand_reciprocal_bounds();
    poly.function_kinds
        .parameters
        .append(&mut project.function_kinds.parameters);
    poly.function_kinds
        .bindings
        .append(&mut project.function_kinds.bindings);
    poly.function_kinds
        .bounds
        .append(&mut project.function_kinds.bounds);
    poly.capability_scheme
        .parameters
        .append(&mut project.capability_scheme.parameters);
    poly.capability_scheme
        .premises
        .append(&mut project.capability_scheme.premises);
    poly.capability_scheme
        .orderings
        .append(&mut project.capability_scheme.orderings);
    let replayed_kinds = replayed_kind_edges
        .iter()
        .flat_map(|&(a, b)| [a, b])
        .collect();
    let solver = project.solver;
    // A type comparison can supply a kind incidence even when another
    // path later makes that comparison redundant. Remove only the
    // repeated facts here. Other projections still need the declarations.
    #[expect(clippy::mutable_key_type, reason = "kind bounds are detached")]
    let supplied = replayed_application_kinds(solver, &poly);
    poly.function_kinds
        .bounds
        .retain(|bound| !supplied.contains(bound));
    let generated = minimize(
        solver,
        &mut poly,
        cutoff,
        definition,
        generated,
        instances,
        Evidence {
            range_free_kinds,
            replayed_kinds,
            anonymous_join_kinds,
            captures: HashSet::new(),
            non_functions,
            declared_bounds,
            written_bounds,
            checks,
        },
    );

    struct Audit<'s> {
        captures: bool,
        solver: &'s Solver,
        cutoff: Level,
        declared: HashSet<HeldKey>,
        scopes: Vec<(*const PolyType, HashSet<HeldKey>)>,
        terms: HashSet<(*const HeldTerm, Vec<*const PolyType>)>,
    }
    impl HeldVisitor for Audit<'_> {
        fn held(&mut self, held: Held) {
            let valid = if held.is_quantified() {
                let key = held.key();
                self.declared.contains(&key) || self.scopes.iter().any(|(_, s)| s.contains(&key))
            } else {
                self.captures |= matches!(held, Held::Infer(_));
                held.level(self.solver)
                    .is_some_and(|level| level <= self.cutoff)
            };
            assert!(
                valid,
                "a polymorphic type must express local {:?} as a parameter or premise",
                held.key()
            );
        }
        fn type_node(&mut self, ty: &Type) {
            if let Type::Poly(p) = ty {
                self.scopes.push((Rc::as_ptr(p), p.declared_handles()));
            }
        }
        fn leave_type(&mut self, ty: &Type) {
            if matches!(ty, Type::Poly(_)) {
                self.scopes.pop();
            }
        }
        fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
            // The same term can be reached under different declarations.
            let scopes = self.scopes.iter().map(|(poly, _)| *poly).collect();
            self.terms.insert((Rc::as_ptr(term), scopes))
        }
    }
    let mut audit = Audit {
        captures: false,
        solver,
        cutoff,
        declared: poly.declared_handles(),
        scopes: Vec::new(),
        terms: HashSet::new(),
    };
    poly.walk_held(&mut audit);
    let scope = audit.captures.then(|| {
        Rc::new(ReductionScope {
            cutoff,
            definition: definition.clone(),
            generated,
        })
    });
    (poly, scope)
}

/// Facts supplied by the original constraint graph. Later reductions
/// can rely on the remaining premises alone.
#[derive(Default)]
struct Evidence<'a> {
    range_free_kinds: HashSet<FunKindVarId>,
    replayed_kinds: HashSet<FunKindVarId>,
    anonymous_join_kinds: HashMap<FunKindVarId, BTreeSet<FunKindVarId>>,
    captures: HashSet<FunKindVarId>,
    non_functions: HashSet<TypeParamId>,
    declared_bounds: DeclaredAssocBounds,
    written_bounds: HashMap<TypeParamId, Type>,
    checks: &'a [TraitRequirement],
}

fn minimize(
    solver: &mut Solver,
    poly: &mut PolyType,
    cutoff: Level,
    definition: &Telescope,
    mut generated: HashSet<TypeParamId>,
    instances: &InstanceTable,
    mut evidence: Evidence<'_>,
) -> HashSet<TypeParamId> {
    let written = poly
        .params
        .iter()
        .map(|p| p.param.id)
        .filter(|id| !generated.contains(id))
        .collect();
    // A substitution can expose a new bound, and discharging a premise can
    // remove the last use of a parameter or its kind. Each round works on
    // the resulting type. Rebuild the comparison basis before choosing
    // further witnesses for the new set of demands.
    loop {
        let mut changed = minimize_requirements(solver, poly, instances);
        changed |=
            reduce_type_and_kind_relations(solver, definition, poly, &mut evidence, &generated);
        if substitute_family_definitions(solver, poly) {
            continue;
        }
        changed |= remove_replayed_join_comparisons(poly);
        changed |= retain_used_parameters(poly, &generated);
        changed |= retain_kind_frame_binders(&mut poly.function_kinds);
        // A bound supplied by a trait takes precedence over inferring a
        // private slot of that bound independently.
        if project_bounds(
            solver,
            definition,
            &generated,
            &evidence.non_functions,
            &evidence.declared_bounds,
            poly,
        ) || fold_unboxed_result_bounds(poly)
        {
            continue;
        }
        changed |= project_body_kind_bounds(solver, definition, poly);
        changed |= remove_unused_requirement_binders(solver, poly);
        changed |= entailment::remove_redundant(solver, poly);
        changed |= clauses::generalize(solver, Some(definition), poly);
        changed |= project_inherited_member_bounds(
            solver,
            cutoff,
            definition,
            poly,
            evidence.checks,
            &evidence.written_bounds,
            instances,
        );
        changed |= minimize_capability_relations(poly);
        // Narrow a quantifier only after projecting the bounds that can
        // use it at its original domain.
        if changed {
            continue;
        }
        changed = project_member_indices(solver, poly, &mut generated)
            || project_member_lookup_bound(solver, poly)
            || project_scoped_member_bounds(solver, cutoff, poly, &generated)
            || remove_unused_family_indices(solver, poly, &mut generated)
            || project_key_families(solver, poly, &generated);
        changed |= reduce_ordering_scopes(solver, definition, poly)
            || project_shared_input(solver, definition, cutoff, &generated, poly);
        let memberships = poly.memberships.len();
        poly.memberships
            .retain(|premise| !proves_unconditional_membership(solver, premise));
        if changed
            || memberships != poly.memberships.len()
            || retain_used_barrier_binders(poly)
            || eliminate_default_parameter_kinds(solver, definition, poly)
        {
            continue;
        }

        // Only after exhausting equivalences may we restrict the accepted
        // arguments. Resume exact reduction after each strengthening.
        if !strengthen_private_family_bounds(solver, poly, &generated)
            && !strengthen_local_indices(solver, poly, &mut generated)
            && !strengthen_unused_trait_scopes(poly)
        {
            break;
        }
    }
    order_bound_parameters(poly, &written);
    poly.compact_kind_bounds();
    bind_requirements_to_arguments(solver, poly);
    poly.inline_ordering_declarations();
    generated
}

/// A reported scheme with a shared variable can gain a closed bound
/// after its definition. Only its inferred parameters are candidates
/// for elimination when that happens.
#[derive(Debug)]
pub(in crate::ccl::infer) struct ReductionScope {
    cutoff: Level,
    definition: Telescope,
    generated: HashSet<TypeParamId>,
}

impl ReductionScope {
    pub(in crate::ccl::infer) fn resume(
        &self,
        solver: &mut Solver,
        poly: &mut PolyType,
        instances: &InstanceTable,
        captures: HashSet<FunKindVarId>,
    ) {
        // A type can have reciprocal kind bounds even when none of
        // its subtypes supplies a kind bound.
        poly.expand_subtype_kind_bounds();
        poly.function_kinds.expand_reciprocal_bounds();
        minimize(
            solver,
            poly,
            self.cutoff,
            &self.definition,
            self.generated.clone(),
            instances,
            Evidence {
                captures,
                ..Default::default()
            },
        );
    }
}

/// A captured type can be the last read of a binder or the last
/// unknown in a structural comparison. Check both after the run
/// supplies that type to its contracts.
pub(in crate::ccl::infer) fn settle_captured_types(solver: &mut Solver, poly: &mut PolyType) {
    let projected = poly.expand_subtype_kind_bounds();
    remove_unused_requirement_binders(solver, poly);
    entailment::remove_redundant(solver, poly);
    if projected {
        poly.compact_kind_bounds();
    }
}

/// Close captured capability sets and reduce the fixed clauses they determine.
pub(in crate::ccl::infer) fn close_captured_capabilities(
    solver: &mut Solver,
    poly: &mut PolyType,
) -> bool {
    if !poly.capability_scheme.settle_captured_endpoints(solver) {
        return false;
    }
    clauses::generalize(solver, None, poly);
    true
}

/// F(x) <: B records a lower bound on B's kind at the actual x, and
/// an upper bound on the kind shared by F and its instance. B can have
/// indices of its own. At its declared indices the substitution is the
/// identity, so the receiving variable is the same as for an ordinary B.
/// Instantiation supplies both bounds even on part of F's domain.
/// In the reverse direction the solver can put the bound on B without
/// visiting the suspended family's bounds. Keep that frame explicitly.
#[expect(
    clippy::mutable_key_type,
    reason = "detached kind bounds hash only endpoint identities and direction"
)]
fn replayed_application_kinds(solver: &mut Solver, poly: &PolyType) -> HashSet<FunctionKindBound> {
    let mut applied = HashSet::new();
    if !poly.function_kinds.bounds.iter().any(|b| !b.frame.is_id()) {
        return applied;
    }
    let declarations: HashMap<_, _> = poly.params.iter().map(|p| (p.param.id, p)).collect();
    let special: HashSet<_> = poly
        .result_barriers
        .iter()
        .map(|b| b.parameter)
        .chain(
            poly.subtypes
                .iter()
                .filter_map(|r| r.defined_parameter().map(|(p, _)| p.id)),
        )
        .collect();
    for (i, relation) in poly.subtypes.iter().enumerate() {
        let (Type::FamilyApp(app), Some((bound, args))) =
            (&relation.lower, relation.upper.applied_parameter())
        else {
            continue;
        };
        let (binders, exit) = match relation.context.as_deref() {
            None => (&[][..], None),
            Some(c)
                if c.lexical.is_empty()
                    && c.upper.is_id()
                    && (c.lower.is_id() || c.lower.is_unkeyed_join()) =>
            {
                (c.binders.as_slice(), (!c.lower.is_id()).then_some(&c.lower))
            }
            Some(_) => continue,
        };
        if special.contains(&app.param.id)
            || special.contains(&bound.id)
            || !at_declared_indices(bound, args, binders)
        {
            continue;
        }
        let Some((other, owner)) = poly.subtype_endpoint_kinds(i) else {
            continue;
        };
        // As at instantiation, read the rewritten declaration. Occurrences
        // may still carry the domains from before reduction.
        let Some(declaration) = declarations.get(&app.param.id) else {
            continue;
        };
        let Some(domains) = declaration.kind.family_domains() else {
            continue;
        };
        let names = declaration.param.index_names();
        if names.len() != app.args.len() || domains.len() != names.len() {
            continue;
        }
        let frame = crate::ccl::subst::family_instance(
            solver,
            names.iter().zip(domains),
            app.args.iter().map(|arg| &arg.term),
        );
        // At the declared indices the only change of scope is the
        // comparison's own join. It acts on the lower bound. The upper
        // endpoint is already independent of every joined binder.
        let frame = match exit {
            None => frame,
            Some(join) if frame.is_id() && join.acting_on_type(&relation.upper).is_id() => {
                join.clone()
            }
            Some(_) => continue,
        };
        applied.insert(FunctionKindBound {
            owner: Rc::clone(other),
            other: crate::ccl::FunKind::Var(Rc::clone(owner)),
            lower: false,
            frame: Subst::id(),
            reciprocal_at: None,
        });
        // At equal domains the instance can rename a variable argument.
        // In the forward direction this also supplies the application
        // recorded before the domains agreed. The converse need not hold.
        let selection = frame
            .binders()
            .any(|name| frame.renamed(name).is_some())
            .then(|| Subst::family_arguments(names, &app.args));
        for frame in std::iter::once(frame).chain(selection) {
            applied.insert(FunctionKindBound {
                owner: Rc::clone(owner),
                other: crate::ccl::FunKind::Var(Rc::clone(other)),
                lower: true,
                frame,
                reciprocal_at: None,
            });
        }
    }
    applied
}

/// Instantiation supplies the kind of a type parameter under its declared
/// indices. Keep a separate kind only where the scheme observes further facts.
fn eliminate_default_parameter_kinds(
    solver: &mut Solver,
    definition: &Telescope,
    poly: &mut PolyType,
) -> bool {
    let kinds = &poly.function_kinds;
    if kinds.bindings.is_empty() {
        return false;
    }
    let declarations: HashMap<_, _> = poly.params.iter().map(|p| (p.param.id, p)).collect();
    let candidates: Vec<_> = kinds
        .bindings
        .iter()
        .filter(|binding| {
            let Some(declaration) = declarations.get(&binding.parameter) else {
                return false;
            };
            let parameter = &declaration.param;
            let names = parameter.index_names();
            if !binding.witness_scopes.is_empty() || parameter.arity != names.len() {
                return false;
            }
            // The declaration determines the admissible index scope. A private
            // kind with a wider telescope needs no additional names if no retained
            // fact can read that kind independently of its type.
            binding
                .kind
                .telescope
                .iter()
                .filter(|name| names.contains(name) || definition.contains(name))
                .eq(names.iter().rev().chain(definition.iter()))
        })
        .collect();
    if candidates.is_empty() {
        return false;
    }
    let mut reads = BodyProjectionReads::default();
    poly.walk_held(&mut visit_handles(1, |held| {
        if let Held::FunKind(kind) = held {
            *reads.kinds.entry(kind.binders_owner().uid).or_default() += 1;
        }
    }));
    reads.mark_replayed_kind_reads(poly);
    #[expect(clippy::mutable_key_type, reason = "kind bounds are detached")]
    let applied = replayed_application_kinds(solver, poly);
    let mut removed = HashSet::new();
    let mut removed_kinds = HashSet::new();
    for binding in candidates {
        if let Some(views) =
            local_kind_views(kinds, binding, &reads, None, |edge| applied.contains(edge))
        {
            removed.insert(binding.parameter);
            removed_kinds.extend(views);
        } else {
            // A retained comparison supplies its kind constraints whenever
            // it covers the parameter and nothing reads the kind separately.
            let supplied = poly.subtypes.iter().any(|relation| {
                let Some(binders) = relation.pointwise_binders() else {
                    return false;
                };
                [
                    (&relation.lower, &relation.upper),
                    (&relation.upper, &relation.lower),
                ]
                .into_iter()
                .any(|(parameter, bound)| {
                    covered_parameter(parameter, binders) == Some(binding.parameter)
                        && reads.kind_can_take_bound(binding, bound)
                })
            });
            if supplied {
                removed.insert(binding.parameter);
                removed_kinds.insert(binding.kind.uid);
            }
        }
    }
    discard_projected_kinds(&mut poly.function_kinds, &removed_kinds, |id| {
        removed.contains(&id)
    });
    !removed.is_empty()
}

/// Structural type slots in the current scheme, including invariant
/// positions. Terms and nested quantifiers each have their own scope.
fn walk_type_slots<'a>(
    roots: impl IntoIterator<Item = &'a Type>,
    mut visit: impl FnMut(&'a Type, &[&'a Name]),
) {
    let mut locals = Vec::new();
    let mut pending: Vec<_> = roots.into_iter().map(|ty| (ty, 0)).collect();
    while let Some((ty, depth)) = pending.pop() {
        if !matches!(ty, Type::Poly(_)) {
            locals.truncate(depth);
            visit(ty, &locals);
            if let Type::Let(binding) = ty {
                locals.push(&binding.name);
            }
            ty.walk_children(|child| pending.push((child, locals.len())));
        }
    }
}

#[derive(Default)]
struct BodyProjectionReads {
    types: HashMap<TypeParamId, usize>,
    /// Copies of premise operands in the checked signature of a method
    /// reference. The premise index is local to its enclosing scheme.
    method_slots: HashMap<(usize, TypeParamId), usize>,
    application_inputs: Vec<(Type, Type)>,
    nested_schemes: usize,
    kinds: HashMap<FunKindVarId, usize>,
    replayed_kind_reads: HashMap<FunKindVarId, usize>,
    capabilities: HashMap<CapabilityVarId, usize>,
    terms: HashMap<*const HeldTerm, usize>,
    term_refs: Option<HashMap<*const HeldTerm, Rc<HeldTerm>>>,
}

impl BodyProjectionReads {
    /// The premise's own occurrence plus its copies in method references.
    fn premise_reads(&self, index: usize, id: TypeParamId) -> usize {
        1 + self
            .method_slots
            .get(&(index, id))
            .copied()
            .unwrap_or_default()
    }

    fn for_local_region() -> Self {
        Self {
            term_refs: Some(HashMap::new()),
            ..Self::default()
        }
    }

    /// An identity kind incidence induced by an ordinary subtype will be
    /// recorded again when the transformed type comparison is emitted.
    fn for_type_projection(poly: &PolyType) -> Self {
        let mut reads = Self::default();
        poly.walk_held(&mut reads);
        reads.mark_replayed_kind_reads(poly);
        reads
    }

    fn mark_replayed_kind_reads(&mut self, poly: &PolyType) {
        if poly.function_kinds.bounds.is_empty() {
            return;
        }
        let implied: HashSet<_> = (0..poly.subtypes.len())
            .filter_map(|i| poly.subtype_kinds(i).map(|(a, b)| (a.uid, b.uid)))
            .collect();
        for bound in &poly.function_kinds.bounds {
            if bound
                .identity_endpoints()
                .is_some_and(|ends| implied.contains(&ends))
                && let crate::ccl::ty::FunKind::Var(other) = &bound.other
            {
                for kind in [&bound.owner, other] {
                    let owner = kind.binders_owner().uid;
                    *self.kinds.get_mut(&owner).unwrap() -= 1;
                    *self.replayed_kind_reads.entry(owner).or_default() += 1;
                }
            }
        }
    }

    /// Each parameter must occur only in the given region and at the
    /// independently counted positions, such as the two sides of a bound.
    fn accounts_for_type_reads(
        &self,
        local: &Self,
        parameters: impl IntoIterator<Item = TypeParamId> + Clone,
        direct: usize,
    ) -> bool {
        let mut check_terms = false;
        for id in parameters.clone() {
            let in_region = local.types.get(&id).copied().unwrap_or(0);
            if self.types.get(&id).copied().unwrap_or(0) != direct + in_region {
                return false;
            }
            check_terms |= in_region != 0;
        }
        if !check_terms {
            return true;
        }
        // Each held term's type reads are counted once. A term also used
        // outside the region would keep any parameters reachable through it.
        let mut outside = ParameterReads::default();
        let term_refs = local
            .term_refs
            .as_ref()
            .expect("local region keeps its terms");
        for (term, reads) in &local.terms {
            if self.terms.get(term) != Some(reads) {
                let term = &term_refs[term];
                if outside.enter_term(term) {
                    term.walk_held(&mut outside);
                }
            }
        }
        parameters.into_iter().all(|id| !outside.seen.contains(&id))
    }

    /// Each read of the parameter must be supplied by the replacement or the
    /// premises it discharges. The bound must also supply any kind binding.
    fn can_replace(
        &self,
        id: TypeParamId,
        binding: Option<&TypeParameterBinding>,
        bound: &Type,
        uses: usize,
    ) -> bool {
        self.types.get(&id) == Some(&uses)
            && binding.is_none_or(|binding| {
                binding.witness_scopes.is_empty() && self.kind_can_take_bound(binding, bound)
            })
    }

    fn private_kind(&self, kind: &FunKindVar, uses: usize) -> bool {
        kind.is_quantified()
            && kind.binders_of().is_none()
            && !kind.has_quantified_names()
            && self.kinds.get(&kind.uid) == Some(&uses)
    }

    fn kind_can_take_bound(&self, binding: &TypeParameterBinding, bound: &Type) -> bool {
        let kind = &binding.kind;
        if !self.private_kind(kind, 2) {
            return false;
        }
        let pin = kind.quantified_pin();
        if pin == KindPin::Unpinned {
            return true;
        }
        let replacement = match bound.fun_kind_of() {
            Some(crate::ccl::FunKind::Compute) => KindPin::Compute,
            Some(crate::ccl::FunKind::Data(None)) => KindPin::Plain,
            _ => return false,
        };
        pin.join(replacement.clone()) == replacement
    }
}

impl HeldVisitor for BodyProjectionReads {
    fn held(&mut self, held: Held) {
        match held {
            Held::FunKind(kind) => *self.kinds.entry(kind.binders_owner().uid).or_default() += 1,
            Held::Capability(c) => *self.capabilities.entry(c.uid).or_default() += 1,
            _ => {}
        }
    }
    fn type_node(&mut self, ty: &Type) {
        if let Some((parameter, _)) = ty.applied_parameter() {
            *self.types.entry(parameter.id).or_default() += 1;
        }
        if matches!(ty, Type::Poly(_)) {
            self.nested_schemes += 1;
        }
    }

    fn leave_type(&mut self, ty: &Type) {
        if matches!(ty, Type::Poly(_)) {
            self.nested_schemes -= 1;
        }
    }

    fn expression_node(&mut self, expression: &crate::ccl::TypedExpr) {
        use crate::ccl::expr::{CallObligation, TypedExprNode};

        if self.nested_schemes != 0 {
            return;
        }
        // A call can use a narrower input on the same computation when
        // its actual argument still fits. Keep the two typed views together.
        if let TypedExprNode::Apply { function, argument } = &expression.node
            && let Type::Fun {
                domain,
                fun_kind: crate::ccl::FunKind::Compute,
                ..
            } = &function.ty
            && domain.applied_parameter().is_some()
            && (matches!(&argument.ty, Type::Infer(_)) || closed_witness(&argument.ty))
        {
            self.application_inputs
                .push(((**domain).clone(), argument.ty.clone()));
        }
        let TypedExprNode::TraitFn {
            obligation: CallObligation::Premise(index),
            operands,
            ..
        } = &expression.node
        else {
            return;
        };
        // The premise supplies the method's operands and its inferred
        // signature. An explicit annotation, a nested scheme or a term
        // within the signature can still read the parameter independently.
        walk_type_slots(std::iter::once(&expression.ty).chain(operands), |ty, _| {
            if let Some((p, _)) = ty.applied_parameter() {
                *self.method_slots.entry((*index, p.id)).or_default() += 1;
            }
        });
    }

    fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
        let count = self.terms.entry(Rc::as_ptr(term)).or_default();
        *count += 1;
        if *count == 1
            && let Some(refs) = &mut self.term_refs
        {
            refs.insert(Rc::as_ptr(term), Rc::clone(term));
        }
        *count == 1
    }
}

type BoundUses<'a> = HashMap<TypeParamId, Vec<(usize, &'a SubtypeRequirement)>>;

/// Identify the bound a type can use and the dependent kind records it replaces.
struct BoundProjection<'a> {
    generated: &'a HashSet<TypeParamId>,
    kinds: &'a FunctionKindScheme,
    declarations: HashMap<TypeParamId, &'a crate::ccl::ty::PolyParam>,
    bindings: HashMap<TypeParamId, &'a TypeParameterBinding>,
    barriers: HashSet<TypeParamId>,
    capabilities: &'a CapabilityScheme,
    reads: BodyProjectionReads,
    non_functions: &'a HashSet<TypeParamId>,
    lower: BoundUses<'a>,
    upper: BoundUses<'a>,
}

type DeclaredAssocBounds = HashMap<
    super::traits::TraitObligationId,
    Vec<(
        super::traits::Trait,
        super::traits::Assoc,
        ProjectedAssocBound,
    )>,
>;

struct ProjectedAssocBound {
    ty: Type,
    parameters: HashSet<TypeParamId>,
    kinds: HashSet<FunKindVarId>,
    capabilities: CapabilityScheme,
}

fn private_declared_bound<'a>(
    declared: &'a DeclaredAssocBounds,
    requirement: &TraitRequirement,
    member: &super::traits::Assoc,
    demand: &Type,
    proof: &BoundProjection<'_>,
) -> Option<(&'a ProjectedAssocBound, Vec<usize>)> {
    let bounds = declared.get(&requirement.obligation_source?)?;
    bounds
        .iter()
        .filter(|(trait_, assoc, _)| *trait_ == requirement.trait_ && assoc == member)
        .find_map(|(_, _, bound)| {
            bound
                .private_premises(proof, demand)
                .map(|premises| (bound, premises))
        })
}

impl ProjectedAssocBound {
    /// Every generated declaration used to elaborate the bound can be left to
    /// the trait if its reads all lie within this demand and those declarations.
    fn private_premises(&self, proof: &BoundProjection<'_>, demand: &Type) -> Option<Vec<usize>> {
        use crate::ccl::infer_var::WitnessScope;

        if crate::ccl::ty::cmp_type_for_term(&self.ty, demand).is_ne() {
            return None;
        }
        let premises: Vec<_> = self
            .capabilities
            .premises
            .iter()
            .map(|premise| {
                proof
                    .capabilities
                    .premises
                    .iter()
                    .position(|present| present == premise)
            })
            .collect::<Option<_>>()?;
        let mut local = BodyProjectionReads::for_local_region();
        demand.walk_held(&mut local);
        for c in &self.capabilities.parameters {
            local.held(Held::Capability(Rc::clone(c)));
        }
        for &i in &premises {
            proof.capabilities.premises[i].walk_held(&mut local);
        }
        for id in &self.parameters {
            if !proof.can_replace_type(*id) {
                return None;
            }
            for ty in proof.declarations[id].kind.children() {
                ty.walk_held(&mut local);
            }
            if let Some(binding) = proof.bindings.get(id) {
                if !self.kinds.contains(&binding.kind.uid)
                    || !binding.witness_scopes.iter().all(|scope| {
                        matches!(scope, WitnessScope::Kind(k) if self.kinds.contains(&k.uid))
                    })
                {
                    return None;
                }
                binding.walk_kinds(&mut local);
            }
        }
        (proof
            .reads
            .accounts_for_type_reads(&local, self.parameters.iter().copied(), 0)
            && self.kinds.iter().all(|id| {
                proof.reads.kinds.get(id) == Some(&(1 + local.kinds.get(id).unwrap_or(&0)))
            })
            && self.capabilities.parameters.iter().all(|c| {
                proof.capabilities.parameters.iter().any(|p| p.uid == c.uid)
                    && proof.reads.capabilities.get(&c.uid) == local.capabilities.get(&c.uid)
            }))
        .then_some(premises)
    }
}

impl<'a> BoundProjection<'a> {
    fn new(
        poly: &'a PolyType,
        generated: &'a HashSet<TypeParamId>,
        non_functions: &'a HashSet<TypeParamId>,
    ) -> Self {
        let mut lower = BoundUses::new();
        let mut upper = BoundUses::new();
        for (i, premise) in poly.subtypes.iter().enumerate() {
            if premise.defines_family {
                continue;
            }
            if let Some((parameter, _)) = premise.upper.applied_parameter() {
                lower.entry(parameter.id).or_default().push((i, premise));
            }
            if let Some((parameter, _)) = premise.lower.applied_parameter() {
                upper.entry(parameter.id).or_default().push((i, premise));
            }
        }
        Self {
            generated,
            kinds: &poly.function_kinds,
            declarations: poly.params.iter().map(|p| (p.param.id, p)).collect(),
            bindings: poly
                .function_kinds
                .bindings
                .iter()
                .map(|b| (b.parameter, b))
                .collect(),
            barriers: poly.result_barriers.iter().map(|b| b.parameter).collect(),
            capabilities: &poly.capability_scheme,
            reads: BodyProjectionReads::for_type_projection(poly),
            non_functions,
            lower,
            upper,
        }
    }

    fn can_use_at_reads(
        &self,
        id: TypeParamId,
        bound: &Type,
        require_kind: bool,
        uses: usize,
    ) -> bool {
        let binding = self.bindings.get(&id).copied();
        self.can_replace_type(id)
            && self.reads.can_replace(id, binding, bound, uses)
            && (!require_kind
                || binding.is_some()
                || bound.applied_parameter().is_some_and(|(source, _)| {
                    self.non_functions.contains(&id) && self.non_functions.contains(&source.id)
                }))
    }

    fn can_replace_type(&self, id: TypeParamId) -> bool {
        self.generated.contains(&id)
            && !self.barriers.contains(&id)
            && self
                .declarations
                .get(&id)
                .is_some_and(|p| has_no_stated_bound(p))
    }

    /// A lower bound can supply the kind of a private parameter through a set
    /// of views with one binder owner. No view may impose an independent bound.
    fn private_kind_views(
        &self,
        solver: &mut Solver,
        id: TypeParamId,
        bound: &Type,
        slot: &Type,
        scope: &[(Name, Type)],
        uses: usize,
    ) -> Option<Vec<FunKindVarId>> {
        use crate::ccl::ty::FunKind;
        use crate::ccl::ty::cmp_typed_scheme_terms;

        if !self.can_replace_type(id) || self.reads.types.get(&id) != Some(&uses) {
            return None;
        }
        let binding = self.bindings.get(&id)?;
        if !binding.kind.is_quantified()
            || binding.kind.binders_of().is_some()
            || !binding.witness_scopes.is_empty()
        {
            return None;
        }
        let source = match bound.fun_kind_of() {
            Some(FunKind::Var(kind)) => kind.uid,
            _ => {
                self.bindings
                    .get(&bound.applied_parameter()?.0.id)?
                    .kind
                    .uid
            }
        };
        if let Some(views) =
            local_kind_views(self.kinds, binding, &self.reads, Some(source), |_| false)
        {
            return Some(views);
        }
        // A kind bound can compare the family's declaration on one side
        // and its value at the actual indices on the other. Replacing the
        // private kind must supply both recorded comparisons.
        let (parameter, args) = bound.applied_parameter()?;
        let (target, target_args) = slot.applied_parameter()?;
        let replacement = self.bindings.get(&parameter.id)?;
        let source = &replacement.kind;
        let owner = source.binders_owner();
        let connects_to_owner = source.uid == owner.uid
            || self
                .kinds
                .bounds
                .iter()
                .any(|b| b.identity_endpoints() == Some((source.uid, owner.uid)));
        if scope.is_empty()
            || parameter.index_names().len() != args.len()
            || !at_declared_indices(target, target_args, scope)
            || !args.iter().all(|a| {
                target_args
                    .iter()
                    .any(|b| cmp_typed_scheme_terms(&a.term, &b.term).is_eq())
            })
            || !replacement.witness_scopes.is_empty()
            || !source.telescope.iter().eq(owner.telescope.iter())
            || !connects_to_owner
        {
            return None;
        }
        // A change of names between declaration scopes is reversible only
        // when the applications cover the same typed indices in order.
        let renaming = || {
            if !family_covers_scope(parameter, args, scope)
                || !args
                    .iter()
                    .zip(target_args)
                    .all(|(a, b)| cmp_typed_scheme_terms(&a.term, &b.term).is_eq())
            {
                return None;
            }
            let correspondence = parameter
                .index_names()
                .iter()
                .zip(target.index_names())
                .fold(Subst::id(), |frame, (from, to)| {
                    frame.extended_rename(from.clone(), to.clone())
                });
            let reciprocal = correspondence.invert().filter(|_| {
                source
                    .telescope
                    .iter()
                    .map(|name| correspondence.renamed(name).unwrap_or(name))
                    .eq(binding.kind.telescope.iter())
            })?;
            Some((correspondence, reciprocal))
        };
        let renaming = renaming();
        let applied = Subst::family_arguments(parameter.index_names(), args);
        let supplied = |edge: &FunctionKindBound| {
            let FunKind::Var(other) = &edge.other else {
                return false;
            };
            let (lower, upper) = if edge.lower {
                (other.uid, edge.owner.uid)
            } else {
                (edge.owner.uid, other.uid)
            };
            if upper == binding.kind.uid && [source.uid, owner.uid].contains(&lower) {
                if let Some((correspondence, reciprocal)) = &renaming {
                    let expected = if edge.lower {
                        correspondence
                    } else {
                        reciprocal
                    };
                    if edge.frame.cmp_for_scheme(expected).is_eq() {
                        return true;
                    }
                }
                return if edge.lower {
                    edge.frame.cmp_for_scheme(&applied).is_eq()
                } else {
                    edge.frame.is_id()
                };
            }
            let mut replayed = edge.clone();
            if edge.owner.uid == binding.kind.uid && edge.frame.is_id() {
                replayed.owner = Rc::clone(owner);
            } else if other.uid == binding.kind.uid && edge.frame.is_term_substitution() {
                // The edge reads the family in its own scope. Keep that
                // frame around the source application, including any lets.
                replayed.other = FunKind::Var(Rc::clone(owner));
                replayed.frame = Subst::then(
                    solver,
                    &applied,
                    &edge.frame.clone().copying(crate::ccl::Ids::Kept),
                );
            } else {
                return false;
            }
            self.kinds.bounds.contains(&replayed)
        };
        local_kind_views(self.kinds, binding, &self.reads, Some(owner.uid), supplied)
    }

    fn stated_member_bound(&self, id: TypeParamId) -> Option<&Type> {
        let declared = self.declarations.get(&id)?;
        let crate::ccl::ty::TypeKind::SubtypesOf(bound) = &declared.kind else {
            return None;
        };
        (declared.bound_at.is_some()
            && declared.lower.is_empty()
            && declared.upper.is_empty()
            && !self.barriers.contains(&id)
            && self
                .reads
                .can_replace(id, self.bindings.get(&id).copied(), bound, 1))
        .then_some(bound)
    }
}

/// The read of a slot's kind can be replaced when its entire witness
/// namespace is private to that slot and the retained comparisons supply
/// every kind bound. A fresh hole can supply a namespace with no external
/// bound and with the same scope at each view.
fn local_kind_views(
    kinds: &FunctionKindScheme,
    binding: &TypeParameterBinding,
    reads: &BodyProjectionReads,
    source: Option<FunKindVarId>,
    mut supplied: impl FnMut(&FunctionKindBound) -> bool,
) -> Option<Vec<FunKindVarId>> {
    use crate::ccl::ty::FunKind;

    if !binding.kind.is_quantified() {
        return None;
    }
    let owner = binding.kind.binders_owner().uid;
    let belongs = |k: &Rc<FunKindVar>| k.binders_owner().uid == owner;
    let mut views = Vec::new();
    for kind in kinds.parameters.iter().filter(|kind| belongs(kind)) {
        if Some(kind.uid) == source
            || (source.is_none() && !kind.telescope.iter().eq(binding.kind.telescope.iter()))
            || kind.has_quantified_names()
            || kind.quantified_pin() != KindPin::Unpinned
        {
            return None;
        }
        views.push(kind.uid);
    }
    // Each view has a declaration. The parameter's binding reads its owner.
    let mut local_reads = views.len() + 1;
    for bound in &kinds.bounds {
        let owner_inside = belongs(&bound.owner);
        let other_inside = matches!(&bound.other, FunKind::Var(other) if belongs(other));
        if !owner_inside && !other_inside {
            continue;
        }
        let from_source = bound.identity_endpoints().is_some_and(|(lower, upper)| {
            views.contains(&upper) && (Some(lower) == source || views.contains(&lower))
        });
        if !from_source && !supplied(bound) {
            return None;
        }
        local_reads += usize::from(owner_inside) + usize::from(other_inside);
    }
    let reads = reads.kinds.get(&owner).copied().unwrap_or(0)
        + reads.replayed_kind_reads.get(&owner).copied().unwrap_or(0);
    (reads == local_reads && views.contains(&owner)).then_some(views)
}

struct BoundWitness {
    param: TypeParamId,
    premise: usize,
    ty: Type,
    kind_views: Vec<FunKindVarId>,
}

fn has_no_stated_bound(p: &crate::ccl::ty::PolyParam) -> bool {
    p.lower.is_empty()
        && p.upper.is_empty()
        && p.kind.family_bound().is_none()
        && !matches!(p.kind, crate::ccl::ty::TypeKind::SubtypesOf(_))
}

/// Narrowing a generated family changes its declaration. A separate kind,
/// result barrier or trait member would still refer to the original family.
fn independent_parameter(
    poly: &PolyType,
    generated: &HashSet<TypeParamId>,
    declaration: &crate::ccl::ty::PolyParam,
) -> bool {
    let id = declaration.param.id;
    generated.contains(&id)
        && has_no_stated_bound(declaration)
        && !poly.is_member(&declaration.param)
        && !poly
            .function_kinds
            .bindings
            .iter()
            .any(|b| b.parameter == id)
        && !poly.result_barriers.iter().any(|b| b.parameter == id)
}

#[derive(Default)]
struct BoundSubstitutions {
    removed: HashSet<TypeParamId>,
    premises: HashSet<usize>,
    kinds: HashSet<FunKindVarId>,
    capabilities: HashSet<CapabilityVarId>,
    capability_premises: HashSet<usize>,
    replacements: HashMap<TypeParamId, Type>,
    members: HashMap<TypeParamId, Rc<TypeParam>>,
    terms: crate::ccl::ccl_utils::PredMemo,
}

// A member still has a declaration. Update every reference to the same
// declaration. An eliminated parameter instead denotes its witness.
impl HeldRewriter for BoundSubstitutions {
    fn type_parameter(&mut self, param: &mut Rc<TypeParam>) -> bool {
        let Some(member) = self.members.get(&param.id) else {
            return false;
        };
        *param = Rc::clone(member);
        true
    }

    fn replace_type(&mut self, ty: &Type) -> Option<Type> {
        let Type::Param(p) = ty else { return None };
        self.replacements.get(&p.id).cloned()
    }

    fn held_term(&mut self, term: &mut dyn crate::ccl::ty::TermHolder) -> bool {
        let memo = self.terms.clone();
        super::held::rewrite_held_term(&memo, term, |term| term.rewrite_held(self))
    }
}

impl BoundSubstitutions {
    /// Follow the new use introduced by each replacement before rebuilding the read index.
    fn follow(
        &mut self,
        proof: &BoundProjection<'_>,
        mut ty: Type,
        mut find: impl FnMut(&Type) -> Option<BoundWitness>,
    ) -> Option<Type> {
        let before = self.removed.len();
        while let Some(witness) = find(&ty) {
            if !self.take(proof, witness.param, witness.premise) {
                break;
            }
            self.kinds.extend(witness.kind_views);
            ty = witness.ty;
        }
        (self.removed.len() != before).then_some(ty)
    }

    fn take(
        &mut self,
        proof: &BoundProjection<'_>,
        parameter: TypeParamId,
        premise: usize,
    ) -> bool {
        if self.removed.contains(&parameter) || !self.premises.insert(premise) {
            return false;
        }
        self.removed.insert(parameter);
        self.drop_kind(proof, parameter);
        true
    }

    fn drop_kind(&mut self, proof: &BoundProjection<'_>, parameter: TypeParamId) {
        if let Some(binding) = proof.bindings.get(&parameter) {
            self.kinds.insert(binding.kind.uid);
        }
    }

    fn discharge_declared_bound(&mut self, (bound, premises): (&ProjectedAssocBound, Vec<usize>)) {
        self.removed.extend(&bound.parameters);
        self.kinds.extend(&bound.kinds);
        self.capabilities
            .extend(bound.capabilities.parameters.iter().map(|c| c.uid));
        self.capability_premises.extend(premises);
    }

    fn finish(mut self, poly: &mut PolyType) {
        fn remove_positions<T>(items: &mut Vec<T>, removed: &HashSet<usize>) {
            if !removed.is_empty() {
                let mut position = 0;
                items.retain(|_| {
                    let keep = !removed.contains(&position);
                    position += 1;
                    keep
                });
            }
        }
        remove_positions(&mut poly.subtypes, &self.premises);
        poly.params.retain(|p| !self.removed.contains(&p.param.id));
        discard_projected_kinds(&mut poly.function_kinds, &self.kinds, |id| {
            self.removed.contains(&id) || self.members.contains_key(&id)
        });
        if !self.capabilities.is_empty() {
            poly.capability_scheme
                .parameters
                .retain(|c| !self.capabilities.contains(&c.uid));
            remove_positions(
                &mut poly.capability_scheme.premises,
                &self.capability_premises,
            );
        }
        if !self.members.is_empty() || !self.replacements.is_empty() {
            poly.rewrite_held(&mut self);
        }
    }
}

/// The comparison of a collection value's plain data view to a function.
/// Borrow the checked comparison so all uses agree on the source and its scope.
struct DataBound<'a> {
    scope: &'a SubtypeContext,
    collection: &'a Rc<HeldTerm>,
    name: &'a Name,
    binder: &'a crate::ccl::FunBinder,
    domain: &'a Type,
    codomain: &'a Type,
}

impl DataBound<'_> {
    /// Neither an omitted domain nor the collection's own keys constrain its shape.
    fn accepts_own_keys(&self) -> bool {
        matches!(self.domain, Type::Hole) || keys_of(self.domain, self.collection)
    }
}

fn projected_data_bound(relation: &SubtypeRequirement) -> Option<DataBound<'_>> {
    use crate::ccl::ty::{FunKind, cmp_type_for_term};

    let scope = relation.context.as_deref()?;
    let Type::Fun {
        fun_kind: FunKind::Data(None),
        binder,
        domain,
        codomain,
        capabilities,
    } = &relation.upper
    else {
        return None;
    };
    if relation.defines_family
        || scope.guard.is_some()
        || !scope.lexical.is_empty()
        || !scope.upper.is_id()
        || scope.lower.binders().next().is_some()
        || !capabilities.known_set().is_some_and(|set| set.is_empty())
    {
        return None;
    }
    let collection = scope.lower.top_elimination_term()?;
    let name = bound_variable(collection, &scope.binders)?;
    cmp_type_for_term(&relation.lower, &collection.ty)
        .is_eq()
        .then_some(DataBound {
            scope,
            collection,
            name,
            binder,
            domain,
            codomain,
        })
}

/// A trait guarantees the data shape only where its own quantifiers hold.
/// A requirement over an extra, possibly empty domain cannot supply it.
fn data_requirement<'a>(
    poly: &'a PolyType,
    ty: &Type,
    scope: &[(Name, Type)],
) -> Option<&'a TraitRequirement> {
    use crate::ccl::ty::cmp_type_for_term;

    poly.requires.iter().map(Rc::as_ref).find(|requirement| {
        requirement.assoc.iter().any(|(member, demand)| {
            cmp_type_for_term(demand, ty).is_eq()
                && requirement.trait_.assoc_bound(member).is_some_and(|bound| {
                    bound
                        .fun_kind()
                        .is_some_and(|kind| kind.resolved().is_data())
                })
        }) && requirement
            .binders
            .iter()
            .all(|(name, ty)| binds(scope, name, ty))
    })
}

/// The plain view of a packed collection reads its witnesses through the
/// collection value. When the domain uses that collection's own keys and the
/// result bound reads no witnesses, its data shape can supply the same bound
/// before projection. The actual witnesses still determine its key.
fn fold_unboxed_result_bounds(poly: &mut PolyType) -> bool {
    use crate::ccl::ty::{FunKind, cmp_type_for_term};

    #[expect(clippy::mutable_key_type, reason = "scheme type identity is detached")]
    let mut data_shapes = HashMap::<&Type, Vec<usize>>::new();
    for (i, r) in poly.subtypes.iter().enumerate() {
        if r.pointwise_binders().is_some()
            && matches!(&r.upper, Type::Fun { fun_kind: FunKind::Var(k), domain, codomain, capabilities, .. }
                if k.is_hole() && matches!(&**domain, Type::Hole) && matches!(&**codomain, Type::Hole)
                    && capabilities.known_set().is_some_and(|set| set.is_empty()))
        {
            data_shapes.entry(&r.lower).or_default().push(i);
        }
    }
    if data_shapes.is_empty() && poly.requires.iter().all(|r| r.assoc.is_empty()) {
        return false;
    }
    let mut names = HeldNames::default();
    let mut redundant = HashSet::new();
    let mut replacements = HashMap::new();
    for (i, projected) in poly.subtypes.iter().enumerate() {
        let Some(data) = projected_data_bound(projected) else {
            continue;
        };
        let Some(((value, _), binders)) = data.scope.binders.split_last() else {
            continue;
        };
        let codomain = data.codomain;
        if value != data.name
            || names.in_type(&projected.lower, EVERY_READ).contains(value)
            || !data.accepts_own_keys()
            || !(matches!(codomain, Type::Hole) || closed_witness(codomain))
            || codomain.holds_type(&|ty| matches!(ty, Type::BoundedHole(_)))
        {
            continue;
        }
        if matches!(codomain, Type::Hole)
            && data_requirement(poly, &projected.lower, &data.scope.binders).is_some()
        {
            redundant.insert(i);
            continue;
        }
        let Some(choices) = data_shapes.get(&projected.lower) else {
            continue;
        };
        for &shape in choices {
            let shape_bound = &poly.subtypes[shape];
            let shape_scope = shape_bound
                .context
                .as_ref()
                .map_or(&[][..], |scope| scope.binders.as_slice());
            let Type::Fun {
                binder: shape_binder,
                ..
            } = &shape_bound.upper
            else {
                unreachable!("indexed an arbitrary data shape");
            };
            if cmp_type_for_term(&shape_bound.lower, &projected.lower).is_ne()
                || !same_binders(shape_scope, binders)
                || shape_binder.parameter_count() != data.binder.parameter_count()
            {
                continue;
            }
            let mut combined = shape_bound.clone();
            let Type::Fun {
                codomain: target, ..
            } = &mut combined.upper
            else {
                unreachable!("indexed an arbitrary data shape");
            };
            **target = codomain.clone();
            combined.origins = (
                projected.origins.0.or(shape_bound.origins.0),
                projected.origins.1.or(shape_bound.origins.1),
            );
            redundant.insert(shape);
            replacements.insert(i, combined);
            break;
        }
    }
    if replacements.is_empty() && redundant.is_empty() {
        return false;
    }
    let mut i = 0;
    poly.subtypes.retain_mut(|r| {
        let position = i;
        i += 1;
        if let Some(replacement) = replacements.remove(&position) {
            *r = replacement;
        }
        !redundant.contains(&position)
    });
    true
}

/// The projected data view compares lookup results at the keys of the source.
fn collection_result_bounds(
    solver: &mut Solver,
    poly: &PolyType,
) -> Vec<(usize, SubtypeRequirement, bool)> {
    use crate::ccl::ty::{FamilyApp, cmp_type_for_term};

    poly.subtypes
        .iter()
        .enumerate()
        .filter_map(|(position, relation)| {
            let DataBound {
                scope,
                collection,
                binder,
                domain,
                codomain,
                ..
            } = projected_data_bound(relation)?;
            let (parameter, _) = codomain.applied_parameter()?;
            let mut extra = parameter
                .index_names()
                .iter()
                .zip(parameter.index_domains())
                .filter(|(key, _)| !scope.binders.iter().any(|(name, _)| name == *key));
            let (key, key_domain) = extra.next()?;
            let own_keys = cmp_type_for_term(domain, key_domain).is_eq();
            if !keys_of(key_domain, collection)
                || extra.next().is_some()
                || !(matches!(domain, Type::Hole) || own_keys)
            {
                return None;
            }
            // A pointwise result comparison leaves the data shape to its own premise.
            data_requirement(poly, &relation.lower, &scope.binders)?;
            let _frame = crate::ccl::provenance::enter(
                collection.node_id(),
                "infer.project_collection_result",
                crate::ccl::provenance::Nature::Machinery,
            );
            let argument =
                HeldTerm::new(crate::ccl::Expr::var(key.clone()).with_ty(key_domain.clone()));
            let result =
                crate::ccl::subst::discharge_at_binder_in(solver, binder, &argument, codomain);
            let lookup = Type::FamilyApp(FamilyApp::collection_lookup(
                Rc::clone(collection),
                argument,
            ));
            let mut projected = SubtypeRequirement::new(lookup, result).at(relation.origins);
            let mut binders = scope.binders.clone();
            binders.push((key.clone(), key_domain.clone()));
            projected.context = Some(Box::new(SubtypeContext {
                binders,
                lower: Subst::id(),
                ..scope.clone()
            }));
            Some((position, projected, own_keys))
        })
        .collect()
}

/// Transfer a bound, remove an unused parameter or name an associated member.
fn project_bounds(
    solver: &mut Solver,
    definition: &Telescope,
    generated: &HashSet<TypeParamId>,
    non_functions: &HashSet<TypeParamId>,
    declared: &DeclaredAssocBounds,
    poly: &mut PolyType,
) -> bool {
    use crate::ccl::Ids;
    use crate::ccl::subst::{close_at_binder, named_binder, open_at_binder_in};
    use crate::ccl::ty::{FunKind, TypeLet};

    if poly.subtypes.is_empty() && poly.requires.iter().all(|r| r.assoc.is_empty()) {
        return project_function_holes(poly, generated);
    }
    let candidate = |ty: &Type| {
        TypeLet::peel(ty)
            .1
            .applied_parameter()
            .is_some_and(|(p, _)| generated.contains(&p.id))
    };
    let ordinary_trait = |r: &TraitRequirement| !r.trait_.is_std(super::traits::StdTrait::Join);
    let ordinary_association = |r: &TraitRequirement| r.binders.is_empty() && ordinary_trait(r);
    let mut positions = HashMap::new();
    Side::Pos.walk_scheme_positions(solver, &poly.body, &mut |ty, side| {
        if let Type::Param(p) = ty {
            positions.insert(p.id, side);
        }
    });
    let collection_results = collection_result_bounds(solver, poly);
    if collection_results.iter().any(|(_, _, own_keys)| *own_keys) {
        for (position, bound, own_keys) in collection_results {
            if own_keys {
                poly.subtypes[position] = bound;
            }
        }
        return true;
    }
    let mut proof = BoundProjection::new(poly, generated, non_functions);
    for (position, bound, _) in &collection_results {
        let (parameter, _) = bound
            .upper
            .applied_parameter()
            .expect("a family's pointwise bound");
        proof
            .lower
            .entry(parameter.id)
            .or_default()
            .push((*position, bound));
    }
    let mut substitutions = BoundSubstitutions::default();
    let project_use = |substitutions: &mut BoundSubstitutions,
                       solver: &mut Solver,
                       root: Type,
                       side,
                       in_scope: &dyn Fn(&Name) -> bool,
                       require_kind| {
        substitutions.follow(&proof, root, |ty| {
            bound_at_use(
                solver,
                &proof,
                definition,
                ty,
                side,
                in_scope,
                BoundRead {
                    require_kind,
                    uses: 2,
                },
            )
        })
    };
    let result = match &poly.body {
        Type::Fun {
            fun_kind: FunKind::Compute,
            binder,
            domain,
            codomain,
            ..
        } if candidate(codomain) => {
            let opened =
                open_at_binder_in(solver, &named_binder(binder), domain, codomain, Ids::Fresh);
            project_use(
                &mut substitutions,
                solver,
                opened,
                Side::Pos,
                &|name| binder.binds(name),
                true,
            )
            .map(|result| close_at_binder(solver, binder, &result, Ids::Fresh))
        }
        _ => None,
    };
    for premise in poly.subtypes.iter().filter(|r| !r.defines_family) {
        // A family used only at one end of a comparison can take the opposite
        // endpoint at each of its indices. This is the same coverage proof as
        // projecting an extremal bound into the result.
        for (ty, side) in [(&premise.upper, Side::Pos), (&premise.lower, Side::Neg)] {
            let Type::FamilyApp(app) = ty else {
                continue;
            };
            if proof.reads.types.get(&app.param.id) != Some(&1) {
                continue;
            }
            let in_scope = |name: &Name| {
                premise
                    .context
                    .as_ref()
                    .is_some_and(|scope| scope.binders.iter().any(|(n, _)| n == name))
            };
            if let Some(witness) = bound_at_use(
                solver,
                &proof,
                definition,
                ty,
                side,
                &in_scope,
                BoundRead {
                    require_kind: false,
                    uses: 1,
                },
            ) && substitutions.take(&proof, witness.param, witness.premise)
            {
                substitutions.kinds.extend(witness.kind_views);
            }
        }
    }
    let mut operands = Vec::new();
    let mut associations = Vec::new();
    let mut names = HeldNames::default();
    for (i, r) in poly.requires.iter().enumerate() {
        let in_scope = |name: &Name| r.binders.iter().any(|(bound, _)| bound == name);
        // A Join replays each alternative as a separate lower bound.
        let inputs = r.join_alternatives().unwrap_or(&r.args);
        for (j, arg) in inputs.iter().enumerate().filter(|(_, arg)| candidate(arg)) {
            let matching_domains: Vec<_> = r
                .binders
                .iter()
                .enumerate()
                .filter_map(|(position, (_, domain))| {
                    crate::ccl::ty::cmp_type_for_term(domain, arg)
                        .is_eq()
                        .then_some(position)
                })
                .collect();
            if matching_domains.is_empty() {
                if let Some(ty) = project_use(
                    &mut substitutions,
                    solver,
                    arg.clone(),
                    Side::Pos,
                    &in_scope,
                    false,
                ) {
                    operands.push((i, j, matching_domains, ty));
                }
                continue;
            }
            let mut used = names.in_trait_operands(r, POSSIBLE_READS);
            for (_, ty) in &r.binders {
                used.extend(names.in_type(ty, POSSIBLE_READS));
            }
            // The type of an unused quantified value can take the same lower
            // witness as the obligation's operand. The quantifier still binds
            // the values of that type even when the type is empty.
            if matching_domains
                .iter()
                .all(|&position| !used.contains(&r.binders[position].0))
                && let Some(witness) = bound_at_use(
                    solver,
                    &proof,
                    definition,
                    arg,
                    Side::Pos,
                    &in_scope,
                    BoundRead {
                        require_kind: false,
                        uses: 2 + matching_domains.len(),
                    },
                )
                && substitutions.take(&proof, witness.param, witness.premise)
            {
                substitutions.kinds.extend(witness.kind_views);
                operands.push((i, j, matching_domains, witness.ty));
            }
        }
        if !ordinary_trait(r) {
            continue;
        }
        for (j, (name, ty)) in r.assoc.iter().enumerate() {
            if r.binders.is_empty()
                && r.terms.is_empty()
                && r.written_at().is_some()
                && r.obligation_source.is_none()
                && r.output_refinement.is_none()
                && let Type::Param(parameter) = ty
                && let Some(bound) = proof.stated_member_bound(parameter.id)
                && bound_in_scope(bound, definition, &in_scope)
            {
                substitutions.removed.insert(parameter.id);
                substitutions.drop_kind(&proof, parameter.id);
                associations.push((i, j, Some(bound.clone())));
            } else if r
                .output_refinement
                .as_ref()
                .is_none_or(|output| &output.assoc != name)
                && let Some(bound) = private_declared_bound(declared, r, name, ty, &proof)
            {
                substitutions.discharge_declared_bound(bound);
                associations.push((i, j, None));
            } else if candidate(ty)
                && let Some(ty) = project_use(
                    &mut substitutions,
                    solver,
                    ty.clone(),
                    Side::Neg,
                    &in_scope,
                    false,
                )
            {
                associations.push((i, j, Some(ty)));
            }
        }
    }

    let selects =
        |p: &TypeParam, side| generated.contains(&p.id) && positions.get(&p.id) == Some(&side);
    for relation in &poly.subtypes {
        if relation.context.is_some() || relation.defines_family {
            continue;
        }
        let (root, parameter, side) = match (&relation.lower, &relation.upper) {
            (root @ Type::Param(p), _) if selects(p, Side::Neg) => (root, p, Side::Neg),
            (_, root @ Type::Param(p)) if selects(p, Side::Pos) => (root, p, Side::Pos),
            _ => continue,
        };
        if let Some(replacement) = project_use(
            &mut substitutions,
            solver,
            root.clone(),
            side,
            &|_| false,
            true,
        ) {
            substitutions.replacements.insert(parameter.id, replacement);
        }
    }

    for r in poly.requires.iter().filter(|r| ordinary_association(r)) {
        if !r.terms.is_empty() || r.output_refinement.is_some() {
            continue;
        }
        for (member, ty) in &r.assoc {
            let Type::Param(p) = ty else { continue };
            if p.spelling.contains("::") {
                continue;
            }
            let result = positions.get(&p.id) == Some(&Side::Pos);
            let uppers = proof.upper.get(&p.id).map_or(&[][..], Vec::as_slice);
            // If the member is the sole producer of the parameter, every
            // remaining read may use it even after one upper demand leaves.
            if !result && (uppers.len() < 2 || uppers.iter().any(|(_, r)| r.context.is_some())) {
                continue;
            }
            let proven = uppers
                .iter()
                .filter(|(_, premise)| premise.context.is_none())
                .find_map(|&(i, premise)| {
                    let private =
                        private_declared_bound(declared, r, member, &premise.upper, &proof);
                    (private.is_some()
                        || trait_bound_proves(solver, &r.trait_, member, &premise.upper))
                    .then_some((i, private))
                });
            let uses = if result {
                2 + usize::from(proven.is_some())
            } else {
                uppers.len() + 1
            };
            // Replaying the declaration supplies the same kind imposed by
            // its proven upper bound on the associated type.
            let kind_source = proven
                .as_ref()
                .map_or(ty, |(index, _)| &poly.subtypes[*index].upper);
            if !proof.can_use_at_reads(p.id, kind_source, false, uses)
                || !matches!(
                    proof.declarations[&p.id].kind,
                    crate::ccl::ty::TypeKind::Type
                )
                || !p.index_names().is_empty()
            {
                continue;
            }
            if let Some((i, private)) = proven {
                substitutions.premises.insert(i);
                if let Some(bound) = private {
                    substitutions.discharge_declared_bound(bound);
                }
            }
            if result {
                let mut named = (**p).clone();
                named.spelling = format!("_::{member}").into();
                substitutions.members.insert(p.id, Rc::new(named));
                substitutions.drop_kind(&proof, p.id);
            }
        }
    }
    if substitutions.removed.is_empty()
        && substitutions.members.is_empty()
        && substitutions.premises.is_empty()
        && associations.is_empty()
    {
        // No substitution invalidated the occurrence counts. A slot left
        // unconstrained after bound transfer can now become an annotation hole.
        return project_slots(poly, generated, proof.reads);
    }
    if let Some(result) = result {
        let Type::Fun { codomain, .. } = &mut poly.body else {
            unreachable!()
        };
        **codomain = result;
    }
    for (i, j, matching_domains, ty) in operands {
        let requirement = Rc::make_mut(&mut poly.requires[i]);
        for position in matching_domains {
            requirement.binders[position].1 = ty.clone();
        }
        if ordinary_trait(requirement) {
            requirement.args[j] = ty;
        } else {
            let [Type::Tuple(alternatives)] = requirement.args.as_mut_slice() else {
                unreachable!("a join has one tuple operand");
            };
            alternatives[j] = ty;
        }
    }
    for (i, j, ty) in associations.into_iter().rev() {
        let assoc = &mut Rc::make_mut(&mut poly.requires[i]).assoc;
        if let Some(ty) = ty {
            assoc[j].1 = ty;
        } else {
            assoc.remove(j);
        }
    }
    substitutions.finish(poly);
    true
}

struct BoundRead {
    /// Project a checked kind, or forward between two parameters proved
    /// non-function. Structural bounds still need the checked kind.
    require_kind: bool,
    uses: usize,
}

/// Instantiate a pointwise comparison only at arguments that supply its
/// lexical definitions.
fn family_arguments_under<'a, 'd>(
    solver: &mut Solver,
    names: impl Iterator<Item = &'a Name> + Clone,
    args: &'a [crate::ccl::ty::FamilyArg],
    lexical: &[TypeLetExit],
    definitions: impl Iterator<Item = (&'d Name, &'d Rc<HeldTerm>, u32)> + Clone,
) -> Option<Subst> {
    let arguments = crate::ccl::subst::binder_arguments(
        names.clone().zip(args).map(|(name, arg)| (name, &arg.term)),
    )
    .copying(crate::ccl::Ids::Fresh);
    for (name, definition) in lexical {
        let arg = names
            .clone()
            .zip(args)
            .find_map(|(binder, arg)| (binder == name).then_some(arg))?;
        let expected = HeldTerm::derived(arguments.apply_expr_in(solver, definition), definition);
        if !crate::ccl::ty::held_eq_reading(&arg.term, &expected, definitions.clone()) {
            return None;
        }
    }
    Some(arguments)
}

/// Read an extremal bound at the use's arguments. A trait operand supplies a
/// lower bound on replay. An associated position receives the instance's type.
fn bound_at_use(
    solver: &mut Solver,
    proof: &BoundProjection<'_>,
    definition: &Telescope,
    ty: &Type,
    side: Side,
    in_scope: &dyn Fn(&Name) -> bool,
    read: BoundRead,
) -> Option<BoundWitness> {
    use crate::ccl::Ids;
    use crate::ccl::ty::TypeLet;

    let (lets, body) = TypeLet::peel(ty);
    let (parameter, args) = body.applied_parameter()?;
    let id = parameter.id;
    let at = match side {
        Side::Pos => &proof.lower,
        Side::Neg => &proof.upper,
        Side::Both => return None,
    };
    let &(position, premise) = at.get(&id)?.last()?;
    let (bound, slot) = if side == Side::Pos {
        (&premise.lower, &premise.upper)
    } else {
        (&premise.upper, &premise.lower)
    };
    let scope = premise
        .context
        .as_deref()
        .map_or(&[][..], |c| c.binders.as_slice());
    let can_use = proof.can_use_at_reads(id, bound, read.require_kind, read.uses);
    if read.uses == 1
        && can_use
        && independently_checked(bound)
        && premise.context.as_ref().is_none_or(|scope| {
            scope.lower.is_id() && scope.upper.is_id() && scope.lexical.is_empty()
        })
    {
        // The bound is the family's only use. A closed witness can define
        // it at every index without requiring the comparison to cover them all.
        return Some(BoundWitness {
            param: id,
            premise: position,
            ty: bound.clone(),
            kind_views: Vec::new(),
        });
    }
    let kind_views = if can_use {
        Vec::new()
    } else {
        if side != Side::Pos
            || premise.context.as_ref().is_some_and(|scope| {
                scope.guard.is_some() || !scope.lower.is_id() || !scope.upper.is_id()
            })
        {
            return None;
        }
        proof.private_kind_views(solver, id, bound, slot, scope, read.uses)?
    };
    let (_, indices) = slot.applied_parameter()?;
    if premise.context.as_ref().is_some_and(|scope| {
        let (bound, slot) = if side == Side::Pos {
            (&scope.lower, &scope.upper)
        } else {
            (&scope.upper, &scope.lower)
        };
        scope.guard.is_some() || !slot.is_id() || !bound.is_term_substitution()
    }) || indices.len() != scope.len()
        || !at_declared_indices(parameter, indices, scope)
    {
        return None;
    }
    let producer = premise.context.as_ref().map_or_else(
        || bound.clone(),
        |scope| {
            let frame = if side == Side::Pos {
                &scope.lower
            } else {
                &scope.upper
            };
            frame
                .acting_on_type(bound)
                .copying(Ids::Fresh)
                .apply_type_in(solver, bound)
        },
    );
    let lexical = premise
        .context
        .as_ref()
        .map_or(&[][..], |scope| scope.lexical.as_slice());
    let arguments = family_arguments_under(
        solver,
        parameter.index_names().iter(),
        args,
        lexical,
        lets.iter().map(|l| (&l.name, &l.definition, 0)),
    )?;
    let next = arguments.apply_type_in(solver, &producer);
    let next = TypeLet::rewrap(&lets, next);
    bound_in_scope(&next, definition, in_scope).then_some(BoundWitness {
        param: id,
        premise: position,
        ty: next,
        kind_views,
    })
}

fn bound_in_scope(ty: &Type, definition: &Telescope, in_scope: &dyn Fn(&Name) -> bool) -> bool {
    !crate::ccl::ty::has_free_witness_ref(ty, &[])
        && crate::ccl::subst::type_free_vars(ty)
            .iter()
            .all(|name| definition.contains(name) || in_scope(name))
}

/// Use a pointwise family equality where the actual arguments satisfy its let definitions.
fn project_lexical_family_equalities(
    solver: &mut Solver,
    generated: &HashSet<TypeParamId>,
    graph: &SubtypeGraph,
    poly: &mut PolyType,
) -> bool {
    use super::held::HeldTypeScope;
    use crate::ccl::Ids;

    struct Equality<'a> {
        premises: Vec<usize>,
        scope: &'a ComparisonScope,
        value: &'a ScopedEndpoint,
        family: &'a Type,
    }

    struct ProjectEqualFamilies<'a, 's> {
        solver: &'s mut Solver,
        equalities: HashMap<TypeParamId, Vec<Equality<'a>>>,
        scope: HeldTypeScope,
        memo: crate::ccl::ccl_utils::PredMemo<Vec<(Name, *const HeldTerm, u32)>>,
    }

    impl HeldRewriter for ProjectEqualFamilies<'_, '_> {
        fn type_scope(&mut self) -> Option<&mut HeldTypeScope> {
            Some(&mut self.scope)
        }

        fn finish_type(&mut self, ty: &mut Type) -> bool {
            let Some((parameter, args)) = ty.applied_parameter() else {
                return false;
            };
            let Some(proofs) = self.equalities.get(&parameter.id) else {
                return false;
            };
            // The same family can have different equations at different arguments.
            // Leave incompatible answers to the solver, regardless of premise order.
            let mut replacement = None;
            for proof in proofs {
                let Some(arguments) = family_arguments_under(
                    self.solver,
                    proof.scope.binders.iter().map(|(name, _)| name),
                    args,
                    &proof.scope.lexical,
                    self.scope.reads(),
                ) else {
                    continue;
                };
                let value = proof
                    .value
                    .frame
                    .acting_on_type(&proof.value.ty)
                    .copying(Ids::Fresh)
                    .apply_type_in(self.solver, &proof.value.ty);
                let answer = arguments.apply_type_in(self.solver, &value);
                if replacement.as_ref().is_some_and(|ty| ty != &answer)
                    || crate::ccl::ty::has_free_witness_ref(&answer, &[])
                {
                    return false;
                }
                replacement = Some(answer);
            }
            let Some(answer) = replacement else {
                return false;
            };
            *ty = answer;
            true
        }

        fn held_term(&mut self, held: &mut dyn crate::ccl::ty::TermHolder) -> bool {
            let scope = self
                .scope
                .reads()
                .map(|(name, term, by)| (name.clone(), Rc::as_ptr(term), by))
                .collect();
            let memo = self.memo.clone();
            super::held::rewrite_held_term_in(&memo, &scope, held, |term| term.rewrite_held(self))
        }
    }

    if graph.scopes.iter().all(|scope| scope.lexical.is_empty()) {
        return false;
    }
    let bindings: HashMap<_, _> = poly
        .function_kinds
        .bindings
        .iter()
        .map(|binding| (binding.parameter, binding))
        .collect();
    let barriers: HashSet<_> = poly.result_barriers.iter().map(|b| b.parameter).collect();
    let positions = parameter_order(&poly.params);
    let mut dependencies = vec![Vec::new(); poly.params.len()];
    let mut families = HashMap::new();
    // The graph already accounts for bounds valid in a smaller scope, transitive
    // comparisons and equalities implied by a single bound. Only the uses of the
    // equality depend on whether the arguments supply this scope's definitions.
    for (index, scope) in graph.scopes.iter().enumerate() {
        if scope.lexical.is_empty() {
            continue;
        }
        for class in graph.equality_components(index) {
            let endpoints = || class.iter().map(|&v| &graph.vertices[v]);
            let Some(value) =
                endpoints().find(|v| v.ty.has_no_fun_kind() && v.frame.is_term_substitution())
            else {
                continue;
            };
            for family in endpoints() {
                let Some((parameter, indices)) = family.ty.applied_parameter() else {
                    continue;
                };
                let id = parameter.id;
                let Some(&position) = positions.get(&id) else {
                    continue;
                };
                let binding = bindings.get(&id);
                if !generated.contains(&id)
                    || !family.frame.is_id()
                    || barriers.contains(&id)
                    || poly.is_member(parameter)
                    || !has_no_stated_bound(&poly.params[position])
                    || binding.is_some_and(|binding| {
                        !binding.witness_scopes.is_empty()
                            || !binding.kind.is_quantified()
                            || binding.kind.quantified_pin() != KindPin::Unpinned
                            || binding.kind.has_quantified_names()
                            || binding.kind.binders_of().is_some()
                    })
                    || !scope
                        .binders
                        .iter()
                        .map(|(n, _)| n)
                        .eq(parameter.index_names())
                    || !at_declared_indices(parameter, indices, &scope.binders)
                {
                    continue;
                }
                let mut reads = ParameterReads::default();
                value.ty.walk_held(&mut reads);
                value.frame.walk_held_payloads(&mut reads);
                dependencies[position].extend(reads.seen.iter().filter_map(|p| positions.get(p)));
                families.entry(id).or_insert_with(Vec::new).push(Equality {
                    premises: Vec::new(),
                    scope,
                    value,
                    family: &family.ty,
                });
            }
        }
    }
    // Substitution at one matching argument can expose the next definition.
    // A recursive equation cannot be expanded into a finite type this way.
    for i in crate::util::cyclic_components(&dependencies)
        .into_iter()
        .flatten()
    {
        families.remove(&poly.params[i].param.id);
    }
    if families.is_empty() {
        return false;
    }
    let _frame = crate::ccl::provenance::copy_frame("infer.project_lexical_family_equalities");
    let mut rewrite = ProjectEqualFamilies {
        solver,
        equalities: families,
        scope: HeldTypeScope::default(),
        memo: Default::default(),
    };
    if !poly.body.rewrite_held(&mut rewrite) {
        return false;
    }
    // Substitution at a use and discarding the constraints are separate. Only drop a
    // family if all remaining uses are comparisons made reflexive by assigning the
    // chosen value at its declared indices. A proof through other premises keeps them.
    for (index, premise) in poly.subtypes.iter().enumerate() {
        let Some(at) = &premise.context else { continue };
        if premise.defines_family || at.guard.is_some() {
            continue;
        }
        for (family, frame, value, source) in [
            (&premise.lower, &at.lower, &premise.upper, &at.upper),
            (&premise.upper, &at.upper, &premise.lower, &at.lower),
        ] {
            if !frame.is_id() {
                continue;
            }
            let Some((parameter, _)) = family.applied_parameter() else {
                continue;
            };
            let Some(proofs) = rewrite.equalities.get_mut(&parameter.id) else {
                continue;
            };
            for proof in proofs {
                if family == proof.family
                    && value == &proof.value.ty
                    && source == &proof.value.frame
                    && same_binders(&at.binders, &proof.scope.binders)
                {
                    proof.premises.push(index);
                }
            }
        }
    }
    let mut reads = BodyProjectionReads::default();
    poly.walk_held(&mut reads);
    let mut substitutions = BoundSubstitutions::default();
    for (id, proofs) in rewrite.equalities {
        let binding = bindings.get(&id).copied();
        if let Some(equality) = proofs
            .into_iter()
            .find(|proof| reads.can_replace(id, binding, &proof.value.ty, proof.premises.len()))
        {
            substitutions.premises.extend(equality.premises);
            substitutions.removed.insert(id);
            substitutions.kinds.extend(binding.map(|b| b.kind.uid));
        }
    }
    if !substitutions.removed.is_empty() {
        substitutions.finish(poly);
    }
    true
}

fn project_function_holes(poly: &mut PolyType, generated: &HashSet<TypeParamId>) -> bool {
    if poly.params.is_empty() {
        return false;
    }
    let reads = BodyProjectionReads::for_type_projection(poly);
    project_slots(poly, generated, reads)
}

/// An unconstrained function slot can use an annotation hole. Elaboration
/// puts it under the term and witness binders that its declaration had.
fn project_slots(
    poly: &mut PolyType,
    generated: &HashSet<TypeParamId>,
    reads: BodyProjectionReads,
) -> bool {
    use crate::ccl::infer_var::WitnessScope;
    use crate::ccl::ty::{
        FunBinder, FunKind, TypeKind, TypePosition, children_under_indexed_binders,
    };

    let scheme = &poly.function_kinds;
    // Only unbounded parameters can become holes. Their index types are
    // read-only while the other parameters' bounds are being rewritten.
    let mut slots = HashMap::new();
    let mut bounds = Vec::new();
    for p in &mut poly.params {
        if generated.contains(&p.param.id)
            && has_no_stated_bound(p)
            && matches!(p.kind, TypeKind::Type | TypeKind::Family { .. })
        {
            slots.insert(p.param.id, p.kind.children());
        } else {
            match &mut p.kind {
                TypeKind::SubtypesOf(bound) => bounds.push(bound.as_mut()),
                TypeKind::Family { types, indices } => bounds.extend(types.get_mut(*indices)),
                _ => {}
            }
        }
    }
    for barrier in &poly.result_barriers {
        slots.remove(&barrier.parameter);
    }
    if slots.is_empty() {
        return false;
    }
    let bindings: HashMap<_, _> = scheme.bindings.iter().map(|b| (b.parameter, b)).collect();
    let mut substitutions = BoundSubstitutions::default();
    #[derive(Default)]
    struct HoleScope<'a> {
        ambient_binders: &'a [(Name, Type)],
        indices: Vec<FunBinder>,
        definitions: Vec<Name>,
        witnesses: Vec<WitnessScope>,
    }

    impl HoleScope<'_> {
        fn names(&self) -> impl Iterator<Item = &Name> {
            self.ambient_binders
                .iter()
                .map(|(name, _)| name)
                .chain(self.indices.iter().flat_map(FunBinder::names))
                .chain(&self.definitions)
        }

        fn name(&self, argument: &Name) -> Option<&Name> {
            let Some(depth) = argument.pi_bound_index() else {
                return self.names().find(|name| *name == argument);
            };
            let binder = self.indices.iter().rev().nth(depth as usize)?;
            match argument.pi_bound_component() {
                Some(component) => binder.parameters()?.get(component as usize)?.as_ref(),
                None => binder.whole(),
            }
        }

        /// The hole must be inferred at the same term and witness binders as the slot.
        fn matches(
            &self,
            parameter: &TypeParam,
            args: &[crate::ccl::ty::FamilyArg],
            witness_scopes: &[WitnessScope],
            kind: Option<&Rc<FunKindVar>>,
        ) -> bool {
            let witness = kind.map(|kind| WitnessScope::Kind(Rc::clone(kind)));
            let expected_witnesses = self.witnesses.iter().chain(witness.iter());
            let names: HashSet<_> = self.names().collect();
            names.len() == args.len()
                && args.len() == parameter.index_names().len()
                && family_arguments(parameter, args, |i, name, domain, actual| {
                    let original = &parameter.index_names()[i];
                    self.name(name) == Some(original)
                        && (crate::ccl::ty::cmp_type_for_term(domain, actual).is_eq()
                            || crate::ccl::ty::cmp_type_for_term(
                                &crate::ccl::subst::close_at_binders(
                                    &mut super::Closed::default(),
                                    &self.indices,
                                    domain,
                                    crate::ccl::Ids::Kept,
                                ),
                                actual,
                            )
                            .is_eq())
                        && self
                            .ambient_binders
                            .iter()
                            .find(|(binder, _)| binder == original)
                            .is_none_or(|(_, ty)| {
                                crate::ccl::ty::cmp_type_for_term(domain, ty).is_eq()
                            })
                })
                .is_some()
                && parameter.index_names().iter().collect::<HashSet<_>>() == names
                && expected_witnesses.collect::<HashSet<_>>()
                    == witness_scopes.iter().collect::<HashSet<_>>()
        }
    }

    fn visit(
        ty: &mut Type,
        scope: &mut HoleScope<'_>,
        f: &mut impl FnMut(&mut Type, &mut HoleScope<'_>),
    ) {
        if matches!(ty, Type::Poly(_)) {
            return;
        }
        f(ty, scope);
        let indexed = children_under_indexed_binders(ty);
        let let_name = match ty {
            Type::Let(held) => Some(held.name.clone()),
            _ => None,
        };
        let at_let = scope.definitions.len();
        scope.definitions.extend(let_name);
        let witness = match ty {
            Type::Fun { fun_kind, .. } => WitnessScope::of_kind(fun_kind),
            _ => None,
        };
        let at_index = scope.indices.len();
        let at_witness = scope.witnesses.len();
        let mut position = 0;
        ty.walk_positions_mut(&mut |role, child| {
            if let Some((_, binders)) = indexed.iter().find(|(at, _)| *at == position) {
                scope.indices.extend(binders.iter().cloned());
            }
            // The function's own witnesses scope over its two ends, not their own ranges.
            if matches!(role, TypePosition::FunctionDomain | TypePosition::Covariant) {
                scope.witnesses.extend(witness.iter().cloned());
            }
            visit(child, scope, f);
            scope.indices.truncate(at_index);
            scope.witnesses.truncate(at_witness);
            position += 1;
        });
        scope.definitions.truncate(at_let);
    }
    let scoped_slot = |ty: &Type, scope: &HoleScope<'_>, kind: Option<&Rc<FunKindVar>>| {
        let (parameter, args) = ty.applied_parameter()?;
        let binding = bindings.get(&parameter.id).copied();
        let witnesses = binding.map_or(&[][..], |binding| binding.witness_scopes.as_slice());
        (slots.contains_key(&parameter.id) && scope.matches(parameter, args, witnesses, kind))
            .then_some((parameter.id, binding))
    };
    let private_slot = |ty: &Type, scope: &HoleScope<'_>, kind: &Rc<FunKindVar>| {
        let (_, binding) = scoped_slot(ty, scope, Some(kind))?;
        let binding = binding?;
        (reads.private_kind(&binding.kind, 2) && binding.kind.quantified_pin() == KindPin::Unpinned)
            .then_some(binding)
    };
    let mut project = |ty: &mut Type, scope: &mut HoleScope<'_>| {
        let Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            ..
        } = ty
        else {
            return;
        };
        if matches!(fun_kind, FunKind::Compute | FunKind::Data(None)) {
            let mut project = |slot: &mut Type, scope: &HoleScope<'_>| {
                let Some((parameter, binding)) = scoped_slot(slot, scope, None) else {
                    return;
                };
                if reads.types.get(&parameter) != Some(&1) {
                    return;
                }
                // A parameter with no separate kind binding already uses the
                // default kind inferred for a hole at these same binders.
                if let Some(binding) = binding {
                    let Some(views) = local_kind_views(scheme, binding, &reads, None, |_| false)
                    else {
                        return;
                    };
                    substitutions.kinds.extend(views);
                }
                substitutions.removed.insert(parameter);
                *slot = Type::Hole;
            };
            project(domain, scope);
            scope.indices.push(binder.clone());
            project(codomain, scope);
            scope.indices.pop();
            return;
        }
        let FunKind::Var(kind) = fun_kind else {
            return;
        };
        if !kind.is_quantified() || kind.quantified_pin() != KindPin::Data {
            return;
        }
        let Some(domain_binding) = private_slot(domain, scope, kind) else {
            return;
        };
        scope.indices.push(binder.clone());
        let result_binding = private_slot(codomain, scope, kind);
        scope.indices.pop();
        // The kind occurs in its declaration, on the function and in each
        // slot's scope. The result slot may also read the domain in its index.
        let result_binding = result_binding.filter(|result_binding| {
            if !reads.private_kind(kind, 4) {
                return false;
            }
            let parameters = [domain_binding.parameter, result_binding.parameter];
            let mut local = BodyProjectionReads::for_local_region();
            for ty in [&**domain, &**codomain] {
                ty.walk_held(&mut local);
            }
            for id in parameters {
                for ty in slots[&id] {
                    ty.walk_held(&mut local);
                }
            }
            reads.accounts_for_type_reads(&local, parameters, 0)
        });
        if result_binding.is_none()
            && (!reads.private_kind(kind, 3)
                || reads.types.get(&domain_binding.parameter) != Some(&1))
        {
            return;
        }
        substitutions.removed.insert(domain_binding.parameter);
        substitutions
            .kinds
            .extend([kind.uid, domain_binding.kind.uid]);
        **domain = Type::Hole;
        *fun_kind = FunKind::data_hole();
        if let Some(binding) = result_binding {
            substitutions.removed.insert(binding.parameter);
            substitutions.kinds.insert(binding.kind.uid);
            **codomain = Type::Hole;
            // Both slots now stand for a new annotation. Give its bound names
            // identities owned by this annotation.
            crate::ccl::scope::freshen_type_binders(ty, crate::ccl::Ids::Fresh);
        }
    };
    let mut walk = |root: &mut Type, scope: &mut HoleScope<'_>| visit(root, scope, &mut project);
    walk(&mut poly.body, &mut HoleScope::default());
    for bound in bounds {
        walk(bound, &mut HoleScope::default());
    }
    for r in &mut poly.subtypes {
        if r.defines_family {
            continue;
        }
        let (ambient_binders, lower_unframed, upper_unframed) = match r.context.as_deref() {
            None => (&[][..], true, true),
            Some(scope) if scope.guard.is_none() && scope.lexical.is_empty() => (
                scope.binders.as_slice(),
                scope.lower.is_id(),
                scope.upper.is_id(),
            ),
            Some(_) => continue,
        };
        let mut scope = HoleScope {
            ambient_binders,
            ..HoleScope::default()
        };
        if lower_unframed {
            walk(&mut r.lower, &mut scope);
        }
        if upper_unframed {
            walk(&mut r.upper, &mut scope);
        }
    }
    for requirement in &mut poly.requires {
        // A scoped requirement would elaborate a hole separately at each
        // instance of its binders. This domain stands for one type.
        if requirement.binders.is_empty()
            && !requirement.reads_function_argument()
            && !requirement.trait_.is_std(super::traits::StdTrait::Join)
        {
            for (_, ty) in &mut Rc::make_mut(requirement).assoc {
                walk(ty, &mut HoleScope::default());
            }
        }
    }
    if substitutions.removed.is_empty() {
        return false;
    }
    substitutions.finish(poly);
    true
}

/// Drop kind bindings and their derived edges when the types supplying them
/// are projected. Other observations already prevent the projection.
fn discard_projected_kinds(
    scheme: &mut FunctionKindScheme,
    kinds: &HashSet<FunKindVarId>,
    removed: impl Fn(TypeParamId) -> bool,
) {
    use crate::ccl::ty::FunKind;

    debug_assert!(scheme.subtype_bounds.is_empty());
    scheme.bounds.retain(|bound| {
        !kinds.contains(&bound.owner.uid)
            && !matches!(&bound.other, FunKind::Var(k) if kinds.contains(&k.uid))
    });
    scheme.bindings.retain(|b| !removed(b.parameter));
    scheme.parameters.retain(|k| !kinds.contains(&k.uid));
}

/// A covariant collection of an otherwise unused kind can use its sole lower range.
fn project_body_kind_bounds(
    solver: &mut Solver,
    definition: &Telescope,
    poly: &mut PolyType,
) -> bool {
    use crate::ccl::free_names::names_in_type_with_capabilities;
    use crate::ccl::ty::FunKind;

    if poly.function_kinds.bounds.is_empty() {
        return false;
    }
    let mut positive = HashSet::new();
    Side::Pos.walk_scheme_positions(solver, &poly.body, &mut |ty, side| {
        if side == Side::Pos
            && let Type::Fun {
                fun_kind: FunKind::Var(kind),
                ..
            } = ty
        {
            positive.insert(kind.uid);
        }
    });
    if positive.is_empty() {
        return false;
    }

    let mut reads = BodyProjectionReads::default();
    poly.walk_held(&mut reads);
    let mut projected = HashMap::new();
    for bound in &poly.function_kinds.bounds {
        let kind = &bound.owner;
        let FunKind::Data(Some(range)) = &bound.other else {
            continue;
        };
        let names = kind.declared_binder_ids();
        // The declaration, this bound and the body are the kind's only occurrences.
        if !positive.contains(&kind.uid)
            || !kind.is_quantified()
            || kind.binders_of().is_some()
            || names.len() != range.len()
            || reads.kinds.get(&kind.uid) != Some(&3)
            || !bound.lower
            || !bound.frame.is_id()
            || !matches!(kind.quantified_pin(), KindPin::Data | KindPin::Sum(_))
        {
            continue;
        }
        let mut rename = Subst::id();
        for (witness, name) in range.iter().zip(names) {
            rename.insert_witness_rename(witness.id(), name);
        }
        let range = range
            .iter()
            .zip(names)
            .map(|(witness, name)| {
                witness
                    .map_types(|ty| rename.apply_witnesses(solver, ty))
                    .renamed(*name)
            })
            .collect();
        projected.insert(kind.uid, FunKind::Data(Some(Rc::new(range))));
    }
    if projected.is_empty() {
        return false;
    }

    fn replace(ty: &mut Type, projected: &HashMap<FunKindVarId, FunKind>) {
        if let Type::Fun { fun_kind, .. } = ty
            && let FunKind::Var(kind) = fun_kind
            && let Some(replacement) = projected.get(&kind.uid)
        {
            *fun_kind = replacement.clone();
        }
        if !matches!(ty, Type::Poly(_)) {
            ty.walk_children_mut(|child| replace(child, projected));
        }
    }
    let mut body = poly.body.clone();
    replace(&mut body, &projected);
    // A range may carry term bindings or refer to an enclosing witness. The
    // direct result must bind those reads or retain their original scope.
    let names = names_in_type_with_capabilities(&poly.body);
    let witnesses = crate::ccl::ty::free_witness_refs(&poly.body, &[]);
    if names_in_type_with_capabilities(&body)
        .iter()
        .any(|name| !definition.contains(name) && !names.contains(name))
        || crate::ccl::ty::free_witness_refs(&body, &[])
            .iter()
            .any(|witness| !witnesses.contains(witness))
    {
        return false;
    }
    poly.body = body;
    poly.function_kinds
        .parameters
        .retain(|kind| !projected.contains_key(&kind.uid));
    poly.function_kinds
        .bounds
        .retain(|bound| !projected.contains_key(&bound.owner.uid));
    true
}

/// Local domains are needed by the retained frames and by the domains they read.
fn retain_kind_frame_binders(kinds: &mut FunctionKindScheme) -> bool {
    if kinds.term_binders.is_empty() {
        return false;
    }
    let mut domains = HashMap::<_, Vec<_>>::new();
    for (name, domain) in &kinds.term_binders {
        domains.entry(name).or_default().push(domain);
    }
    let mut names = HeldNames::default();
    let mut pending = Vec::new();
    for bound in &kinds.bounds {
        bound.frame.visit_mentioned_names(|name| pending.push(name));
        for ty in bound.frame.witness_types() {
            pending.extend(names.in_type(ty, EVERY_READ));
        }
    }
    let mut live = HashSet::new();
    while let Some(name) = pending.pop() {
        if let Some(types) = domains.get(&name)
            && live.insert(name)
        {
            for ty in types {
                pending.extend(names.in_type(ty, EVERY_READ));
            }
        }
    }
    let before = kinds.term_binders.len();
    kinds.term_binders.retain(|(name, _)| live.contains(name));
    kinds.term_binders.len() != before
}

/// A barrier with no private reads is an ordinary subtype relation. Its
/// parameter can take part in the next round of bound projection.
fn retain_used_barrier_binders(poly: &mut PolyType) -> bool {
    use crate::ccl::Name;
    if poly.result_barriers.is_empty() {
        return false;
    }
    let candidates: BTreeSet<_> = poly
        .result_barriers
        .iter()
        .flat_map(|r| r.private.iter().cloned())
        .collect();
    if candidates.is_empty() {
        poly.result_barriers.clear();
        return true;
    }
    struct Reads<'a> {
        candidates: &'a BTreeSet<Name>,
        found: BTreeSet<Name>,
        terms: HashSet<*const HeldTerm>,
    }
    impl Reads<'_> {
        fn names<'a>(&mut self, names: impl IntoIterator<Item = &'a Name>) {
            self.found.extend(
                names
                    .into_iter()
                    .filter(|n| self.candidates.contains(*n))
                    .cloned(),
            );
        }

        fn premise_names(&mut self, poly: &PolyType) {
            for r in &poly.requires {
                self.trait_requirement(r);
            }
            for parameter in &poly.params {
                self.names(parameter.param.index_names());
            }
        }
    }
    impl HeldVisitor for Reads<'_> {
        fn type_node(&mut self, ty: &Type) {
            if let Type::Poly(poly) = ty {
                self.premise_names(poly);
            }
        }
        fn held(&mut self, held: Held) {
            // A captured handle can receive further bounds in its existing scope.
            match held {
                Held::Infer(v) => self.names(v.telescope.iter()),
                Held::FunKind(v) => self.names(v.telescope.iter()),
                Held::Capability(v) => self.names(v.telescope.iter()),
                _ => {}
            }
        }
        fn effect(&mut self, effect: &crate::ccl::capabilities::Effect) {
            self.names(effect.variable());
        }
        fn capability_key(&mut self, name: &Name) {
            self.names([name]);
        }
        fn key_binder(&mut self, name: &Name) {
            self.names([name]);
        }
        fn trait_requirement(&mut self, requirement: &TraitRequirement) {
            self.names(&requirement.terms);
        }
        fn substitution(&mut self, frame: &Subst) {
            frame.visit_mentioned_names(|name| self.names([&name]));
        }
        fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
            if !self.terms.insert(Rc::as_ptr(term)) {
                return false;
            }
            let found = crate::ccl::free_names::among(
                self.candidates
                    .iter()
                    .filter(|name| !self.found.contains(*name)),
                term,
                EVERY_READ,
            );
            self.found.extend(found);
            true
        }
    }
    let mut reads = Reads {
        candidates: &candidates,
        found: BTreeSet::new(),
        terms: HashSet::new(),
    };
    poly.walk_held(&mut reads);
    reads.premise_names(poly);
    let before = poly.result_barriers.len();
    for barrier in &mut poly.result_barriers {
        if barrier
            .private
            .iter()
            .any(|name| !reads.found.contains(name))
        {
            barrier.private = barrier
                .private
                .iter()
                .filter(|name| reads.found.contains(*name))
                .cloned()
                .collect();
        }
    }
    poly.result_barriers.retain(|b| !b.private.is_empty());
    poly.result_barriers.len() != before
}

#[derive(Default)]
struct ParameterReads {
    seen: HashSet<TypeParamId>,
    pending: Vec<TypeParamId>,
    terms: HashSet<*const HeldTerm>,
}

impl ParameterReads {
    fn declaration(
        &mut self,
        p: &crate::ccl::ty::PolyParam,
        equation: Option<&SubtypeRequirement>,
    ) {
        for ty in p.types() {
            ty.walk_held(self);
        }
        if let Some(equation) = equation {
            equation.walk_held(self);
        }
    }

    fn parameter(&mut self, id: TypeParamId) {
        if self.seen.insert(id) {
            self.pending.push(id);
        }
    }
}

impl HeldVisitor for ParameterReads {
    fn held(&mut self, _: Held) {}
    fn type_node(&mut self, ty: &Type) {
        let parameter = match ty {
            Type::Param(p) => p,
            Type::FamilyApp(app) if app.lookup_arguments().is_none() => &app.param,
            _ => return,
        };
        self.parameter(parameter.id);
    }
    fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
        self.terms.insert(Rc::as_ptr(term))
    }
}

pub(in crate::ccl::infer) fn reads_captures(solver: &Solver, level: Level, ty: &Type) -> bool {
    let inventory = Inventory::of(solver, level, [ty]);
    inventory
        .oldest_opened_parameter
        .is_some_and(|parameter| parameter <= level)
        || inventory.variables.iter().any(|v| v.level(solver) <= level)
        || inventory.kinds.iter().any(|v| v.level(solver) <= level)
        || inventory
            .capability_variables
            .iter()
            .any(|v| v.level(solver) <= level)
}

pub(in crate::ccl::infer) fn has_identical_lower_terms(
    solver: &Solver,
    cutoff: Level,
    root: &Rc<InferVar>,
    valueless: &HashSet<InferVarId>,
) -> bool {
    let mut pending = vec![Rc::clone(root)];
    let mut seen = HashSet::new();
    let mut expected = None;
    while let Some(variable) = pending.pop() {
        if !seen.insert(variable.uid) || valueless.contains(&variable.uid) {
            continue;
        }
        if variable.level(solver) <= cutoff
            || variable.is_barrier()
            || variable.stands_for(solver).is_some()
            || variable.names_domain(solver)
        {
            return false;
        }
        let bounds = variable.bounds(solver);
        if bounds.lower().is_empty() && bounds.incoming_variables().is_empty() {
            return false;
        }
        pending.extend(bounds.incoming_variables().iter().cloned());
        for bound in bounds.lower().iter() {
            if !bound.self_subst.is_id() || !bound.ty_subst.is_id() {
                return false;
            }
            if let Some(other) = bound.variable() {
                pending.push(Rc::clone(other));
                continue;
            }
            // A single type under the outer predicates has no independent join
            // condition. All uses of a rigid parameter get the same substitution.
            let bare = bound.ty.peel_refinements();
            if let Some(expected) = &expected {
                if bare != expected {
                    return false;
                }
            } else if matches!(bare, Type::Param(_)) || closed_witness(bare) {
                expected = Some(bare.clone());
            } else {
                return false;
            }
        }
    }
    expected.is_some()
}

/// The declaration that binds a projected collection domain. The projection
/// still reads the collection's value to substitute its witnesses.
fn projected_key_parameter(ty: &Type) -> Option<&TypeParam> {
    use crate::ccl::ty::{CollectionPart, FunKind};

    let Type::CollectionProjection(keys) = ty else {
        return None;
    };
    if keys.part != CollectionPart::Keys {
        return None;
    }
    let Type::Fun {
        domain,
        fun_kind: FunKind::Data(_) | FunKind::Var(_),
        ..
    } = keys.term.ty.peel_refinements()
    else {
        return None;
    };
    domain.applied_parameter().map(|(parameter, _)| parameter)
}

/// The binding that supplies an alias's kind and witness scope. A defining
/// equation that preserves them can name another definition in turn.
fn alias_binding_source<'a>(
    mut ty: &'a Type,
    mut frame: Option<&'a Subst>,
    definitions: &HashMap<TypeParamId, &'a SubtypeRequirement>,
) -> Option<&'a TypeParam> {
    for _ in 0..=definitions.len() {
        if frame.is_some_and(|frame| {
            !frame.is_term_substitution() && frame.kind_elimination_with_renaming().is_none()
        }) {
            return None;
        }
        let parameter = match ty.applied_parameter() {
            Some((parameter, _)) => parameter,
            None if frame.is_none_or(Subst::is_id) => projected_key_parameter(ty)?,
            None => return None,
        };
        let Some(&definition) = definitions.get(&parameter.id) else {
            return Some(parameter);
        };
        ty = &definition.upper;
        frame = definition.context.as_ref().map(|context| &context.upper);
    }
    None
}

struct TypeAlias {
    family: usize,
    anchor: usize,
    supplies_kind_bounds: bool,
    kind_anchor: Option<FunKindVarId>,
}

fn parameter_order(params: &[crate::ccl::ty::PolyParam]) -> HashMap<TypeParamId, usize> {
    params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.param.id, i))
        .collect()
}

/// A pointwise definition can use a witness declared later in the original
/// scheme. Order these prospective definitions with the existing declarations.
/// Within a cycle of possible witnesses, keep the existing declaration order.
/// Only a witness that precedes its use in the resulting order can be chosen.
fn order_family_witnesses(
    params: &mut [crate::ccl::ty::PolyParam],
    generated: &HashSet<TypeParamId>,
    graph: &SubtypeGraph,
    families: &HashMap<usize, TypeParamId>,
    classes: &[(usize, Vec<Vec<usize>>)],
    extremal_reads: impl Iterator<Item = (TypeParamId, TypeParamId)>,
) -> HashMap<TypeParamId, usize> {
    let positions = parameter_order(params);
    let mut preferences: BTreeSet<_> = extremal_reads
        .filter_map(|(target, source)| Some((positions[&target], *positions.get(&source)?)))
        .collect();
    for (scope, classes) in classes {
        for class in classes {
            for &vertex in class {
                let Some(&target) = families.get(&vertex) else {
                    continue;
                };
                if graph.vertices[vertex].scope != *scope {
                    continue;
                }
                let target = positions[&target];
                for &other in class {
                    let endpoint = &graph.vertices[other];
                    if !endpoint.frame.is_id() {
                        continue;
                    }
                    let Some((parameter, _)) = endpoint.ty.applied_parameter() else {
                        continue;
                    };
                    let Some(&source) = positions.get(&parameter.id) else {
                        continue;
                    };
                    if target < source
                        && params[source].param.index_names().len()
                            < params[target].param.index_names().len()
                    {
                        preferences.insert((target, source));
                    }
                }
            }
        }
    }
    if !preferences.is_empty() {
        order_declarations(
            params,
            |id| !generated.contains(&id),
            &positions,
            &graph.definitions(),
            preferences,
        );
        return parameter_order(params);
    }
    positions
}

/// An unquantified bound on a parameter can only name earlier declarations.
/// A bound between two parameters belongs to whichever is declared later.
fn order_bound_parameters(poly: &mut PolyType, written: &HashSet<TypeParamId>) {
    if poly.subtypes.is_empty() || poly.params.len() < 2 {
        return;
    }
    let positions = parameter_order(&poly.params);
    let mut preferences = BTreeSet::new();
    for relation in &poly.subtypes {
        if relation.pointwise_binders() != Some(&[]) {
            continue;
        }
        let (parameter, bound) = match (&relation.lower, &relation.upper) {
            (Type::Param(_), Type::Param(_)) => continue,
            (Type::Param(p), ty) | (ty, Type::Param(p)) => (p, ty),
            _ => continue,
        };
        let Some(&at) = positions.get(&parameter.id) else {
            continue;
        };
        let mut named = HashSet::new();
        crate::ccl::lower::collect_params(bound, &mut named);
        preferences.extend(
            named
                .iter()
                .filter_map(|id| positions.get(id).map(|&i| (at, i))),
        );
    }
    if preferences.iter().any(|(target, source)| target < source) {
        order_declarations(
            &mut poly.params,
            |id| written.contains(&id),
            &positions,
            &HashMap::new(),
            preferences,
        );
    }
}

fn order_declarations(
    params: &mut [crate::ccl::ty::PolyParam],
    preserve_order: impl Fn(TypeParamId) -> bool,
    positions: &HashMap<TypeParamId, usize>,
    definitions: &HashMap<TypeParamId, &SubtypeRequirement>,
    preferences: BTreeSet<(usize, usize)>,
) {
    let mut dependencies: Vec<Vec<_>> = params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let mut reads = ParameterReads::default();
            reads.declaration(p, definitions.get(&p.param.id).copied());
            let mut dependencies: Vec<_> = reads
                .seen
                .iter()
                .filter_map(|id| positions.get(id).copied())
                .filter(|j| *j != i)
                .collect();
            dependencies.sort_unstable();
            dependencies
        })
        .collect();
    for (parameter, witness) in preferences {
        dependencies[parameter].push(witness);
    }
    let written: Vec<_> = params
        .iter()
        .enumerate()
        .filter_map(|(i, p)| preserve_order(p.param.id).then_some(i))
        .collect();
    for pair in written.windows(2) {
        dependencies[pair[1]].push(pair[0]);
    }
    let mut rank = vec![0; positions.len()];
    for (i, class) in crate::util::strongly_connected(&dependencies)
        .into_iter()
        .enumerate()
    {
        for j in class {
            rank[j] = i;
        }
    }
    params.sort_by_key(|p| rank[positions[&p.param.id]]);
}

/// Replacing a local variable by a captured bound must account for
/// its function kind too. An unframed comparison across levels records
/// the direct edge on the local kind and the reverse incidence on the
/// capture via a proxy. The proxy must serve only this comparison.
fn capture_supplies_kind(
    solver: &Solver,
    kinds: &FunctionKindScheme,
    observed: &HashSet<FunKindVarId>,
    binding: &TypeParameterBinding,
    capture: &Rc<InferVar>,
    lower: bool,
) -> bool {
    use crate::ccl::ty::FunKind;
    let local = &binding.kind;
    let target = capture.fun_kind();
    if !local.is_quantified()
        || local.quantified_pin() != KindPin::Unpinned
        || local.has_quantified_names()
        || observed.contains(&local.uid)
        || !binding.witness_scopes.is_empty()
        || !capture.witness_scopes(solver).is_empty()
        || !capture
            .telescope
            .iter()
            .all(|n| local.telescope.contains(n))
        || kinds
            .parameters
            .iter()
            .any(|k| k.binders_of().is_some_and(|o| o.uid == local.uid))
    {
        return false;
    }
    let proxy = local.binders_of();
    if let Some(proxy) = proxy
        && (proxy.is_quantified()
            || proxy.binders_of().is_none()
            || observed.contains(&proxy.uid)
            || !proxy.recorded_bounds(solver, true).is_empty()
            || !proxy.recorded_bounds(solver, false).is_empty()
            || kinds
                .parameters
                .iter()
                .any(|k| k.uid != local.uid && k.binders_of().is_some_and(|o| o.uid == proxy.uid))
            || proxy
                .incoming_kind_deliveries(solver)
                .iter()
                .any(|(from, side)| {
                    if from.uid == proxy.binders_owner().uid {
                        *side == lower
                    } else {
                        from.uid != target.uid || *side != lower
                    }
                })
            || !target.recorded_bounds(solver, !lower).iter().any(|edge| {
                matches!(&edge.other, FunKind::Var(k) if k.uid == proxy.uid) && edge.frame().is_id()
            }))
    {
        return false;
    }

    kinds.bounds.iter().all(|edge| {
        if edge.owner.uid == local.uid {
            edge.lower == lower && edge.frame.is_id()
                && matches!(&edge.other, FunKind::Var(k) if k.uid == target.uid || proxy.is_some_and(|p| p.uid == k.uid))
        } else {
            !matches!(&edge.other, FunKind::Var(k) if k.uid == local.uid || proxy.is_some_and(|p| p.uid == k.uid))
        }
    })
}

/// A generated parameter can take an equal view at every index. A definition must
/// also preserve the function-kind constraints of the original parameter.
fn projected_type_aliases(
    solver: &mut Solver,
    poly: &mut PolyType,
    generated: &HashSet<TypeParamId>,
    graph: &SubtypeGraph,
    kind_reads: &HashSet<FunKindVarId>,
) -> HashMap<TypeParamId, TypeAlias> {
    use crate::ccl::{ccl_utils::free_witnesses, infer_var::WitnessScope};

    let bindings: HashMap<_, _> = poly
        .function_kinds
        .bindings
        .iter()
        .map(|b| (b.parameter, b))
        .collect();
    let definitions = graph.definitions();
    let defined: HashSet<_> = definitions
        .keys()
        .copied()
        .chain(poly.result_barriers.iter().map(|b| b.parameter))
        .collect();

    let families: HashMap<_, _> = graph
        .vertices
        .iter()
        .enumerate()
        .filter_map(|(vertex, endpoint)| {
            let (parameter, args) = endpoint.ty.applied_parameter()?;
            let id = parameter.id;
            if !endpoint.frame.is_id()
                || !generated.contains(&id)
                || defined.contains(&id)
                || !graph.scopes[endpoint.scope].lexical.is_empty()
            {
                return None;
            }
            bindings.get(&id)?;
            let binders = &graph.scopes[endpoint.scope].binders;
            (args.len() == binders.len() && at_declared_indices(parameter, args, binders))
                .then_some((vertex, id))
        })
        .collect();
    let scopes: BTreeSet<_> = families
        .keys()
        .map(|&vertex| graph.vertices[vertex].scope)
        .collect();
    let classes: Vec<_> = scopes
        .into_iter()
        .map(|scope| {
            let mut classes = graph.equality_components(scope);
            classes.retain(|class| class.iter().any(|v| families.contains_key(v)));
            (scope, classes)
        })
        .collect();
    let declarations: HashMap<_, _> = poly.params.iter().map(|p| (p.param.id, &p.param)).collect();

    let usable_bound = |parameter: TypeParamId,
                        bound: &Type,
                        scope: &ComparisonScope,
                        private_kind: Option<&BodyProjectionReads>,
                        anchored_kind: bool| {
        if defined.contains(&parameter) {
            return None;
        }
        if let Type::Infer(v) = bound {
            if !bindings.contains_key(&parameter) {
                return (!scope.binders.iter().any(|(n, _)| v.telescope.contains(n)))
                    .then_some(false);
            }
            return scope.binders.is_empty().then_some(true);
        }

        if anchored_kind || closed_witness(bound) {
            return Some(false);
        }
        if crate::ccl::ty::has_free_witness_ref(bound, &[])
            || !crate::ccl::subst::type_free_vars(bound)
                .iter()
                .all(|name| scope.binders.iter().any(|(n, _)| name == n))
        {
            return None;
        }
        // A structured bound may read earlier declarations. The dependency
        // order below checks every such read before installing the definition.
        let Some((other, _)) = bound.applied_parameter() else {
            return (!bound.holds_type(&Type::is_unresolved)
                && !super::held::has_solver_handles(bound)
                && crate::ccl::ty::witness_references(bound).is_empty()
                && read_trait_premises(bound).is_empty())
            .then_some(false);
        };
        let original = bindings.get(&parameter).copied();
        if private_kind.is_some_and(|reads| reads.can_replace(parameter, original, bound, 2)) {
            return Some(true);
        }
        let (Some(original), Some(source)) = (original, bindings.get(&other.id)) else {
            return Some(false);
        };
        if declarations[&parameter].index_names() != other.index_names() {
            return None;
        }
        kind_bounds_follow_from(&poly.function_kinds, original, source, kind_reads).then_some(true)
    };
    // A private relay can take either endpoint. Include both possibilities
    // when ordering declarations. Committing to one while scanning the edges
    // can create a cycle even when a closed witness is available.
    let candidates = project_polar_bounds(
        solver,
        poly,
        generated,
        graph,
        |_, parameter, args, scope| family_covers_scope(parameter, args, &scope.binders),
        usable_bound,
    );
    let order = order_family_witnesses(
        &mut poly.params,
        generated,
        graph,
        &families,
        &classes,
        candidates
            .iter()
            .flat_map(|(id, _, reads)| reads.iter().map(|source| (*id, *source))),
    );
    let mut aliases = HashMap::new();
    for (id, alias, reads) in candidates {
        if let Type::Infer(capture) = &graph.vertices[alias.anchor].ty {
            let scope = &graph.scopes[graph.vertices[alias.family].scope];
            let lower = scope
                .edges
                .iter()
                .any(|&(a, b, _)| (a, b) == (alias.anchor, alias.family));
            if !capture.witness_scopes(solver).is_empty()
                || bindings.get(&id).is_some_and(|binding| {
                    !capture_supplies_kind(
                        solver,
                        &poly.function_kinds,
                        kind_reads,
                        binding,
                        capture,
                        lower,
                    )
                })
            {
                continue;
            }
        }
        if reads
            .iter()
            .all(|source| order.get(source).is_some_and(|rank| *rank < order[&id]))
        {
            aliases.entry(id).or_insert(alias);
        }
    }
    let kind_classes = std::cell::OnceCell::new();
    let respells =
        |target: &Rc<FunKindVar>, source: &[WitnessScope], destination: &[WitnessScope]| {
            let ([WitnessScope::Kind(source)], [WitnessScope::Kind(destination)]) =
                (source, destination)
            else {
                return false;
            };
            let source = source.binders_owner().uid;
            let target = target.binders_owner().uid;
            if target != destination.binders_owner().uid {
                return false;
            }
            // An agreement edge preserves binder positions, even when its two
            // views receive separate range constraints.
            let classes = kind_classes.get_or_init(|| {
                let edges = poly
                    .function_kinds
                    .bounds
                    .iter()
                    .filter_map(|bound| {
                        let crate::ccl::ty::FunKind::Var(other) = &bound.other else {
                            return None;
                        };
                        Some((bound.owner.binders_owner().uid, other.binders_owner().uid))
                    })
                    .collect();
                kind_component_index(&edges)
            });
            source == target
                || classes
                    .get(&source)
                    .is_some_and(|class| classes.get(&target) == Some(class))
        };
    for (scope, classes) in classes {
        for class in classes {
            // A definition can use earlier declarations, closed types, and witnesses
            // bound in the family's scope. Include the reads of substitution payloads.
            let mut anchors = Vec::new();
            for &vertex in &class {
                let endpoint = &graph.vertices[vertex];
                let parameter = match &endpoint.ty {
                    Type::Param(p) => Some(p.id),
                    Type::FamilyApp(app)
                        if app
                            .args
                            .iter()
                            .all(|arg| free_witnesses(&arg.term).is_empty()) =>
                    {
                        Some(app.param.id)
                    }
                    _ => None,
                };
                let (anchor_scopes, rank) = match parameter {
                    Some(id) => {
                        let Some(&rank) = order.get(&id) else {
                            continue;
                        };
                        (
                            bindings
                                .get(&id)
                                .or_else(|| {
                                    alias_binding_source(
                                        &endpoint.ty,
                                        Some(&endpoint.frame),
                                        &definitions,
                                    )
                                    .and_then(|source| bindings.get(&source.id))
                                })
                                .map_or(&[][..], |b| b.witness_scopes.as_slice()),
                            rank + 1,
                        )
                    }
                    None if endpoint.frame.is_id()
                        && (closed_witness(&endpoint.ty)
                            || matches!(endpoint.ty, Type::WitnessRef(_))
                            || matches!(&endpoint.ty, Type::CollectionProjection(p)
                            if (p.part == crate::ccl::ty::CollectionPart::Keys
                                || endpoint.ty.has_no_fun_kind())
                                && free_witnesses(&p.term).is_empty())) =>
                    {
                        (&[][..], 0)
                    }
                    None => continue,
                };
                let mut reads = ParameterReads::default();
                endpoint.ty.walk_held(&mut reads);
                endpoint.frame.walk_held_payloads(&mut reads);
                let latest = reads
                    .seen
                    .iter()
                    .filter_map(|id| order.get(id))
                    .copied()
                    .max();
                anchors.push((rank, vertex, anchor_scopes, latest));
            }
            anchors.sort_unstable_by_key(|&(rank, vertex, _, _)| (rank, vertex));
            for family in class {
                let Some(&id) = families.get(&family) else {
                    continue;
                };
                if graph.vertices[family].scope != scope || aliases.contains_key(&id) {
                    continue;
                }
                let scopes = &bindings[&id].witness_scopes;
                let anchor = anchors.iter().find(|&&(_, vertex, anchor_scopes, latest)| {
                    if latest.is_some_and(|rank| rank >= order[&id]) {
                        return false;
                    }
                    let frame = &graph.vertices[vertex].frame;
                    if let Type::WitnessRef(witness) = &graph.vertices[vertex].ty {
                        return frame.is_id()
                            && scopes.iter().any(|scope| match scope {
                                WitnessScope::Binders(binders) => binders.contains(witness),
                                WitnessScope::Kind(kind) => {
                                    kind.declared_binder_ids().contains(witness)
                                }
                            });
                    }
                    if frame.is_id() {
                    let ty = &graph.vertices[vertex].ty;
                    // A closed definition imports no witness views. A key
                    // projection reads its own witnesses, preserving a view
                    // placed under the same binders as the source domain.
                    scopes == anchor_scopes
                        || closed_witness(ty)
                        || projected_key_parameter(ty)
                            .and_then(|parameter| bindings.get(&parameter.id))
                            .is_some_and(|source| scopes == &source.witness_scopes)
                } else if let Some(target) = frame.respelling_target() {
                    respells(target, anchor_scopes, scopes)
                } else if poly.params[order[&id]].param.index_names().is_empty() {
                    false
                } else if let Some((owner, term)) = frame.kind_elimination_with_renaming()
                    && scopes == anchor_scopes
                    && scopes.iter().any(
                        |scope| matches!(scope, WitnessScope::Kind(kind) if kind.uid == owner.uid),
                    )
                {
                    // Like a suspension, the definition retains these
                    // binders. The term supplies the projected witness reads.
                    free_witnesses(term).is_empty()
                } else {
                    let term = match anchor_scopes {
                        [] => frame.top_elimination_term(),
                        [WitnessScope::Kind(source)] => frame.kind_elimination_term(source),
                        _ => None,
                    };
                    term.is_some_and(|term| free_witnesses(term).is_empty())
                        && scopes.iter().all(|scope| match scope {
                            WitnessScope::Kind(k) => {
                                k.is_quantified()
                                    && matches!(
                                        k.quantified_pin(),
                                        KindPin::Plain | KindPin::Compute
                                    )
                            }
                            WitnessScope::Binders(binders) => binders.is_empty(),
                        })
                }
                });
                if let Some(&(_, anchor, _, _)) = anchor {
                    aliases.insert(
                        id,
                        TypeAlias {
                            family,
                            anchor,
                            supplies_kind_bounds: false,
                            kind_anchor: None,
                        },
                    );
                }
            }
        }
    }
    aliases
}

/// A pointwise bound covers the whole family when it renames all the indices
/// bijectively and preserves their declared domains.
fn family_covers_scope(
    parameter: &TypeParam,
    args: &[crate::ccl::ty::FamilyArg],
    binders: &[(Name, Type)],
) -> bool {
    args.len() == binders.len() && family_variables(parameter, args, binders).is_some()
}

/// The distinct variables supplying a pointwise application. A containing
/// premise can quantify additional values unrelated to the family's indices.
fn family_variables<'a>(
    parameter: &TypeParam,
    args: &'a [crate::ccl::ty::FamilyArg],
    binders: &[(Name, Type)],
) -> Option<HashSet<&'a Name>> {
    family_arguments(parameter, args, |_, name, domain, actual| {
        crate::ccl::ty::cmp_type_for_term(domain, actual).is_eq() && binds(binders, name, domain)
    })
}

/// A definition used without renaming must name its formal indices in order.
fn at_declared_indices(
    parameter: &TypeParam,
    args: &[crate::ccl::ty::FamilyArg],
    binders: &[(Name, Type)],
) -> bool {
    let indices = parameter.index_names();
    args.len() == indices.len()
        && args.iter().zip(indices).all(|(arg, index)| {
            matches!(&arg.term.node, crate::ccl::TypedExprNode::Var(name) if name == index)
        })
        && family_variables(parameter, args, binders).is_some()
}

/// Check the argument part of a pointwise proof. The caller identifies which
/// typed binder each variable must read in the comparison or type being checked.
fn family_arguments<'a>(
    parameter: &TypeParam,
    args: &'a [crate::ccl::ty::FamilyArg],
    mut matches_binder: impl FnMut(usize, &Name, &Type, &Type) -> bool,
) -> Option<HashSet<&'a Name>> {
    let domains = parameter.index_domains();
    if args.len() != domains.len() {
        return None;
    }
    let mut used = HashSet::new();
    for (i, (arg, domain)) in args.iter().zip(domains).enumerate() {
        let crate::ccl::TypedExprNode::Var(name) = &arg.term.node else {
            return None;
        };
        if !used.insert(name) || !matches_binder(i, name, domain, &arg.term.ty) {
            return None;
        }
    }
    Some(used)
}

/// These frames bind local definitions and forget values at scope exit.
fn is_scope_exit(frame: &Subst) -> bool {
    let rest = frame.without_lets();
    rest.is_id() || rest.is_unkeyed_join()
}

/// Find a private index supplied by a local definition or joined at
/// a scope exit. Consider one index per family in each reduction round.
fn local_family_indices(
    poly: &PolyType,
    generated: &HashSet<TypeParamId>,
) -> HashMap<TypeParamId, (usize, Name)> {
    let families: HashMap<_, _> = poly
        .params
        .iter()
        .filter(|p| p.param.arity > 0 && independent_parameter(poly, generated, p))
        .map(|p| (p.param.id, p.param.index_names()))
        .collect();
    let mut candidates = HashMap::new();
    if families.is_empty() {
        return candidates;
    }
    let mut omit = |app: &crate::ccl::ty::FamilyApp, locals: &[&Name], leaving_scope: bool| {
        let Some(&names) = families.get(&app.param.id) else {
            return;
        };
        for (index, (arg, formal)) in app.args.iter().zip(names).enumerate().rev() {
            // A type let can still define a family under its own binder.
            // A scope exit explicitly leaves that binder behind.
            if (leaving_scope || !locals.contains(&formal))
                && locals
                    .iter()
                    .any(|name| crate::ccl::ccl_utils::is_free_in_value(name, &arg.term))
            {
                candidates.insert(app.param.id, (index, formal.clone()));
                break;
            }
        }
    };
    walk_type_slots(poly.types(), |ty, locals| {
        if !locals.is_empty()
            && let Type::FamilyApp(app) = ty
        {
            omit(app, locals, false);
        }
    });
    for relation in &poly.subtypes {
        if let Some(c) = &relation.context
            && !relation.defines_family
            && c.guard.is_none()
            && let Type::FamilyApp(app) = &relation.lower
            && !c.lower.is_id()
            && c.upper.is_id()
            && is_scope_exit(&c.lower)
        {
            omit(app, &c.lower.binders().collect::<Vec<_>>(), true);
        }
    }
    candidates
}

/// A caller cannot name a local value in a result such as
/// `let y = f(v) in W(y)`. Require one result type across that index.
/// A family constant at the omitted index witnesses the original scheme.
/// A callback with distinct results can lose precision or fail this check.
fn strengthen_local_indices(
    solver: &mut Solver,
    poly: &mut PolyType,
    generated: &mut HashSet<TypeParamId>,
) -> bool {
    let mut candidates = local_family_indices(poly, generated);
    // A use such as F(v) may carry the value v elsewhere in the same
    // comparison or trait proof. Keep the index in that case. Restoring
    // one index can expose another use in the same constraint.
    let (indices, updates) = loop {
        let indices: HashMap<_, _> = candidates.iter().map(|(&id, &(i, _))| (id, i)).collect();
        let Some(mut names) = projected_domains(poly, &indices) else {
            return false;
        };
        let mut used = names.in_type(&poly.body, POSSIBLE_READS);
        for ty in poly.parameter_types().chain(poly.unscoped_premise_types()) {
            used.extend(names.in_type(ty, POSSIBLE_READS));
        }
        for requirement in &poly.requires {
            // A proof can quantify its own key for Element(c, k).
            // A value copied into a result still needs its scope exit.
            used.extend(names.in_trait_requirement(requirement, POSSIBLE_READS));
            if !type_only_requirement(requirement) {
                used.extend(names.in_trait_operands(requirement, POSSIBLE_READS));
            }
        }
        candidates.retain(|_, (_, name)| !used.contains(name));
        let mut updates = Vec::new();
        for (i, r) in poly.subtypes.iter().enumerate() {
            let Some(c) = &r.context else { continue };
            let mut params = ParameterReads::default();
            r.walk_held(&mut params);
            if !params.seen.iter().any(|id| candidates.contains_key(id)) {
                continue;
            }
            let mut read = BTreeSet::new();
            for ty in r.types() {
                read.extend(names.in_type(ty, POSSIBLE_READS));
            }
            for (_, term) in c
                .lexical
                .iter()
                .map(|(n, t)| (n, t))
                .chain(c.lower.let_definitions())
            {
                read.extend(names.read(term, POSSIBLE_READS).iter().cloned());
            }
            for id in params.seen {
                if let Some((_, name)) = candidates.get(&id) {
                    if read.contains(name) {
                        candidates.remove(&id);
                    } else if !r.defines_family
                        && c.guard.is_none()
                        && c.upper.is_id()
                        && is_scope_exit(&c.lower)
                    {
                        updates.push((i, id));
                    }
                }
            }
        }
        if indices.len() == candidates.len() {
            break (indices, updates);
        }
    };
    // Removing the value quantifier is a strengthening too. The index
    // domain could have been empty. Only change the comparisons in which
    // the restricted family actually occurs.
    for (i, id) in updates {
        let r = &mut poly.subtypes[i];
        let (_, name) = &candidates[&id];
        if let Some(c) = &mut r.context {
            c.lower = c.lower.without_binders(|n| n == name);
            c.lexical.retain(|(n, _)| n != name);
            retain_comparison_binders(r, |n| n != name);
        }
    }
    remove_family_indices(solver, poly, generated, &indices)
}

/// Precision tradeoff after exact reduction reaches a fixed point. Requiring
/// the same upper bound at every index can reject callbacks whose results
/// meet it only at the indices the body uses. The original comparison still
/// holds. Only a private, generated family can take this stronger contract.
fn strengthen_private_family_bounds(
    solver: &mut Solver,
    poly: &mut PolyType,
    generated: &HashSet<TypeParamId>,
) -> bool {
    let eligible: HashSet<_> = poly
        .params
        .iter()
        .filter(|p| {
            p.param.arity > 0 && generated.contains(&p.param.id) && !poly.is_member(&p.param)
        })
        .map(|p| p.param.id)
        .collect();
    if eligible.is_empty() {
        return false;
    }
    // A hidden family can take its sole captured lower bound at each
    // index. Substitute through every use, retaining all other demands.
    // This can require a trait on the capture instead of a wider type.
    let mut lower_bounds = HashMap::new();
    for r in &poly.subtypes {
        if let Some((p, args)) = r.upper.applied_parameter()
            && eligible.contains(&p.id)
        {
            let candidate = captured_non_function(solver, &r.lower).is_some()
                && r.pointwise_binders()
                    .is_some_and(|scope| family_covers_scope(p, args, scope));
            lower_bounds
                .entry(p.id)
                .and_modify(|r| *r = None)
                .or_insert(candidate.then_some(r));
        }
    }
    let mut choices = FamilyDefinitions::new(solver);
    for decl in &poly.params {
        if let Some(Some(r)) = lower_bounds.get(&decl.param.id)
            && independent_parameter(poly, generated, decl)
            && !poly.body.holds_type(&|t| {
                t.applied_parameter()
                    .is_some_and(|(p, _)| p.id == decl.param.id)
            })
        {
            choices
                .define(&r.upper, r.lower.clone())
                .expect("the comparison covers the family's indices");
        }
    }
    if !choices.families.is_empty() {
        poly.params
            .retain(|decl| !choices.families.contains_key(&decl.param.id));
        poly.rewrite_held(&mut choices);
        return true;
    }

    let uniform = |poly: &PolyType, ty: &Type| match ty {
        Type::Param(p) => {
            p.arity == 0
                && poly
                    .params
                    .iter()
                    .any(|d| d.param.id == p.id && independent_parameter(poly, generated, d))
        }
        _ => closed_witness(ty),
    };
    if !poly.subtypes.iter().any(|r| {
        matches!(&r.lower, Type::FamilyApp(app) if eligible.contains(&app.param.id))
            && uniform(poly, &r.upper)
    }) {
        return false;
    }
    // A private family's result after leaving a scope can be required at
    // every index instead. This can require the bound even at keys that
    // never contribute. Only lift a closed bound whose subtypes always
    // join. A collection's invariant keys, for example, need not agree.
    let mut lifted = false;
    let exposed = std::cell::OnceCell::new();
    for relation in &mut poly.subtypes {
        let Some(scope) = relation.context.as_mut() else {
            continue;
        };
        let Type::FamilyApp(app) = &relation.lower else {
            continue;
        };
        if !eligible.contains(&app.param.id)
            || relation.defines_family
            || scope.guard.is_some()
            || scope.lower.is_id()
            || !scope.upper.is_id()
            || !scope.lower.without_joins().without_lets().is_id()
            || !closed_witness(&relation.upper)
            || !subtypes_always_join(&relation.upper)
            || exposed
                .get_or_init(|| {
                    let mut reads = ParameterReads::default();
                    poly.body.walk_held(&mut reads);
                    reads.seen
                })
                .contains(&app.param.id)
        {
            continue;
        }
        let binders: Vec<_> = app
            .param
            .index_names()
            .iter()
            .cloned()
            .zip(app.param.index_domains().iter().cloned())
            .collect();
        if at_declared_indices(&app.param, &app.args, &binders) {
            scope.binders = binders;
            scope.lexical.clear();
            scope.lower = Subst::id();
            lifted = true;
        }
    }
    if lifted {
        return true;
    }
    let graph = SubtypeGraph::new(&poly.subtypes);
    let candidates = project_polar_bounds(
        solver,
        poly,
        &eligible,
        &graph,
        |side, param, args, scope| {
            side == Side::Neg && !family_covers_scope(param, args, &scope.binders)
        },
        |id, bound, _, _, _| {
            // A non-function supplies no function kind. Keep any observed
            // kind constraints on their own, as for an exact type alias.
            (uniform(poly, bound)
                && (bound.has_no_fun_kind()
                    || !poly
                        .function_kinds
                        .bindings
                        .iter()
                        .any(|b| b.parameter == id)))
            .then_some(false)
        },
    );

    if candidates.is_empty() {
        return false;
    }
    let mut rewrite = FamilyDefinitions::new(solver);
    for (id, alias, _) in candidates {
        rewrite.families.insert(
            id,
            FamilyDefinition::new(Vec::new(), graph.vertices[alias.anchor].ty.clone()),
        );
    }
    poly.params
        .retain(|p| !rewrite.families.contains_key(&p.param.id));
    poly.function_kinds
        .bindings
        .retain(|b| !rewrite.families.contains_key(&b.parameter));
    poly.rewrite_held(&mut rewrite);
    true
}

/// A parameter that occurs only covariantly or contravariantly outside its bound
/// can take the extremal bound at the indices where it holds.
fn project_polar_bounds(
    solver: &mut Solver,
    poly: &PolyType,
    generated: &HashSet<TypeParamId>,
    graph: &SubtypeGraph,
    covers: impl Fn(Side, &TypeParam, &[crate::ccl::ty::FamilyArg], &ComparisonScope) -> bool,
    usable_bound: impl Fn(
        TypeParamId,
        &Type,
        &ComparisonScope,
        Option<&BodyProjectionReads>,
        bool,
    ) -> Option<bool>,
) -> Vec<(TypeParamId, TypeAlias, HashSet<TypeParamId>)> {
    fn walk(solver: &Solver, ty: &Type, side: Side, observe: &mut impl FnMut(&Type, Side)) {
        side.walk_scheme_positions(solver, ty, &mut |ty, side| {
            observe(ty, side);
            // A raised type has the variance of the function's capabilities.
            // Other held types, including types in requirements and exclusions,
            // still prevent projection through the full occurrence count below.
            if let Type::Fun { capabilities, .. } = ty
                && let Some(set) = capabilities.known_set()
            {
                for effect in &set.causes {
                    if let crate::ccl::capabilities::Effect::Raise(raised) = effect {
                        walk(solver, &raised.ty, side, observe);
                    }
                }
            }
        });
    }
    let mut positions = HashMap::<TypeParamId, (usize, usize)>::new();
    let observe = |positions: &mut HashMap<TypeParamId, (usize, usize)>, ty: &Type, side| {
        if let Some((parameter, _)) = ty.applied_parameter()
            && generated.contains(&parameter.id)
        {
            let (positive, negative) = positions.entry(parameter.id).or_default();
            match side {
                Side::Pos => *positive += 1,
                Side::Neg => *negative += 1,
                Side::Both => unreachable!("scheme positions have one variance"),
            }
        }
    };
    // A variable used as a family argument can be read at a wider type.
    // Count its type slot once and check every application at the proposed
    // domain below. A term shared outside these applications still blocks it.
    let mut arguments = BodyProjectionReads::for_local_region();
    walk(solver, &poly.body, Side::Pos, &mut |ty, side| {
        observe(&mut positions, ty, side);
        if let Type::FamilyApp(app) = ty {
            for arg in &app.args {
                if matches!(arg.term.node, crate::ccl::TypedExprNode::Var(_))
                    && arg.term.ty.applied_parameter().is_some()
                    && arguments.enter_term(&arg.term)
                {
                    arguments.type_node(&arg.term.ty);
                }
            }
        }
    });
    for premise in &poly.capability_scheme.premises {
        if let CapabilityPremise::Contains { value, .. } = premise
            && let Capability::Causes(crate::ccl::capabilities::Effect::Raise(raised)) = &value.item
        {
            // This premise contributes the exception to the capability lower bound.
            walk(solver, &raised.ty, Side::Pos, &mut |ty, side| {
                observe(&mut positions, ty, side)
            });
        }
    }
    let exposed: HashSet<_> = positions.keys().copied().collect();
    // Making the lower endpoint smaller or the upper endpoint larger can only
    // help an unconditional subtype premise hold.
    for relation in &poly.subtypes {
        if relation.defines_family
            || relation
                .context
                .as_ref()
                .is_some_and(|scope| scope.guard.is_some())
        {
            continue;
        }
        for (endpoint, side) in [(&relation.lower, Side::Pos), (&relation.upper, Side::Neg)] {
            if relation.context.as_ref().is_some_and(|scope| {
                let frame = if side == Side::Pos {
                    &scope.lower
                } else {
                    &scope.upper
                };
                !frame.is_id()
            }) {
                continue;
            }
            walk(solver, endpoint, side, &mut |ty, side| {
                observe(&mut positions, ty, side)
            });
        }
    }
    if positions.is_empty() {
        return Vec::new();
    }
    for param in &poly.params {
        if !has_no_stated_bound(param) {
            positions.remove(&param.param.id);
        }
    }
    for barrier in &poly.result_barriers {
        positions.remove(&barrier.parameter);
    }
    let mut kinds = HashMap::new();
    for binding in &poly.function_kinds.bindings {
        kinds.insert(binding.parameter, binding);
        if !binding.kind.is_quantified() || binding.kind.quantified_pin() != KindPin::Unpinned {
            positions.remove(&binding.parameter);
        }
    }
    if positions.is_empty() {
        return Vec::new();
    }
    let mut reads = BodyProjectionReads::for_type_projection(poly);
    let mut scoped = ScopedDomainReads::new(solver, poly);
    for (input, argument) in reads.application_inputs.drain(..) {
        scoped.reads.type_node(&input);
        scoped.views.push((input, argument));
    }
    let mut operands = HashMap::<TypeParamId, Option<usize>>::new();
    for (index, requirement) in poly.requires.iter().enumerate() {
        if requirement.written_at().is_some()
            || !requirement.terms.is_empty()
            || !requirement.effect_assoc.is_empty()
            || !requirement.trait_.effect_assocs.is_empty()
            || !requirement.trait_.requires.is_empty()
            || requirement.trait_.is_std(super::traits::StdTrait::Join)
        {
            continue;
        }
        for operand in &requirement.args {
            if let Some((parameter, _)) = operand.applied_parameter()
                && !exposed.contains(&parameter.id)
                && positions.contains_key(&parameter.id)
            {
                operands
                    .entry(parameter.id)
                    .and_modify(|read| *read = None)
                    .or_insert(Some(index));
            }
        }
    }
    // A private trait operand receives its actual lower witness when replayed.
    for (id, index) in operands {
        if let Some(index) = index {
            let uses = reads.premise_reads(index, id);
            if scoped.reads.types.contains_key(&id) || uses > 1 {
                positions.get_mut(&id).unwrap().0 += uses;
            }
        }
    }
    let mut aliases = Vec::new();
    for scope in &graph.scopes {
        if !scope.lexical.is_empty() {
            continue;
        }
        for &(lower, upper, _) in &scope.edges {
            for (family, bound, side) in [(upper, lower, Side::Pos), (lower, upper, Side::Neg)] {
                let family_view = &graph.vertices[family];
                let Some((parameter, args)) = family_view.ty.applied_parameter() else {
                    continue;
                };
                let Some(&(positive, negative)) = positions.get(&parameter.id) else {
                    continue;
                };
                let bound_view = &graph.vertices[bound];
                // An upper bound can leave the caller's tuple width or actual
                // set of tags undetermined. Specialization needs the value's
                // shape even when no further comparison reads the parameter.
                if side == Side::Neg
                    && bound_view
                        .ty
                        .holds_type(&|t| matches!(t, Type::OpenTuple(_) | Type::Variant(..)))
                {
                    continue;
                }
                // One opposing occurrence states the bound. A lower witness
                // may narrow a quantified domain and an upper witness may
                // widen the type at which a family argument is read.
                let id = parameter.id;
                let (opposing, local) = if side == Side::Pos {
                    (negative, &scoped.reads)
                } else {
                    (positive, &arguments)
                };
                let retyped = local.types.contains_key(&id);
                if opposing != 1
                    || (retyped && side == Side::Pos && scoped.unscoped_slots.contains(&id))
                    || !reads.accounts_for_type_reads(local, [id], positive + negative)
                    || !family_view.frame.is_id()
                    || !bound_view.frame.is_id()
                    || !covers(side, parameter, args, scope)
                {
                    continue;
                }
                // A constant or a family at the same formal indices can supply
                // the kind. Projection still has to prove that every required
                // occurrence can use this anchor in its own scope.
                let mut kind_anchor = None;
                if let Some(binding) = kinds.get(&id) {
                    if let Some((anchor, indices)) = bound_view.ty.applied_parameter()
                        && let Some(source) = kinds.get(&anchor.id)
                        && source.witness_scopes.is_empty()
                        && source.kind.uid != binding.kind.uid
                    {
                        let separate =
                            source.kind.binders_owner().uid != binding.kind.binders_owner().uid;
                        let applicable = if anchor.arity == 0 {
                            separate || !args.is_empty() || !binding.witness_scopes.is_empty()
                        } else {
                            separate
                                && binding.witness_scopes.is_empty()
                                && source
                                    .kind
                                    .telescope
                                    .iter()
                                    .all(|name| binding.kind.telescope.contains(name))
                                && parameter.index_names() == anchor.index_names()
                                && at_declared_indices(parameter, args, &scope.binders)
                                && at_declared_indices(anchor, indices, &scope.binders)
                        };
                        kind_anchor = applicable.then_some(source.kind.uid);
                    }
                    if kind_anchor.is_none() && !binding.witness_scopes.is_empty()
                        // A closed non-function cannot read a witness or
                        // supply a function kind, even through a shared view.
                        && !(closed_witness(&bound_view.ty)
                            && (bound_view.ty.has_no_fun_kind()
                                || reads.kind_can_take_bound(binding, &bound_view.ty)))
                    {
                        continue;
                    }
                }
                // A private kind can take the bound even when its other
                // occurrence is inside a type compared at that index.
                let private_kind = !scope.binders.is_empty() && reads.types.get(&id) == Some(&2);
                if let Some(supplies_kind_bounds) = usable_bound(
                    parameter.id,
                    &bound_view.ty,
                    scope,
                    private_kind.then_some(&reads),
                    kind_anchor.is_some(),
                ) {
                    if retyped
                        && !scope_domains_accept_witnesses(
                            solver,
                            poly,
                            [(&family_view.ty, &bound_view.ty)],
                            side,
                            &scoped.views,
                        )
                    {
                        continue;
                    }
                    let mut reads = ParameterReads::default();
                    bound_view.ty.walk_held(&mut reads);
                    aliases.push((
                        parameter.id,
                        TypeAlias {
                            family,
                            anchor: bound,
                            supplies_kind_bounds,
                            kind_anchor,
                        },
                        reads.seen,
                    ));
                }
            }
        }
    }
    // Prefer the witness with the fewest dependencies. For two closed
    // endpoints either is admissible, independent of premise order.
    aliases.sort_by(|(_, a, left), (_, b, right)| {
        left.len().cmp(&right.len()).then_with(|| {
            crate::ccl::ty::cmp_type_for_term(
                &graph.vertices[a.anchor].ty,
                &graph.vertices[b.anchor].ty,
            )
        })
    });
    aliases
}

/// A change to either end of a family application must keep its argument
/// well typed at the substituted domain.
fn scope_domains_accept_witnesses<'a>(
    solver: &mut Solver,
    poly: &PolyType,
    witnesses: impl IntoIterator<Item = (&'a Type, &'a Type)>,
    side: Side,
    views: &[(Type, Type)],
) -> bool {
    use crate::ccl::ty::cmp_type_for_term;

    struct Applications<'s, 'p> {
        side: Side,
        rewrite: FamilyDefinitions<'s>,
        poly: &'p PolyType,
        nested: Vec<Rc<PolyType>>,
        domains: HashMap<*const TypeParam, Vec<bool>>,
        terms: HashSet<*const HeldTerm>,
        valid: bool,
    }

    impl HeldVisitor for Applications<'_, '_> {
        fn held(&mut self, _: Held) {}

        fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
            self.valid && (!self.nested.is_empty() || self.terms.insert(Rc::as_ptr(term)))
        }

        fn type_node(&mut self, ty: &Type) {
            if let Type::Poly(poly) = ty {
                self.nested.push(Rc::clone(poly));
            }
            let Type::FamilyApp(app) = ty else {
                return;
            };
            if !self.valid {
                return;
            }
            let typed = app.param.typed_index_domains();
            let Some(index_domains) = typed.or_else(|| {
                self.nested
                    .iter()
                    .rev()
                    .map(Rc::as_ref)
                    .chain(std::iter::once(self.poly))
                    .flat_map(|poly| poly.params.iter())
                    .find(|declared| declared.param.id == app.param.id)
                    .and_then(|declared| declared.kind.family_domains())
            }) else {
                self.valid = false;
                return;
            };
            if index_domains.len() != app.args.len() {
                self.valid = false;
                return;
            }
            let changed_domains = || {
                index_domains
                    .iter()
                    .map(|domain| self.rewrite.affects(domain))
                    .collect::<Vec<_>>()
            };
            let declared_domains;
            let domains: &[bool] = if typed.is_some() {
                self.domains
                    .entry(Rc::as_ptr(&app.param))
                    .or_insert_with(changed_domains)
            } else {
                declared_domains = changed_domains();
                &declared_domains
            };
            let names = app.param.index_names();
            for (i, arg) in app.args.iter().enumerate() {
                // A narrower argument still fits its old domain. A wider
                // one must be checked even if the domain did not change.
                let widened = self.side == Side::Neg
                    && arg
                        .term
                        .ty
                        .applied_parameter()
                        .is_some_and(|(p, _)| self.rewrite.families.contains_key(&p.id));
                if !domains[i] && !widened {
                    continue;
                }
                let domain = &index_domains[i];
                let mut expected = crate::ccl::subst::binder_arguments(
                    names
                        .iter()
                        .zip(&app.args)
                        .take(i)
                        .map(|(name, arg)| (name, &arg.term)),
                )
                .copying(crate::ccl::Ids::Kept)
                .apply_type_in(self.rewrite.solver, domain);
                expected.rewrite_held(&mut self.rewrite);
                let mut actual = arg.term.ty.clone();
                actual.rewrite_held(&mut self.rewrite);
                if cmp_type_for_term(&expected, &actual).is_ne() {
                    self.valid = false;
                    break;
                }
            }
        }

        fn leave_type(&mut self, ty: &Type) {
            if matches!(ty, Type::Poly(_)) {
                self.nested.pop();
            }
        }
    }

    solver.read(|solver| {
        let mut rewrite = FamilyDefinitions::new(solver);
        for (family, bound) in witnesses {
            if rewrite.define(family, bound.clone()).is_none() {
                return false;
            }
        }
        // A term may have been checked at a wider type than its own
        // binder. Narrowing the slot must still admit that binder's values.
        for (slot, domain) in views {
            if !rewrite.affects(slot) {
                continue;
            }
            let mut actual = slot.clone();
            let mut expected = domain.clone();
            actual.rewrite_held(&mut rewrite);
            expected.rewrite_held(&mut rewrite);
            if cmp_type_for_term(&actual, &expected).is_ne() {
                return false;
            }
        }
        let mut applications = Applications {
            side,
            rewrite,
            poly,
            nested: Vec::new(),
            domains: HashMap::new(),
            terms: HashSet::new(),
            valid: true,
        };
        poly.walk_held(&mut applications);
        applications.valid
    })
}

/// Definitions of one view at alpha-renamed instances of the same telescope
/// need only one scoped equation. Other families can name the first definition
/// at their own typed arguments.
fn share_scoped_family_definitions(poly: &mut PolyType) {
    use crate::ccl::{Ids, scope::RenameWork, ty::cmp_type_for_term};

    struct Definition {
        domains: Vec<Type>,
        upper: Type,
        frame: Subst,
        family: Type,
    }

    let positions: HashMap<_, _> = poly
        .subtypes
        .iter()
        .enumerate()
        .filter_map(|(i, relation)| {
            let (parameter, _) = relation.defined_parameter()?;
            let context = relation.context.as_deref()?;
            (!context.upper.is_term_substitution()).then_some((parameter.id, i))
        })
        .collect();
    if positions.len() < 2 {
        return;
    }

    #[expect(clippy::mutable_key_type, reason = "scheme type identity is detached")]
    let mut known = HashMap::<Type, Vec<Definition>>::new();
    let mut canonical_names = Vec::new();
    let work = RenameWork::new(Ids::Kept);
    for parameter in &poly.params {
        let Some(&pos) = positions.get(&parameter.param.id) else {
            continue;
        };
        let definition = &mut poly.subtypes[pos];
        let context = definition
            .context
            .as_deref_mut()
            .expect("a scoped definition");
        debug_assert!(
            context.lexical.is_empty() && context.guard.is_none() && context.lower.is_id()
        );
        while canonical_names.len() < context.binders.len() {
            canonical_names.push(Name::fresh("__scheme_index"));
        }
        let renames = context
            .binders
            .iter()
            .zip(&canonical_names)
            .map(|((original, _), canonical)| (original.clone(), canonical.clone()))
            .collect();
        let domains: Vec<_> = context
            .binders
            .iter()
            .map(|(_, ty)| {
                let mut ty = ty.clone();
                work.rename_type(&mut ty, &renames);
                ty
            })
            .collect();
        let mut upper = definition.upper.clone();
        work.rename_type(&mut upper, &renames);
        let frame = context.upper.clone().renaming_names_with(&renames, &work);
        let alternatives = known.entry(upper.clone()).or_default();
        if let Some(previous) = alternatives.iter().find(|previous| {
            domains.len() == previous.domains.len()
                && domains
                    .iter()
                    .zip(&previous.domains)
                    .all(|(new, old)| cmp_type_for_term(new, old).is_eq())
                && cmp_type_for_term(&upper, &previous.upper).is_eq()
                && frame.cmp_for_scheme(&previous.frame).is_eq()
        }) {
            let back = renames
                .into_iter()
                .map(|(actual, canonical)| (canonical, actual))
                .collect();
            let mut family = previous.family.clone();
            let _frame =
                crate::ccl::provenance::copy_frame("infer.share_scoped_family_definitions");
            RenameWork::new(Ids::Fresh).rename_type(&mut family, &back);
            definition.upper = family;
            context.upper = Subst::id();
        } else {
            let mut family = definition.lower.clone();
            work.rename_type(&mut family, &renames);
            alternatives.push(Definition {
                domains,
                upper,
                frame,
                family,
            });
        }
    }
}

fn pointwise_type_definition(
    family: Type,
    value: Type,
    binders: Vec<(Name, Type)>,
) -> SubtypeRequirement {
    let mut definition = SubtypeRequirement::new(family, value);
    definition.defines_family = true;
    definition.context = Some(Box::new(SubtypeContext {
        lexical: Vec::new(),
        binders,
        lower: Subst::id(),
        upper: Subst::id(),
        guard: None,
    }));
    definition
}

struct FamilyDefinition {
    /// Argument positions read by the defining type.
    indices: Vec<(usize, Name)>,
    body: Type,
}

impl FamilyDefinition {
    fn new(names: Vec<Name>, body: Type) -> Self {
        let reads = crate::ccl::free_names::among_in_type(&names, &body, POSSIBLE_READS);
        let indices = names
            .into_iter()
            .enumerate()
            .filter(|(_, name)| reads.contains(name))
            .collect();
        Self { indices, body }
    }
}

struct FamilyDefinitions<'s> {
    solver: &'s mut Solver,
    families: HashMap<TypeParamId, FamilyDefinition>,
    parameters: HashMap<*const TypeParam, (Rc<TypeParam>, Rc<TypeParam>)>,
    memo: crate::ccl::ccl_utils::PredMemo,
}

impl<'s> FamilyDefinitions<'s> {
    fn new(solver: &'s mut Solver) -> Self {
        Self {
            solver,
            families: HashMap::new(),
            parameters: HashMap::new(),
            memo: Default::default(),
        }
    }
    /// Take definitions in declaration order. A body can name earlier
    /// declarations, so expand those before recording it.
    fn define(&mut self, family: &Type, mut body: Type) -> Option<()> {
        let (parameter, args) = family.applied_parameter()?;
        let names = args
            .iter()
            .map(|arg| match &arg.term.node {
                crate::ccl::TypedExprNode::Var(name) => Some(name.clone()),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        if !self.families.is_empty() {
            body.rewrite_held(self);
        }
        self.families
            .insert(parameter.id, FamilyDefinition::new(names, body));
        Some(())
    }

    fn affects(&self, ty: &Type) -> bool {
        let mut reads = ParameterReads::default();
        ty.walk_held(&mut reads);
        reads.seen.iter().any(|id| self.families.contains_key(id))
    }
}

impl HeldRewriter for FamilyDefinitions<'_> {
    fn type_parameter(&mut self, parameter: &mut Rc<TypeParam>) -> bool {
        if self.families.contains_key(&parameter.id) {
            return false;
        }
        let key = Rc::as_ptr(parameter);
        // Different views of a parameter can hold different clause bounds.
        // Keep the original allocation alive for the duration of the memo.
        if let std::collections::hash_map::Entry::Vacant(entry) = self.parameters.entry(key) {
            entry.insert((Rc::clone(parameter), Rc::clone(parameter)));
            let mut rewritten = (**parameter).clone();
            if rewritten.rewrite_type_payloads(self) {
                self.parameters.get_mut(&key).unwrap().1 = Rc::new(rewritten);
            }
        }
        let (_, rewritten) = &self.parameters[&key];
        if Rc::ptr_eq(parameter, rewritten) {
            return false;
        }
        *parameter = Rc::clone(rewritten);
        true
    }

    fn replace_type(&mut self, ty: &Type) -> Option<Type> {
        let (parameter, _) = ty.applied_parameter()?;
        let definition = self.families.get(&parameter.id)?;
        definition
            .indices
            .is_empty()
            .then(|| definition.body.clone())
    }

    fn finish_type(&mut self, ty: &mut Type) -> bool {
        if let Type::Let(binding) = ty
            && crate::ccl::free_names::possible_among_in_type([&binding.name], &binding.body)
                .is_empty()
        {
            *ty = binding.body.clone();
            return true;
        }
        let Type::FamilyApp(app) = ty else {
            return false;
        };
        let Some(definition) = self.families.get(&app.param.id) else {
            return false;
        };
        let bindings = definition
            .indices
            .iter()
            .map(|(i, name)| (name, &app.args[*i].term));
        *ty = crate::ccl::subst::binder_arguments(bindings)
            .copying(crate::ccl::Ids::Fresh)
            .apply_type_in(self.solver, &definition.body);
        true
    }

    fn held_term(&mut self, held: &mut dyn crate::ccl::ty::TermHolder) -> bool {
        let memo = self.memo.clone();
        super::held::rewrite_held_term(&memo, held, |term| term.rewrite_held(self))
    }
}

/// Apply a definition readable in the scheme's own types at every reference to
/// its parameter. A witness projection that needs the caller's kinds stays scoped
/// in its defining premise.
fn substitute_family_definitions(solver: &mut Solver, poly: &mut PolyType) -> bool {
    use crate::ccl::Ids;

    share_scoped_family_definitions(poly);

    let mut equations: HashMap<_, _> = poly
        .subtypes
        .extract_if(.., |relation| {
            relation.defines_family
                && relation
                    .context
                    .as_ref()
                    .is_none_or(|scope| scope.upper.is_term_substitution())
        })
        .map(|relation| (relation.defined_parameter().unwrap().0.id, relation))
        .collect();
    if equations.is_empty() {
        return false;
    }

    let _frame = crate::ccl::provenance::copy_frame("infer.substitute_family_definitions");
    let mut rewrite = FamilyDefinitions::new(solver);
    // A definition names only earlier declarations. Expand each body once.
    poly.params.retain(|declaration| {
        let id = declaration.param.id;
        let Some(equation) = equations.remove(&id) else {
            return true;
        };
        let mut body = equation.upper;
        if let Some(context) = &equation.context {
            body = context
                .upper
                .acting_on_type(&body)
                .copying(Ids::Fresh)
                .apply_type_in(rewrite.solver, &body);
        }
        rewrite
            .define(&equation.lower, body)
            .expect("a defining equation names the family's indices");
        false
    });
    assert!(
        equations.is_empty(),
        "a defining equation names a declared family"
    );
    poly.rewrite_held(&mut rewrite);
    true
}

/// An unconstrained parameter or its defining equation is needed only while
/// the scheme reads it, including reads by other retained declarations.
fn retain_used_parameters(poly: &mut PolyType, generated: &HashSet<TypeParamId>) -> bool {
    use crate::ccl::ty::TypeKind;

    if poly.params.is_empty() {
        return false;
    }
    let mut equations: HashMap<_, _> = poly
        .subtypes
        .extract_if(.., |r| r.defines_family)
        .map(|r| (r.defined_parameter().unwrap().0.id, r))
        .collect();
    // Start with the uses outside declarations. Follow bounds and equations
    // only from parameters the scheme retains.
    let mut params = std::mem::take(&mut poly.params);
    let positions = parameter_order(&params);
    let mut reads = ParameterReads::default();
    for p in &params {
        let id = p.param.id;
        let optional = equations.contains_key(&id)
            || generated.contains(&id)
                && matches!(p.kind, TypeKind::Type | TypeKind::Family { .. })
                && has_no_stated_bound(p)
                && p.param.clause_except.is_empty();
        if !optional {
            reads.parameter(id);
        }
    }
    poly.walk_held(&mut reads);
    for binding in &poly.function_kinds.bindings {
        reads.parameter(binding.parameter);
    }
    for barrier in &poly.result_barriers {
        reads.parameter(barrier.parameter);
    }
    while let Some(id) = reads.pending.pop() {
        if let Some(&i) = positions.get(&id) {
            reads.declaration(&params[i], equations.get(&id));
        }
    }
    params.retain(|p| reads.seen.contains(&p.param.id));
    poly.subtypes
        .extend(params.iter().filter_map(|p| equations.remove(&p.param.id)));
    poly.params = params;
    poly.params.len() < positions.len()
}

/// The type parameter a comparison observes at every declared index.
fn covered_parameter(ty: &Type, binders: &[(Name, Type)]) -> Option<TypeParamId> {
    match ty {
        Type::Param(p) if binders.is_empty() => Some(p.id),
        Type::FamilyApp(app) if family_covers_scope(&app.param, &app.args, binders) => {
            Some(app.param.id)
        }
        _ => None,
    }
}

/// A structural bound can rule out a function while the capture still
/// holds several distinct refinements. Keep the variable for those proofs.
pub(in crate::ccl::infer) fn captured_non_function(
    solver: &Solver,
    ty: &Type,
) -> Option<FunKindVarId> {
    let Type::Infer(v) = ty else { return None };
    let kind = v.fun_kind();
    if v.is_barrier()
        || !v.witness_scopes(solver).is_empty()
        || kind.resolved_in(solver) != KindPin::Unpinned
        || !kind.named_binder_ids(solver).is_empty()
    {
        return None;
    }
    ty.find_same_scope_bound(solver, true, |bound| {
        bound.has_no_fun_kind().then_some(kind.uid)
    })
}

/// Ordinary subtyping cannot relate a function to a non-function. A bound
/// on an indexed parameter supplies that fact at every index only when it
/// covers the parameter's declared domains. Return the captured kinds
/// whose comparisons supplied this evidence.
fn close_non_function_parameters(
    solver: &Solver,
    known: &mut HashSet<TypeParamId>,
    comparisons: &[SubtypeRequirement],
) -> HashSet<FunKindVarId> {
    let mut captures = HashMap::new();
    let mut non_function = |ty: &Type| match ty {
        Type::Infer(v) => captures
            .entry(v.uid)
            .or_insert_with(|| captured_non_function(solver, ty))
            .is_some(),
        _ => ty.has_no_fun_kind(),
    };

    let mut next = HashMap::<_, Vec<_>>::new();
    for relation in comparisons {
        let Some(binders) = relation.pointwise_binders() else {
            continue;
        };
        let lower = covered_parameter(&relation.lower, binders);
        let upper = covered_parameter(&relation.upper, binders);
        match (lower, upper) {
            (Some(a), Some(b)) => {
                next.entry(a).or_default().push(b);
                next.entry(b).or_default().push(a);
            }
            (Some(p), None) if non_function(&relation.upper) => {
                known.insert(p);
            }
            (None, Some(p)) if non_function(&relation.lower) => {
                known.insert(p);
            }
            _ => {}
        }
    }
    let mut work: Vec<_> = known.iter().copied().collect();
    while let Some(id) = work.pop() {
        for &neighbor in next.get(&id).into_iter().flatten() {
            if known.insert(neighbor) {
                work.push(neighbor);
            }
        }
    }
    captures.into_values().flatten().collect()
}

fn type_kind_reads(poly: &PolyType) -> HashSet<FunKindVarId> {
    let mut observed = HashSet::<FunKindVarId>::new();
    let mut observe = visit_handles(1, |held| {
        if let Held::FunKind(k) = held {
            observed.insert(k.uid);
        }
    });
    poly.walk_premise_payloads(&mut observe);
    poly.body.walk_held(&mut observe);
    for bound in &poly.function_kinds.bounds {
        bound.frame.walk_held_metadata(&mut observe);
    }
    for binding in &poly.function_kinds.bindings {
        for scope in &binding.witness_scopes {
            if let crate::ccl::infer_var::WitnessScope::Kind(kind) = scope {
                observe.held(Held::FunKind(Rc::clone(kind)));
            }
        }
    }
    drop(observe);
    let mut owners = HashSet::new();
    for binding in &poly.function_kinds.bindings {
        if !owners.insert(binding.kind.uid) {
            observed.insert(binding.kind.uid);
        }
    }
    observed
}

/// Keep the original kind declarations if the anchor already supplies every
/// constraint of the kind the alias removes from its type binding.
fn kind_bounds_follow_from(
    kinds: &FunctionKindScheme,
    binding: &TypeParameterBinding,
    replacement: &TypeParameterBinding,
    observed: &HashSet<FunKindVarId>,
) -> bool {
    use crate::ccl::ty::FunKind;

    let (from, to) = (&binding.kind, &replacement.kind);
    if from.uid == to.uid
        || observed.contains(&from.uid)
        || !from.is_quantified()
        || !to.is_quantified()
        || from.binders_owner().uid != to.binders_owner().uid
        || from.quantified_pin().join(to.quantified_pin()) != to.quantified_pin()
        || !from.telescope.iter().eq(to.telescope.iter())
        || binding.witness_scopes != replacement.witness_scopes
        || kinds.bindings.iter().any(|b| {
            b.parameter != binding.parameter
            && (b.kind.uid == from.uid || b.witness_scopes.iter().any(|scope|
                matches!(scope, crate::ccl::infer_var::WitnessScope::Kind(k) if k.uid == from.uid)))
        })
    {
        return false;
    }
    for bound in &kinds.bounds {
        let mut holds_original = false;
        bound
            .frame
            .walk_held_payloads(&mut visit_handles(1, |held| {
                if let Held::FunKind(k) = held {
                    holds_original |= k.uid == from.uid;
                }
            }));
        if holds_original {
            return false;
        }
        let owner_matches = bound.owner.uid == from.uid;
        let other_matches = matches!(&bound.other, FunKind::Var(k) if k.uid == from.uid);
        if !owner_matches && !other_matches {
            continue;
        }
        let mut supplied = bound.clone();
        if owner_matches {
            supplied.owner = Rc::clone(to);
        }
        if other_matches {
            supplied.other = FunKind::Var(Rc::clone(to));
        }
        if supplied.identity_endpoints().is_some_and(|(a, b)| a == b) {
            continue;
        }
        if !kinds.bounds.contains(&supplied) {
            return false;
        }
    }
    true
}

/// Define aliases and project their kind constraints together. A private
/// kind component can leave with all of its aliases in the same round.
fn define_type_aliases(
    params: &[crate::ccl::ty::PolyParam],
    kinds: &mut FunctionKindScheme,
    graph: &mut SubtypeGraph,
    mut aliases: HashMap<TypeParamId, TypeAlias>,
    observed: &HashSet<FunKindVarId>,
    anonymous_join_kinds: &HashMap<FunKindVarId, BTreeSet<FunKindVarId>>,
    (inert, captures): (&HashSet<TypeParamId>, &HashSet<FunKindVarId>),
) -> (bool, HashSet<FunKindVarId>) {
    let mut required_anchors = HashMap::<_, Vec<_>>::new();
    for binding in &kinds.bindings {
        if let Some(anchor) = aliases
            .get(&binding.parameter)
            .and_then(|alias| alias.kind_anchor)
        {
            required_anchors
                .entry(binding.kind.uid)
                .or_default()
                .push(anchor);
        }
    }
    let discarded = discard_unobserved_kind_components(
        kinds,
        observed,
        anonymous_join_kinds,
        &required_anchors,
        captures,
        |id| !aliases.contains_key(&id) && !inert.contains(&id),
    );
    if !aliases.is_empty() {
        let bound_kinds: HashMap<_, _> = kinds
            .bindings
            .iter()
            .map(|binding| (binding.parameter, binding.kind.uid))
            .collect();
        let definitions = graph.definitions();
        aliases.retain(|parameter, alias| {
            let Some(&kind) = bound_kinds.get(parameter) else {
                return true;
            };
            if alias.kind_anchor.is_some() {
                return discarded.contains(&kind);
            }
            let anchor = &graph.vertices[alias.anchor];
            // A pointwise alias of the same kind keeps its kind constraints
            // through the anchor's binding or the domain the anchor projects.
            alias.supplies_kind_bounds
                || discarded.contains(&kind)
                || anchor.ty.has_no_fun_kind()
                || alias_binding_source(&anchor.ty, Some(&anchor.frame), &definitions)
                    .is_some_and(|source| bound_kinds.get(&source.id) == Some(&kind))
        });
    }
    for parameter in params {
        if let Some(alias) = aliases.get(&parameter.param.id) {
            graph.define(alias.family, alias.anchor);
        }
    }
    if !aliases.is_empty() {
        let captured: HashSet<_> = kinds
            .bindings
            .iter()
            .filter_map(|binding| {
                let alias = aliases.get(&binding.parameter)?;
                matches!(graph.vertices[alias.anchor].ty, Type::Infer(_))
                    .then_some(binding.kind.uid)
            })
            .collect();
        discard_projected_kinds(kinds, &captured, |id| aliases.contains_key(&id));
    }
    (!aliases.is_empty(), discarded)
}

fn non_function_kind_bindings(
    kinds: &FunctionKindScheme,
    non_functions: &HashSet<TypeParamId>,
) -> HashSet<TypeParamId> {
    kinds
        .bindings
        .iter()
        .filter_map(|binding| {
            (non_functions.contains(&binding.parameter)
                && binding.witness_scopes.is_empty()
                && binding.kind.is_quantified()
                && binding.kind.quantified_pin() == KindPin::Unpinned)
                .then_some(binding.parameter)
        })
        .collect()
}

/// A proxy with no witness of its own can relay another proxy's
/// comparison. Follow the whole component, retaining it if any range
/// comes from outside the local owners and known non-function captures.
fn include_capture_views(
    solver: &Solver,
    kinds: &FunctionKindScheme,
    captures: &mut HashSet<FunKindVarId>,
) {
    if captures.is_empty() {
        return;
    }
    // An instance can add views after the scheme was formed. Only the
    // original views have declarations in the scheme. Follow their live
    // incidences up to each capture or independent source.
    let mut pending: Vec<_> = kinds
        .parameters
        .iter()
        .filter_map(|k| k.binders_of().cloned())
        .collect();
    let mut edges = BTreeSet::new();
    let mut views = HashSet::new();
    let mut seen = HashSet::new();
    while let Some(view) = pending.pop() {
        if !seen.insert(view.uid)
            || captures.contains(&view.uid)
            || view.is_quantified()
            || view.binders_of().is_none()
            || view.resolved_in(solver) != KindPin::Unpinned
            || !view.named_binder_ids(solver).is_empty()
        {
            continue;
        }
        for (from, _) in view.incoming_kind_deliveries(solver) {
            // The proxy's own link, including the link from a copy,
            // is stored on the deeper end (FunKindVar::record_bound).
            if from.binders_owner().uid == view.binders_owner().uid
                && from.level(solver) > view.level(solver)
            {
                continue;
            }
            edges.insert((from.uid, view.uid));
            pending.push(from);
        }
        let mut private = true;
        for bound in [true, false]
            .into_iter()
            .flat_map(|lower| view.recorded_bounds(solver, lower))
        {
            if let crate::ccl::ty::FunKind::Var(other) = &bound.other {
                edges.insert((view.uid, other.uid));
                pending.push(Rc::clone(other));
            } else {
                private = false;
            }
        }
        if private {
            views.insert(view.uid);
        }
    }

    for component in kind_components(&edges) {
        if component.iter().any(|k| captures.contains(k))
            && component
                .iter()
                .all(|k| captures.contains(k) || views.contains(k))
        {
            captures.extend(component);
        }
    }
}

/// A type can take a bound only if the same substitution accounts for its
/// kind. Choose the equations and project the two graphs together.
fn reduce_type_and_kind_relations(
    solver: &mut Solver,
    definition: &Telescope,
    poly: &mut PolyType,
    facts: &mut Evidence<'_>,
    generated: &HashSet<TypeParamId>,
) -> bool {
    use crate::ccl::ty::{FunKind, KindPin};
    type Id = FunKindVarId;
    if poly.subtypes.is_empty() && poly.function_kinds.is_empty() {
        return false;
    }
    let Evidence {
        range_free_kinds,
        replayed_kinds,
        anonymous_join_kinds,
        non_functions,
        captures,
        ..
    } = facts;
    // One round can remove the only declaration that names an intermediate
    // proxy. The proof about its component still holds in later rounds.
    captures.extend(close_non_function_parameters(
        solver,
        non_functions,
        &poly.subtypes,
    ));
    include_capture_views(solver, &poly.function_kinds, captures);

    let mut graph = SubtypeGraph::new(&poly.subtypes);
    graph.add_defined_views(solver);
    if project_lexical_family_equalities(solver, generated, &graph, poly) {
        return true;
    }
    let mut observed = type_kind_reads(poly);
    let aliases = projected_type_aliases(solver, poly, generated, &graph, &observed);
    let indices: HashMap<_, _> = poly
        .params
        .iter()
        .map(|p| (p.param.id, p.param.index_names()))
        .collect();
    let kinds = &mut poly.function_kinds;
    let size = |k: &FunctionKindScheme| k.parameters.len() + k.bindings.len() + k.bounds.len();
    let before = size(kinds);
    // A non-function needs no function-kind binding. Still keep its kind if a
    // retained type or premise reads it, or if it supplies a family's indices.
    let inert = non_function_kind_bindings(kinds, non_functions);
    let trimmed = trim_unread_kind_definitions(kinds, &observed);
    let (added, discarded) = define_type_aliases(
        &poly.params,
        kinds,
        &mut graph,
        aliases,
        &observed,
        anonymous_join_kinds,
        (&inert, captures),
    );
    let declarations: HashMap<_, _> = kinds
        .parameters
        .iter()
        .map(|k| (k.uid, Rc::clone(k)))
        .collect();
    kinds
        .bindings
        .retain(|b| !(inert.contains(&b.parameter) && discarded.contains(&b.kind.uid)));
    let mut related = HashSet::<Id>::new();
    for b in &kinds.bounds {
        related.insert(b.owner.uid);
        if let FunKind::Var(k) = &b.other {
            related.insert(k.uid);
        }
    }

    for k in &kinds.parameters {
        if let Some(o) = k.binders_of() {
            observed.insert(o.uid);
            observed.insert(k.uid);
        }
    }
    let anonymous_inputs: HashSet<_> = anonymous_join_kinds
        .iter()
        .filter(|(result, _)| discarded.contains(result))
        .flat_map(|(_, inputs)| inputs.iter().copied())
        .collect();
    // An ordinary parameter gets a fresh kind in the caller's scope. A
    // Join also re-emits kind agreement in the scope of its operands.
    kinds.bindings.retain(|binding| {
        let kind = &binding.kind;
        !declarations.contains_key(&kind.uid)
            || observed.contains(&kind.uid)
            || related.contains(&kind.uid)
            || kind.quantified_pin() != KindPin::Unpinned
            || kind.has_quantified_names()
            || (!replayed_kinds.contains(&kind.uid)
                && !anonymous_inputs.contains(&kind.uid)
                && !kind.telescope.iter().eq(definition.iter()))
            || indices
                .get(&binding.parameter)
                .is_some_and(|names| !names.is_empty())
            || !binding.witness_scopes.is_empty()
    });
    observed.extend(kinds.bindings.iter().map(|binding| binding.kind.uid));
    let mut blocked = HashSet::new();
    let pin_relation = |a: Id, b: Id| {
        range_free_kinds.contains(&a)
            && range_free_kinds.contains(&b)
            && declarations.contains_key(&a)
            && declarations.contains_key(&b)
    };
    let mut pin_edges = BTreeSet::new();
    // A construction answers its range before consulting lower contributions.
    // Identity edges without independent range evidence carry directed reachability.
    let mut lower = BTreeSet::<(Id, Id)>::new();
    let mut upper = BTreeSet::<(Id, Id)>::new();
    for b in &kinds.bounds {
        let FunKind::Var(other) = &b.other else {
            blocked.insert(b.owner.uid);
            continue;
        };
        if pin_relation(b.owner.uid, other.uid) {
            debug_assert!(b.frame.is_id());
            pin_edges.insert((b.owner.uid, other.uid));
            continue;
        }
        if !b.frame.is_id()
            || !declarations.contains_key(&b.owner.uid)
            || !declarations.contains_key(&other.uid)
            || !b.owner.telescope.iter().eq(other.telescope.iter())
            || range_free_kinds.contains(&b.owner.uid)
            || range_free_kinds.contains(&other.uid)
        {
            blocked.insert(b.owner.uid);
            blocked.insert(other.uid);
            continue;
        }
        if b.lower {
            lower.insert((other.uid, b.owner.uid));
        } else {
            upper.insert((b.owner.uid, other.uid));
        }
    }
    for &(a, b) in lower.symmetric_difference(&upper) {
        blocked.insert(a);
        blocked.insert(b);
    }
    for k in declarations.values() {
        if (!range_free_kinds.contains(&k.uid) && k.quantified_pin() != KindPin::Unpinned)
            || k.has_quantified_names()
        {
            observed.insert(k.uid);
        }
    }
    let (removed_pins, pins) = pin_basis(pin_edges, |kind| {
        blocked.contains(&kind) || observed.contains(&kind)
    });
    let arcs = lower
        .intersection(&upper)
        .map(|&(a, b)| (a, b, ()))
        .collect();
    let IdentityProjection {
        blocked,
        removed,
        arcs,
    } = project_identity_graph(
        declarations
            .keys()
            .copied()
            .filter(|id| !range_free_kinds.contains(id)),
        arcs,
        blocked,
        observed,
        Connectivity::DirectedAndUndirected,
        |id| &declarations[&id].telescope,
        |(), ()| (),
    );
    kinds
        .parameters
        .retain(|k| !removed.contains(&k.uid) && !removed_pins.contains(&k.uid));
    kinds.bounds.retain(|b| {
        let FunKind::Var(other) = &b.other else {
            return true;
        };
        if pin_relation(b.owner.uid, other.uid) {
            return false;
        }
        // All reciprocal arcs in an unblocked component are rebuilt below.
        blocked.contains(&b.owner.uid)
            || blocked.contains(&other.uid)
            || !declarations.contains_key(&b.owner.uid)
            || !declarations.contains_key(&other.uid)
    });
    for (a, b) in pins {
        kinds.bounds.push(FunctionKindBound {
            owner: Rc::clone(&declarations[&a]),
            other: FunKind::Var(Rc::clone(&declarations[&b])),
            lower: true,
            frame: Subst::id(),
            reciprocal_at: None,
        });
    }
    for (a, b, ()) in arcs {
        let (a, b) = (&declarations[&a], &declarations[&b]);
        kinds.bounds.push(FunctionKindBound {
            owner: Rc::clone(b),
            other: FunKind::Var(Rc::clone(a)),
            lower: true,
            frame: Subst::id(),
            reciprocal_at: None,
        });
        kinds.bounds.push(FunctionKindBound {
            owner: Rc::clone(a),
            other: FunKind::Var(Rc::clone(b)),
            lower: false,
            frame: Subst::id(),
            reciprocal_at: None,
        });
    }
    let comparisons = poly.subtypes.len();
    poly.subtypes = graph.basis(solver);
    added || trimmed || size(kinds) < before || poly.subtypes.len() < comparisons
}

/// A frame needs to carry a definition only when a possible range can read
/// the definition's binder. Private kinds receive ranges through recorded
/// edges. An externally observed kind may receive a range at its own binders.
fn trim_unread_kind_definitions(
    kinds: &mut FunctionKindScheme,
    observed: &HashSet<FunKindVarId>,
) -> bool {
    use crate::ccl::{free_names, subst::Mapping, ty::FunKind};

    if !kinds.bounds.iter().any(|bound| bound.frame.has_lets()) {
        return false;
    }
    let declared: HashSet<_> = kinds.parameters.iter().map(|kind| kind.uid).collect();
    let mut exposed = observed.clone();
    exposed.extend(kinds.bindings.iter().map(|b| b.kind.uid));
    for kind in &kinds.parameters {
        if let Some(owner) = kind.binders_of() {
            exposed.extend([kind.uid, owner.uid]);
        }
    }
    let mut collect = visit_handles(1, |held| {
        if let Held::FunKind(kind) = held {
            exposed.insert(kind.uid);
        }
    });
    let mut edges = HashMap::<FunKindVarId, Vec<_>>::new();
    for bound in &kinds.bounds {
        bound.frame.walk_held_metadata(&mut collect);
        edges.entry(bound.owner.uid).or_default().push(bound);
    }
    drop(collect);

    let image_reads = |frame: &Subst, name: &Name| {
        let through = |term| !free_names::among([name], term, POSSIBLE_READS).is_empty();
        frame.has_witnesses()
            || frame.parts().0.values().any(|image| match image {
                Mapping::Rename(target) => target == name,
                Mapping::Let(term) => through(term.term()),
                Mapping::Discharge(term) | Mapping::Join(Some(term), _) => through(term),
                Mapping::Join(None, _) => false,
            })
    };
    let mut memo = HashMap::<(FunKindVarId, Name), bool>::new();
    let mut read = |source: &Rc<FunKindVar>, name: &Name| {
        *memo.entry((source.uid, name.clone())).or_insert_with(|| {
            let mut pending = vec![source];
            let mut seen = HashSet::new();
            while let Some(kind) = pending.pop() {
                if !kind.telescope.contains(name) || !seen.insert(kind.uid) {
                    continue;
                }
                if exposed.contains(&kind.uid) || !declared.contains(&kind.uid) {
                    return true;
                }
                for edge in edges.get(&kind.uid).into_iter().flatten() {
                    match &edge.other {
                        FunKind::Var(source) => {
                            if image_reads(&edge.frame, name) {
                                return true;
                            }
                            pending.push(source);
                        }
                        other if !other.witnesses().is_empty() => return true,
                        _ => {}
                    }
                }
            }
            false
        })
    };
    let unused: Vec<HashSet<_>> = kinds
        .bounds
        .iter()
        .map(|bound| {
            let FunKind::Var(source) = &bound.other else {
                return HashSet::new();
            };
            bound
                .frame
                .let_binders()
                .filter(|name| !read(source, name))
                .cloned()
                .collect()
        })
        .collect();
    let mut changed = false;
    for (bound, unused) in kinds.bounds.iter_mut().zip(unused) {
        if let std::borrow::Cow::Owned(frame) = bound.frame.omit_let_binders(&unused) {
            bound.frame = frame;
            changed = true;
        }
    }
    #[expect(clippy::mutable_key_type, reason = "kind bounds are detached")]
    let mut seen = HashSet::new();
    kinds.bounds.retain(|bound| seen.insert(bound.clone()));
    changed
}

/// A private component can leave when its retained boundary supplies the pin
/// and all range constraints. Names of the component's witnesses must remain unread.
/// A common upper component can use universal ranges at its shared pin.
fn discard_unobserved_kind_components(
    kinds: &mut FunctionKindScheme,
    observed: &HashSet<FunKindVarId>,
    anonymous_join_kinds: &HashMap<FunKindVarId, BTreeSet<FunKindVarId>>,
    required_anchors: &HashMap<FunKindVarId, Vec<FunKindVarId>>,
    captures: &HashSet<FunKindVarId>,
    observes_binding: impl Fn(TypeParamId) -> bool,
) -> HashSet<FunKindVarId> {
    use crate::ccl::ty::FunKind;
    let declarations: HashMap<_, _> = kinds.parameters.iter().map(|k| (k.uid, k)).collect();
    let mut related = BTreeSet::new();
    let mut ranges = HashSet::new();
    let mut frames = HashMap::<_, Vec<_>>::new();
    for bound in &kinds.bounds {
        if let FunKind::Var(other) = &bound.other {
            if declarations.contains_key(&bound.owner.uid) && declarations.contains_key(&other.uid)
            {
                if !required_anchors.is_empty() && !bound.frame.is_id() {
                    for id in [bound.owner.uid, other.uid] {
                        frames.entry(id).or_default().push(&bound.frame);
                    }
                }
                related.insert((bound.owner.uid, other.uid));
                continue;
            }
            if !declarations.contains_key(&other.uid)
                && captures.contains(&other.uid)
                && !observed.contains(&other.uid)
                && bound.frame.is_id()
            {
                continue;
            }
            ranges.insert(other.uid);
        }
        ranges.insert(bound.owner.uid);
    }
    let mut observed = observed.clone();
    observed.extend(required_anchors.values().flatten().copied());
    observed.extend(
        kinds
            .bindings
            .iter()
            .filter(|binding| observes_binding(binding.parameter))
            .map(|binding| binding.kind.uid),
    );
    observed.extend(
        kinds
            .parameters
            .iter()
            .filter(|kind| kind.has_quantified_names())
            .map(|kind| kind.uid),
    );
    let pin_edges = related.clone();
    related.extend(declarations.keys().map(|&id| (id, id)));
    for kind in &kinds.parameters {
        if let Some(owner) = kind.binders_of() {
            if declarations.contains_key(&owner.uid) {
                related.insert((kind.uid, owner.uid));
            } else if !captures.contains(&owner.uid) || observed.contains(&owner.uid) {
                ranges.insert(kind.uid);
            }
        }
    }
    let mut neighbors = HashMap::<_, BTreeSet<_>>::new();
    for (a, b) in related {
        neighbors.entry(a).or_default().insert(b);
        neighbors.entry(b).or_default().insert(a);
    }

    // Retained frames and binder owners can make private kinds observable.
    // Recompute the private components until those dependencies close.
    let removed = loop {
        let private = |id| !observed.contains(&id) && !ranges.contains(&id);
        let mut edges = BTreeSet::new();
        for (&id, adjacent) in &neighbors {
            if private(id) {
                edges.insert((id, id));
                edges.extend(adjacent.iter().filter(|&&n| private(n)).map(|&n| (id, n)));
            }
        }
        let mut removed = HashSet::new();
        let retained_pin_classes = std::cell::OnceCell::new();
        for component in kind_components(&edges) {
            let boundary: BTreeSet<_> = component
                .iter()
                .flat_map(|id| &neighbors[id])
                .filter(|&&id| !private(id))
                .copied()
                .collect();
            let neighbor = boundary.first().copied();
            // The aliases in a component must agree on a single boundary kind.
            let mut anchors = component
                .iter()
                .filter_map(|id| required_anchors.get(id))
                .flatten()
                .copied();
            if let Some(anchor) = anchors.next() {
                if boundary.len() != 1
                    || neighbor != Some(anchor)
                    || anchors.any(|next| next != anchor)
                {
                    continue;
                }
                let scope = &declarations[&anchor].telescope;
                let accepts_anchor = |id: &FunKindVarId| {
                    scope
                        .iter()
                        .all(|name| declarations[id].telescope.contains(name))
                        && frames.get(id).into_iter().flatten().all(|frame| {
                            frame.is_term_substitution() && frame.binders_in(scope).is_id()
                        })
                };
                if !component.iter().all(accepts_anchor) {
                    // Only the aliases need the anchor itself. A private upper
                    // bound can accept all their ranges even if it cannot name
                    // the anchor's indices.
                    let (aliases, upper): (Vec<_>, Vec<_>) = component
                        .iter()
                        .copied()
                        .partition(|id| required_anchors.contains_key(id));
                    if !aliases.iter().all(accepts_anchor)
                        || !private_upper_kind_component(kinds, &upper, |_| true)
                    {
                        continue;
                    }
                }
            }
            if boundary.len() > 1 {
                // An unused common upper kind can choose universal ranges at
                // every witness position. Its boundary must already agree on
                // the pin and arity, including after we remove this component.
                let classes = retained_pin_classes.get_or_init(|| {
                    kind_component_index(
                        &pin_edges
                            .iter()
                            .filter(|(a, b)| !private(*a) && !private(*b))
                            .copied()
                            .collect(),
                    )
                });
                let pin_supplied = neighbor
                    .and_then(|id| classes.get(&id))
                    .is_some_and(|class| boundary.iter().all(|id| classes.get(id) == Some(class)));
                let join_supplied = component.iter().any(|id| {
                    anonymous_join_kinds
                        .get(id)
                        .is_some_and(|inputs| boundary.iter().all(|kind| inputs.contains(kind)))
                });
                if (pin_supplied || join_supplied)
                    && private_upper_kind_component(kinds, &component, |bound| {
                        pin_supplied || (bound.frame.is_id() && bound.reciprocal_at.is_none())
                    })
                {
                    removed.extend(component);
                }
                continue;
            }
            let pin = component.iter().fold(KindPin::Unpinned, |pin, id| {
                pin.join(declarations[id].quantified_pin())
            });
            if pin != KindPin::Conflict
                && neighbor.is_none_or(|id| {
                    let required = declarations[&id].quantified_pin();
                    pin.clone().join(required.clone()) == required
                })
            {
                removed.extend(component);
            }
        }
        let before = observed.len();
        let mut observe = visit_handles(1, |held| {
            if let Held::FunKind(k) = held {
                observed.insert(k.uid);
            }
        });
        for bound in &kinds.bounds {
            if !removed.contains(&bound.owner.uid)
                && !matches!(&bound.other, FunKind::Var(k) if removed.contains(&k.uid))
            {
                bound.frame.walk_held_metadata(&mut observe);
            }
        }
        for k in &kinds.parameters {
            if !removed.contains(&k.uid)
                && let Some(owner) = k.binders_of()
            {
                observe.held(Held::FunKind(Rc::clone(owner)));
            }
        }
        drop(observe);
        if observed.len() == before {
            break removed;
        }
    };
    kinds.bounds.retain(|b| {
        !removed.contains(&b.owner.uid)
            && !matches!(&b.other, FunKind::Var(k) if removed.contains(&k.uid))
    });
    kinds.parameters.retain(|k| !removed.contains(&k.uid));
    removed
}

/// The component has no pin of its own, every crossing range constraint
/// contributes inward, and no binder owner crosses the boundary.
/// A replayed join additionally requires the exact recorded incidences it supplies.
fn private_upper_kind_component(
    kinds: &FunctionKindScheme,
    component: &[FunKindVarId],
    accepts: impl Fn(&FunctionKindBound) -> bool,
) -> bool {
    use crate::ccl::ty::FunKind;
    let private: HashSet<_> = component.iter().copied().collect();
    kinds.bounds.iter().all(|bound| match &bound.other {
        FunKind::Var(other) => {
            let (owner_inside, other_inside) = (
                private.contains(&bound.owner.uid),
                private.contains(&other.uid),
            );
            let (lower_inside, upper_inside) = if bound.lower {
                (other_inside, owner_inside)
            } else {
                (owner_inside, other_inside)
            };
            (!lower_inside && !upper_inside) || (upper_inside && accepts(bound))
        }
        _ => !private.contains(&bound.owner.uid),
    }) && kinds.parameters.iter().all(|kind| {
        let inside = private.contains(&kind.uid);
        (!inside || kind.quantified_pin() == KindPin::Unpinned)
            && kind
                .binders_of()
                .is_none_or(|owner| inside == private.contains(&owner.uid))
    })
}

/// In a kind class with no witness ranges, edges only connect the kinds that must agree.
/// A chain through the kinds still read by the scheme preserves the class.
fn pin_basis(
    edges: BTreeSet<(FunKindVarId, FunKindVarId)>,
    observed: impl Fn(FunKindVarId) -> bool,
) -> (HashSet<FunKindVarId>, Vec<(FunKindVarId, FunKindVarId)>) {
    let mut removed = HashSet::new();
    let mut basis = Vec::new();
    for mut component in kind_components(&edges) {
        component.sort_unstable();
        let mut previous = None;
        for kind in component {
            if observed(kind) {
                if let Some(prior) = previous.replace(kind) {
                    basis.push((prior, kind));
                }
            } else {
                removed.insert(kind);
            }
        }
    }
    (removed, basis)
}

fn kind_components(edges: &BTreeSet<(FunKindVarId, FunKindVarId)>) -> Vec<Vec<FunKindVarId>> {
    let kinds: Vec<_> = edges
        .iter()
        .flat_map(|&(a, b)| [a, b])
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let index: HashMap<_, _> = kinds.iter().enumerate().map(|(i, &id)| (id, i)).collect();
    let mut neighbors = vec![Vec::new(); kinds.len()];
    for &(a, b) in edges {
        let (a, b) = (index[&a], index[&b]);
        neighbors[a].push(b);
        neighbors[b].push(a);
    }
    crate::util::strongly_connected(&neighbors)
        .into_iter()
        .map(|component| component.into_iter().map(|i| kinds[i]).collect())
        .collect()
}

fn kind_component_index(
    edges: &BTreeSet<(FunKindVarId, FunKindVarId)>,
) -> HashMap<FunKindVarId, usize> {
    kind_components(edges)
        .into_iter()
        .enumerate()
        .flat_map(|(i, component)| component.into_iter().map(move |id| (id, i)))
        .collect()
}

/// Project flows that leave the capability intact, carrying the last call site along each path.
/// A filter that changes admission and any other judgment retain the variables they read.
fn minimize_capability_relations(poly: &mut PolyType) -> bool {
    use crate::ccl::capabilities::Filter;
    type Id = CapabilityVarId;
    if poly.capability_scheme.is_empty() {
        return false;
    }
    let mut caps = std::mem::take(&mut poly.capability_scheme);
    let before = caps.premises.len() + caps.orderings.len();
    let mut observed = HashSet::<Id>::new();
    let mut proofs = HashMap::new();
    let mut observe = visit_handles(1, |held| match held {
        Held::Capability(v) => {
            observed.insert(v.uid);
        }
        Held::Ordering(r) => {
            *proofs.entry(r.ordering().unwrap().id).or_insert(0) += 1;
        }
        _ => {}
    });
    poly.walk_held(&mut observe);
    for r in &caps.orderings {
        r.walk_held(&mut observe);
    }
    let declarations: HashMap<_, _> = caps
        .parameters
        .iter()
        .map(|v| (v.uid, Rc::clone(v)))
        .collect();
    let mut arcs = BTreeSet::new();
    let preserves_item = |flow: &CapabilityFlow| {
        flow.filter
            == (Filter {
                at: flow.filter.at,
                ..Filter::default()
            })
            && declarations.contains_key(&flow.source.uid)
            && declarations.contains_key(&flow.target.uid)
    };
    for p in &caps.premises {
        match p {
            CapabilityPremise::Flows(flow) if preserves_item(flow) => {
                arcs.insert((flow.source.uid, flow.target.uid, flow.filter.at));
            }
            // This freezes a variable's generators. If only their flows
            // remain observable, the projected flows already carry them.
            CapabilityPremise::Defined { .. } => {}
            p => p.walk_held(&mut observe),
        }
    }
    drop(observe);
    let IdentityProjection { removed, arcs, .. } = project_identity_graph(
        declarations.keys().copied(),
        arcs,
        HashSet::new(),
        observed,
        Connectivity::Directed,
        |id| &declarations[&id].telescope,
        |before, after| after.or(before),
    );
    caps.parameters.retain(|v| !removed.contains(&v.uid));
    caps.premises.retain(|p| match p {
        CapabilityPremise::Flows(flow) => !preserves_item(flow),
        CapabilityPremise::Defined { owner, .. } => !removed.contains(&owner.uid),
        _ => true,
    });
    for (a, b, at) in arcs {
        caps.premises.push(CapabilityPremise::Flows(CapabilityFlow {
            source: Rc::clone(&declarations[&a]),
            target: Rc::clone(&declarations[&b]),
            filter: Filter {
                at,
                ..Filter::default()
            },
        }));
    }
    caps.premises.sort_by(CapabilityPremise::cmp_for_scheme);
    caps.premises.dedup();
    // A declaration also counts as one occurrence. After its last use
    // disappears, a closed non-ordering effect needs no proof at a call.
    caps.orderings.retain(|r| {
        let order = r.ordering().expect("an ordering declaration");
        proofs.get(&order.id) != Some(&1) || !order.capabilities.cannot_order_statically()
    });
    let changed = !removed.is_empty() || caps.premises.len() + caps.orderings.len() < before;
    poly.capability_scheme = caps;
    changed
}

#[derive(Clone, Copy)]
enum Connectivity {
    Directed,
    DirectedAndUndirected,
}

struct IdentityProjection<K, L> {
    blocked: HashSet<K>,
    removed: HashSet<K>,
    arcs: Vec<(K, K, L)>,
}

/// Project an identity-framed graph onto its observed vertices. A private vertex can be
/// removed when its incidence has a no-larger generating set. Edges may carry a composable
/// label whose default is the identity. Kind edges also impose undirected pin connectivity.
fn project_identity_graph<'scope, K, L>(
    vertices: impl IntoIterator<Item = K>,
    arcs: BTreeSet<(K, K, L)>,
    mut blocked: HashSet<K>,
    observed: HashSet<K>,
    connectivity: Connectivity,
    scope: impl Fn(K) -> &'scope Telescope,
    compose: impl Fn(L, L) -> L,
) -> IdentityProjection<K, L>
where
    K: Copy + Ord + std::hash::Hash,
    L: Copy + Default + Ord,
{
    let identity = L::default();
    let mut below = HashMap::<K, BTreeSet<(K, L)>>::new();
    let mut above = HashMap::<K, BTreeSet<(K, L)>>::new();
    for (a, b, label) in arcs {
        if a != b {
            below.entry(b).or_default().insert((a, label));
            above.entry(a).or_default().insert((b, label));
        }
    }
    let mut pending: Vec<_> = blocked.iter().copied().collect();
    while let Some(id) = pending.pop() {
        for &(next, _) in below.get(&id).into_iter().chain(above.get(&id)).flatten() {
            if blocked.insert(next) {
                pending.push(next);
            }
        }
    }
    let mut vertices: Vec<_> = vertices
        .into_iter()
        .filter(|id| !blocked.contains(id))
        .collect();
    vertices.sort_unstable();
    let eligible: HashSet<_> = vertices
        .iter()
        .copied()
        .filter(|id| !observed.contains(id))
        .collect();
    let mut work: BTreeSet<_> = eligible.iter().copied().collect();
    let mut removed = HashSet::new();
    while let Some(id) = work.pop_first() {
        let ins = below.get(&id).cloned().unwrap_or_default();
        let outs = above.get(&id).cloned().unwrap_or_default();
        if ins.is_empty() || outs.is_empty() {
            if matches!(connectivity, Connectivity::DirectedAndUndirected)
                && ins.len() + outs.len() > 1
            {
                continue;
            }
        } else {
            let through = scope(id);
            let fits = |end| scope(end).iter().all(|name| through.contains(name));
            if ins.len().saturating_mul(outs.len()) > ins.len() + outs.len()
                || (ins.iter().any(|&(a, _)| !fits(a)) && outs.iter().any(|&(b, _)| !fits(b)))
            {
                continue;
            }
            // The capability solver discards self-flows. Keep a relay that can bring an
            // item back to the same variable at a different site.
            if ins.iter().any(|&(a, before)| {
                outs.iter()
                    .any(|&(b, after)| a == b && compose(before, after) != identity)
            }) {
                continue;
            }
        }
        removed.insert(id);
        below.remove(&id);
        above.remove(&id);
        for &(a, before) in &ins {
            above.entry(a).or_default().remove(&(id, before));
            for &(b, after) in &outs {
                if a != b {
                    let label = compose(before, after);
                    above.entry(a).or_default().insert((b, label));
                    below.entry(b).or_default().insert((a, label));
                }
            }
        }
        for &(b, after) in &outs {
            below.entry(b).or_default().remove(&(id, after));
        }
        work.extend(
            ins.iter()
                .chain(&outs)
                .map(|&(id, _)| id)
                .filter(|n| eligible.contains(n) && !removed.contains(n)),
        );
    }
    vertices.retain(|id| !removed.contains(id));
    let index: HashMap<_, _> = vertices
        .iter()
        .enumerate()
        .map(|(i, id)| (*id, i))
        .collect();
    let (identity_arcs, other_arcs): (Vec<_>, Vec<_>) = above
        .into_iter()
        .flat_map(|(a, bs)| bs.into_iter().map(move |(b, label)| (a, b, label)))
        .filter(|(a, b, _)| index.contains_key(a) && index.contains_key(b))
        .partition(|&(a, b, label)| label == identity && scope(a).iter().eq(scope(b).iter()));
    let arcs = directed_basis(
        vertices.len(),
        identity_arcs
            .into_iter()
            .map(|(a, b, _)| ((index[&a], index[&b]), (None, None)))
            .collect(),
    )
    .into_iter()
    .map(|(a, b, _)| (vertices[a], vertices[b], identity))
    .chain(other_arcs)
    .collect();
    IdentityProjection {
        blocked,
        removed,
        arcs,
    }
}

/// Replace local inference variables by the type families they quantify. A
/// parameter's index types are the types of its lexical binders.
struct Project<'s> {
    join_outputs: HashSet<InferVarId>,
    solver: &'s mut Solver,
    cutoff: Level,
    definition: &'s Telescope,
    omitted_indices: &'s HashSet<Name>,
    reduction: &'s Reduction,
    local_names: HashSet<Name>,
    parameters: Vec<crate::ccl::ty::PolyParam>,
    values: HashMap<InferVarId, Type>,
    placing: HashSet<InferVarId>,
    proof_indices: HashMap<super::traits::TraitObligationId, usize>,
    kind_formals: HashMap<FunKindVarId, Rc<FunKindVar>>,
    captured_kind_binders: HashMap<FunKindVarId, Rc<FunKindVar>>,
    capability_formals: HashMap<CapabilityVarId, Rc<CapabilityVar>>,
    ordering_formals: HashMap<u32, Requirement>,
    capability_scheme: CapabilityScheme,
    function_kinds: FunctionKindScheme,
    result_barriers: Vec<crate::ccl::ty::ResultBarrier>,
    memo: crate::ccl::ccl_utils::PredMemo,
    names: HeldNames,
}

/// A copied kind can use its original declaration when both views have the
/// same witness names and the graph compares their ranges in both directions.
fn equal_kind_views(solver: &Solver, a: &FunKindVar, b: &FunKindVar) -> bool {
    let records = |a: &FunKindVar, b: &FunKindVar, lower| {
        kind_bounds(solver, a, true).any(|(direction, other, frame)| {
            direction == lower
                && frame.is_id()
                && matches!(other, crate::ccl::ty::FunKind::Var(k) if k.uid == b.uid)
        })
    };
    [false, true]
        .into_iter()
        .all(|lower| records(a, b, lower) || records(b, a, !lower))
}

fn indexed_parameter(
    name: impl Into<smol_str::SmolStr>,
    level: Level,
    binders: &[(Name, Type)],
) -> crate::ccl::ty::PolyParam {
    use crate::ccl::ty::{PolyParam, TypeKind};

    let domains: Vec<_> = binders.iter().map(|(_, ty)| ty.clone()).collect();
    let param = TypeParam::opened_family(name, level, None, None, domains.clone())
        .with_index_names(binders.iter().map(|(name, _)| name.clone()));
    PolyParam {
        param,
        kind: if domains.is_empty() {
            TypeKind::Type
        } else {
            TypeKind::family(domains, None)
        },
        bound_at: None,
        lower: Vec::new(),
        upper: Vec::new(),
    }
}

fn parameter_at_indices(parameter: Rc<TypeParam>, binders: Vec<(Name, Type)>) -> Type {
    if binders.is_empty() {
        return Type::Param(parameter);
    }
    let args = binders
        .into_iter()
        .map(|(name, ty)| HeldTerm::new(crate::ccl::Expr::var(name).with_ty(ty)))
        .collect();
    Type::FamilyApp(crate::ccl::ty::FamilyApp::new(parameter, args))
}

impl Project<'_> {
    fn ty(&mut self, ty: &Type) -> Type {
        let mut result = ty.clone();
        result.rewrite_held(self);
        result
    }

    fn binder(&mut self, name: &Name) -> Type {
        let domain = self
            .solver
            .binder_domains
            .get(name)
            .unwrap_or_else(|| panic!("no type recorded for scheme binder {name:?}"))
            .clone();
        self.ty(&domain)
    }

    fn kind(&mut self, k: &Rc<FunKindVar>) -> Rc<FunKindVar> {
        if k.is_quantified() || k.level(self.solver) <= self.cutoff {
            return Rc::clone(k);
        }
        if let Some(formal) = self.kind_formals.get(&k.uid) {
            return Rc::clone(formal);
        }
        if let Some(owner) = k.binders_of()
            && !owner.is_quantified()
            && owner.level(self.solver) > self.cutoff
            && k.telescope.iter().eq(owner.telescope.iter())
            && k.shared_binders_owner(self.solver).uid == owner.uid
            && owner.stamped(self.solver).join(k.stamped(self.solver)) == owner.stamped(self.solver)
            && equal_kind_views(self.solver, k, owner)
        {
            let formal = self.kind(owner);
            self.kind_formals.insert(k.uid, Rc::clone(&formal));
            return formal;
        }
        // A shallower view can still bind this kind's witnesses. Its namespace
        // is captured even when the kind supplying those names is local.
        let owner = k
            .binders_of()
            .map(|o| self.kind(o))
            .or_else(|| self.captured_kind_binders.get(&k.uid).cloned());
        // These pins are fully determined and have no witness ranges to replay.
        let pin = match k.resolved_in(self.solver) {
            pin @ (KindPin::Plain | KindPin::Compute) => pin,
            _ => k.stamped(self.solver),
        };
        let formal = FunKindVar::quantified(
            self.cutoff + 1,
            k.telescope.clone(),
            pin,
            k.named_binder_ids(self.solver),
            owner,
        );
        self.kind_formals.insert(k.uid, Rc::clone(&formal));
        self.function_kinds.parameters.push(Rc::clone(&formal));
        formal
    }

    fn capability(&mut self, c: &Rc<CapabilityVar>) -> Rc<CapabilityVar> {
        if c.is_quantified() || c.level(self.solver) <= self.cutoff {
            return Rc::clone(c);
        }
        if let Some(formal) = self.capability_formals.get(&c.uid) {
            return Rc::clone(formal);
        }
        let formal =
            CapabilityVar::declare(self.cutoff + 1, c.telescope.clone(), Default::default());
        self.capability_formals.insert(c.uid, Rc::clone(&formal));
        self.capability_scheme.parameters.push(Rc::clone(&formal));
        formal
    }

    /// Recover the lexical source of a variable read under a stored refinement.
    /// Its element index scopes an occurrence of the source family. Any constraints
    /// on that occurrence are still projected under their original frames.
    fn element_source(&mut self, original: &Rc<InferVar>) -> Option<Replacement> {
        let mut variable = Rc::clone(original);
        let mut into = Subst::id();
        while scheme_indices(&variable, self.definition, self.omitted_indices)
            .any(|name| name.elem_index().is_some())
        {
            let (source, step) = element_view(self.solver, &variable)?;
            if source.level(self.solver) <= self.cutoff || self.placing.contains(&source.uid) {
                return None;
            }
            into = Subst::then_in(self.solver, &step, &into, &source.telescope);
            variable = source;
        }
        (variable.uid != original.uid
            && self.reduction.can_place(
                self.solver,
                self.cutoff,
                self.definition,
                original.uid,
                &variable,
            ))
        .then_some(Replacement { variable, into })
    }

    fn at_source(&mut self, replacement: Replacement) -> Type {
        let ty = self.variable(&replacement.variable);
        let mut into = replacement
            .into
            .omit_let_binders(self.omitted_indices)
            .into_owned();
        into.rewrite_held_payloads(self);
        into.apply_type_in(self.solver, &ty)
    }

    fn variable(&mut self, variable: &Rc<InferVar>) -> Type {
        if let Some(ty) = self.reduction.term_type_witnesses.get(&variable.uid) {
            return ty.clone();
        }
        if let Some(value) = self.values.get(&variable.uid) {
            return value.clone();
        }
        if let Some(replacement) = self.reduction.representatives.get(&variable.uid).cloned() {
            return self.at_source(replacement);
        }
        assert!(
            self.placing.insert(variable.uid),
            "a lexical index type must not read a variable bound under that index: {:?} under {:?}",
            variable.uid,
            variable.telescope,
        );
        if let Some(source) = self.element_source(variable) {
            let value = self.at_source(source);
            self.placing.remove(&variable.uid);
            self.values.insert(variable.uid, value.clone());
            return value;
        }
        let mut indices = HashSet::new();
        let scope: Vec<_> = scheme_indices(variable, self.definition, self.omitted_indices)
            .filter(|n| {
                // An opaque name is in scope for the whole body and is entered again
                // at its let. Both entries denote the same value, under one index.
                // A variable standing for a binder's type cannot be indexed by a
                // value whose domain is the variable itself.
                indices.insert(*n)
                    && !matches!(self.solver.binder_domains.get(n), Some(Type::Infer(domain))
                        if self.reduction.representative(domain).uid == variable.uid)
            })
            .cloned()
            .collect();
        // An index type can itself read earlier values after projection. Use
        // the same transitive typed telescope as a lexical comparison does.
        let (binders, _) = self.premise_scope(scope.into_iter().rev(), &HashSet::new());
        let spelling = if self.join_outputs.contains(&variable.uid) {
            "_::Output".to_string()
        } else {
            format!("T{}", self.parameters.len() + 1)
        };
        let declaration = indexed_parameter(spelling, self.cutoff + 1, &binders);
        let parameter = Rc::clone(&declaration.param);
        self.parameters.push(declaration);
        let function_kind = self.kind(variable.fun_kind());
        let scopes = variable.witness_scopes(self.solver).to_vec();
        let witness_scopes = scopes
            .into_iter()
            .filter_map(|s| {
                use crate::ccl::infer_var::WitnessScope;
                if !s.may_bind_any(self.solver) {
                    return None;
                }
                Some(match s {
                    WitnessScope::Kind(kind) => WitnessScope::Kind(self.kind(&kind)),
                    WitnessScope::Binders(_) => s,
                })
            })
            .collect();
        self.function_kinds.bindings.push(TypeParameterBinding {
            parameter: parameter.id,
            kind: function_kind,
            witness_scopes,
        });
        if let Some(private) = variable.opaque() {
            self.result_barriers.push(crate::ccl::ty::ResultBarrier {
                parameter: parameter.id,
                private: Rc::clone(private),
            });
        }
        let ty = parameter_at_indices(parameter, binders);
        self.values.insert(variable.uid, ty.clone());
        self.placing.remove(&variable.uid);
        ty
    }

    fn declared_assoc_bound(
        &mut self,
        bound: &super::traits::DeclaredAssocBound,
    ) -> Option<ProjectedAssocBound> {
        let mut kinds = HashSet::new();
        for (kind, pin) in &bound.kinds {
            let formal = self.kind_formals.get(&kind.uid)?;
            if formal.quantified_pin() != *pin
                || formal.has_quantified_names()
                || formal.binders_of().is_some()
                || !kinds.insert(formal.uid)
            {
                return None;
            }
        }
        if !bound
            .capabilities
            .parameters
            .iter()
            .all(|c| self.capability_formals.contains_key(&c.uid))
        {
            return None;
        }
        let mut original = HashSet::new();
        let mut parameters = HashSet::new();
        let mut complete = true;
        bound.ty.walk_held(&mut visit_handles(1, |held| {
            if let Held::Infer(v) = held
                && original.insert(v.uid)
            {
                complete &= !self.reduction.contains(&v)
                    && self
                        .values
                        .get(&v.uid)
                        .and_then(Type::applied_parameter)
                        .is_some_and(|(p, _)| parameters.insert(p.id));
            }
        }));
        complete.then(|| {
            let mut capabilities = bound.capabilities.clone();
            capabilities.rewrite_held(self);
            ProjectedAssocBound {
                ty: self.ty(&bound.ty),
                parameters,
                kinds,
                capabilities,
            }
        })
    }

    fn subtype(
        &mut self,
        (lower, lower_frame): (&Type, &Subst),
        (upper, upper_frame): (&Type, &Subst),
        guard: Option<&Type>,
    ) -> Option<SubtypeRequirement> {
        // A barrier's lower bounds name its private binders. Keep their names in the
        // premise's context so re-emission checks against the same scope.
        let barrier = [lower, upper]
            .iter()
            .any(|ty| matches!(ty, Type::Infer(v) if v.is_barrier()));
        let mut lower_frame = lower_frame
            .omit_let_binders(self.omitted_indices)
            .into_owned();
        let mut upper_frame = upper_frame
            .omit_let_binders(self.omitted_indices)
            .into_owned();
        let lower_explicit = self.explicit_endpoint(lower, &mut lower_frame);
        let upper_explicit = self.explicit_endpoint(upper, &mut upper_frame);
        if !barrier && guard.is_none() {
            for (ty, anchor, frame) in [
                (lower, upper, &mut lower_frame),
                (upper, lower, &mut upper_frame),
            ] {
                // Transport the comparison back across the witness renaming.
                // Its closed endpoint is unchanged in the variable's scope.
                if !frame.is_id()
                    && anchor.is_closed_atom()
                    && let Type::Infer(variable) = ty
                    && frame.is_witness_relabeling(self.solver, variable)
                {
                    *frame = Subst::id();
                }
            }
        }
        let live = (lower, upper);
        let lower = self.ty(lower_explicit.as_ref().unwrap_or(lower));
        let upper = self.ty(upper_explicit.as_ref().unwrap_or(upper));
        lower_frame.rewrite_held_payloads(self);
        upper_frame.rewrite_held_payloads(self);
        if !barrier {
            use crate::ccl::free_names::possible_among_in_type;
            for (original, projected, frame) in [
                (live.0, &lower, &mut lower_frame),
                (live.1, &upper, &mut upper_frame),
            ] {
                // The live variable's telescope can include a local that
                // projection proved unread. Only a retained index or a
                // surviving use in the type still needs that scope exit.
                let joined: Vec<_> = frame
                    .unkeyed_joined_binders()
                    .filter(|name| !self.definition.contains(name))
                    .collect();
                if joined.is_empty() {
                    continue;
                }
                let live_reads = possible_among_in_type(joined.iter().copied(), original);
                let projected_reads = possible_among_in_type(joined.iter().copied(), projected);
                let unused: HashSet<_> = joined
                    .into_iter()
                    .filter(|name| {
                        !projected_reads.contains(name)
                            && (self.omitted_indices.contains(*name) || !live_reads.contains(name))
                    })
                    .cloned()
                    .collect();
                if !unused.is_empty() {
                    *frame = frame.without_binders(|name| unused.contains(name));
                }
            }
        }
        if !barrier
            && guard.is_none()
            && lower_frame.is_term_substitution()
            && upper_frame.is_term_substitution()
        {
            // A predicate's element index only has meaning inside the predicate.
            // If both operands enter that scope by the same rename, state the
            // premise under the original typed binders.
            if !lower_frame.is_id()
                && lower_frame == upper_frame
                && lower_frame.binders().all(|name| {
                    self.local_names.contains(name)
                        && lower_frame
                            .renamed(name)
                            .is_some_and(|target| target.elem_index().is_some())
                })
                && let Some(back) = lower_frame.invert()
            {
                let reads = [&lower, &upper].map(|ty| self.names.in_type(ty, EVERY_READ));
                if back
                    .binders()
                    .all(|index| reads.iter().all(|names| !names.contains(index)))
                {
                    return self.relation(lower, upper);
                }
            }
            let lower = lower_frame
                .copying(crate::ccl::Ids::Fresh)
                .apply_type_in(self.solver, &lower);
            let upper = upper_frame
                .copying(crate::ccl::Ids::Fresh)
                .apply_type_in(self.solver, &upper);
            return self.relation(lower, upper);
        }

        let guard = guard.map(|guard| self.ty(guard));
        let mut names = BTreeSet::new();
        for (ty, frame) in [(&lower, &lower_frame), (&upper, &upper_frame)] {
            names.extend(self.names.in_framed_type(ty, frame));
        }
        if let Some(guard) = &guard {
            names.extend(self.names.in_type(guard, EVERY_READ));
        }
        let identity = Subst::id();
        let values = self.premise_value_reads(
            [(&lower, &lower_frame), (&upper, &upper_frame)]
                .into_iter()
                .chain(guard.iter().map(|ty| (ty, &identity))),
        );
        let (binders, lexical) = self.premise_scope(names, &values);
        let mut relation = SubtypeRequirement::new(lower, upper);
        relation.context = Some(Box::new(SubtypeContext {
            lexical,
            binders,
            lower: lower_frame,
            upper: upper_frame,
            guard,
        }));
        Some(relation)
    }

    fn explicit_endpoint(&mut self, ty: &Type, frame: &mut Subst) -> Option<Type> {
        use crate::ccl::{Duplicate, ty::FunKind};
        frame.normalize_witness_operations(self.solver);
        // A settled name can cross a pure respelling before either endpoint is
        // quantified. Keep the frame whenever its witness still lacks a position.
        if let Type::WitnessRef(witness) = ty
            && let Some(target) = frame.respelling_target()
            && !target.is_quantified()
            && let Some(position) = target.binder_position(self.solver, witness)
            && target
                .arity(self.solver)
                .is_some_and(|arity| position < arity)
        {
            let renamed = frame.apply_witnesses(self.solver, ty);
            *frame = Subst::id();
            return Some(renamed);
        }
        let (kind, term) = frame.kind_elimination()?;
        let keys = crate::ccl::ty::CollectionProjection::keys(Rc::clone(term));
        let shape = term
            .ty
            .find_same_scope_bound(self.solver, false, |ty_shape| {
                let Type::Fun {
                    fun_kind: FunKind::Var(owner),
                    domain,
                    ..
                } = ty_shape.peel_refinements()
                else {
                    return None;
                };
                (owner.resolved_in(self.solver).is_data()
                    && same_projected_domain(self.solver, domain, owner, ty, kind))
                .then(|| ty_shape.clone())
            })?;
        // The upper collection type carries the known domain into uses of the projection.
        let term = if matches!(term.ty, Type::Infer(_)) {
            HeldTerm::derived(term.clone_preserving_ids().with_ty(shape), term)
        } else {
            Rc::clone(term)
        };
        *frame = Subst::id();
        Some(Type::CollectionProjection(keys.with_term(term)))
    }

    fn scope<'t>(&mut self, types: impl IntoIterator<Item = &'t Type>) -> Vec<(Name, Type)> {
        let names = types
            .into_iter()
            .flat_map(|ty| self.names.in_type(ty, EVERY_READ))
            .collect();
        self.scope_names(names)
    }

    fn scope_names(&mut self, names: BTreeSet<Name>) -> Vec<(Name, Type)> {
        self.premise_scope(names, &HashSet::new()).0
    }

    /// Find the definitions a refinement comparison may unfold. A projection or family
    /// application already gives the value at which it is read. Its equality is governed by
    /// its own type `let`s and frames.
    fn premise_value_reads<'t>(
        &mut self,
        endpoints: impl IntoIterator<Item = (&'t Type, &'t Subst)>,
    ) -> HashSet<Name> {
        let mut watched = HashSet::new();
        if self.solver.lexical_definitions.is_empty() {
            return watched;
        }
        let reads = crate::ccl::free_names::Reads {
            skip_type_arguments: true,
            ..crate::ccl::free_names::VALUE_READS
        };
        let mut work: Vec<_> = endpoints
            .into_iter()
            .flat_map(|(ty, frame)| frame.names_after(self.names.in_type(ty, reads)))
            .collect();
        while let Some(name) = work.pop() {
            if !self.local_names.contains(&name) || !watched.insert(name.clone()) {
                continue;
            }
            if let Some(definition) = self.solver.lexical_definitions.get(&name) {
                work.extend(self.names.read(definition.held(), reads).iter().cloned());
            }
        }
        watched
    }

    fn premise_scope(
        &mut self,
        names: impl IntoIterator<Item = Name>,
        values: &HashSet<Name>,
    ) -> (Vec<(Name, Type)>, Vec<TypeLetExit>) {
        #[derive(Default)]
        struct Scope {
            active: HashSet<Name>,
            entered: HashSet<Name>,
            binders: Vec<(Name, Type)>,
            lexical: Vec<TypeLetExit>,
        }

        fn enter(project: &mut Project<'_>, name: Name, values: &HashSet<Name>, scope: &mut Scope) {
            if scope.entered.contains(&name) || !project.local_names.contains(&name) {
                return;
            }
            assert!(
                scope.active.insert(name.clone()),
                "a lexical index cannot be recursively typed"
            );
            let domain = project.binder(&name);
            if values.contains(&name)
                && let Some(mut definition) = project
                    .solver
                    .lexical_definitions
                    .get(&name)
                    .map(|d| Rc::clone(d.held()))
            {
                project.held_term(&mut definition);
                for dependency in project.names.read(&definition, EVERY_READ).iter().cloned() {
                    if !scope.active.contains(&dependency) {
                        enter(project, dependency, values, scope);
                    }
                }
                scope.lexical.push((name.clone(), definition));
            }
            for dependency in project.names.in_type(&domain, EVERY_READ) {
                enter(project, dependency, values, scope);
            }
            scope.active.remove(&name);
            scope.entered.insert(name.clone());
            scope.binders.push((name, domain));
        }

        let mut scope = Scope::default();
        for name in names {
            enter(self, name, values, &mut scope);
        }
        (scope.binders, scope.lexical)
    }

    fn relation(&mut self, lower: Type, upper: Type) -> Option<SubtypeRequirement> {
        // A reflexive comparison needs no premise. In particular, the defining equality
        // of a refinement view can name an element scoped only by that refinement.
        if lower == upper
            || matches!(
                (&lower, &upper),
                (Type::CollectionProjection(_), Type::CollectionProjection(_))
            ) && super::constrain::projections_equal(self.solver, &lower, &upper)
        {
            return None;
        }
        // Both endpoints read the same local binders in the premise's scope.
        let names: BTreeSet<_> = [&lower, &upper]
            .into_iter()
            .flat_map(|ty| self.names.in_type(ty, EVERY_READ))
            .collect();
        let identity = Subst::id();
        let values = self.premise_value_reads([(&lower, &identity), (&upper, &identity)]);
        let (binders, lexical) = self.premise_scope(names, &values);
        let mut relation = SubtypeRequirement::new(lower, upper);
        if !binders.is_empty() {
            relation.context = Some(Box::new(SubtypeContext {
                lexical,
                binders,
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
        }
        Some(relation)
    }
}

/// Close names exposed by replacing a solver variable with its scheme representation.
/// A clause can be the last place to reveal a dependence on an earlier parameter.
fn close_projected_type(solver: &mut Solver, ty: &mut Type) -> bool {
    use crate::ccl::Ids;
    let (slot, closed) = match ty {
        Type::Fun {
            binder, codomain, ..
        } => {
            let closed = crate::ccl::subst::close_at_binder(solver, binder, codomain, Ids::Fresh);
            (&mut **codomain, closed)
        }
        Type::Family { binders, body } => {
            let names: Vec<_> = binders.iter().map(|(n, _)| n.clone()).collect();
            let closed = crate::ccl::subst::close_pi_binders(solver, &names, body, Ids::Fresh);
            (&mut **body, closed)
        }
        Type::DepTuple(components) => {
            let mut closed = components.clone();
            crate::ccl::subst::close_tuple_components(solver, &mut closed, Ids::Fresh);
            let closed = if crate::ccl::subst::components_read_earlier(&closed, POSSIBLE_READS) {
                Type::DepTuple(closed)
            } else {
                Type::tuple(crate::ccl::subst::tuple_of_components(
                    solver,
                    closed,
                    Ids::Fresh,
                ))
            };
            (ty, closed)
        }
        _ => return false,
    };
    if *slot == closed {
        return false;
    }
    *slot = closed;
    true
}

impl HeldRewriter for Project<'_> {
    fn type_node(&mut self, ty: &mut Type) -> bool {
        use crate::ccl::Ids;
        let bindings: Vec<_> = match ty {
            Type::Fun {
                binder: crate::ccl::FunBinder::Whole(name),
                domain,
                ..
            } => vec![(name.clone(), (**domain).clone())],
            Type::Fun {
                binder: crate::ccl::FunBinder::Parameters(names),
                domain,
                ..
            } if names.iter().all(Option::is_some)
                && matches!(domain.former(), Type::Tuple(_) | Type::DepTuple(_)) =>
            {
                crate::ccl::subst::binder_scope(
                    self.solver,
                    &crate::ccl::FunBinder::Parameters(names.clone()),
                    domain,
                    Ids::Fresh,
                )
            }
            Type::Family { binders, .. } | Type::DepTuple(binders) => binders
                .iter()
                .filter_map(|(name, domain)| Some((name.clone()?, domain.clone())))
                .collect(),
            _ => Vec::new(),
        };
        for (name, domain) in bindings {
            self.solver.binder_domains.entry(name).or_insert(domain);
        }
        false
    }

    fn finish_type(&mut self, ty: &mut Type) -> bool {
        use crate::ccl::FunKind;

        let closed = close_projected_type(self.solver, ty);
        // A plain collection and a computation have no witness ranges.
        // Once the declaration fixes one of these, the arrow can say so
        // directly. Independent reads of the kind remain in the graph.
        if let Type::Fun { fun_kind, .. } = ty
            && let FunKind::Var(k) = fun_kind
            && k.is_quantified()
            && !k.has_quantified_names()
        {
            *fun_kind = match k.quantified_pin() {
                KindPin::Plain => FunKind::Data(None),
                KindPin::Compute => FunKind::Compute,
                _ => return closed,
            };
            return true;
        }
        closed
    }

    fn type_variable(&mut self, ty: &Type) -> Option<Type> {
        let Type::Infer(v) = ty else { return None };
        (v.level(self.solver) > self.cutoff).then(|| self.variable(v))
    }

    fn fun_kind_variable(&mut self, k: &Rc<FunKindVar>) -> Option<Rc<FunKindVar>> {
        (!k.is_quantified() && k.level(self.solver) > self.cutoff).then(|| self.kind(k))
    }

    fn capability_variable(&mut self, c: &Rc<CapabilityVar>) -> Option<Rc<CapabilityVar>> {
        (!c.is_quantified() && c.level(self.solver) > self.cutoff).then(|| self.capability(c))
    }

    fn ordering(&mut self, r: &Requirement) -> Option<Requirement> {
        let order = r.ordering()?;
        if order.quantified {
            return None;
        }
        let identity = self
            .ordering_formals
            .entry(order.id)
            .or_insert_with(|| r.quantified_ordering(self.solver))
            .clone();
        let mut view = r.ordering_view(&identity, order.assumptions(self.solver));
        view.rewrite_ordering_parts(self);
        let order = view.ordering()?;
        let collection = order.projection_source();
        let subject = if let Some(collection) = collection {
            collection
        } else if matches!(
            order.iter.as_ref(),
            Some(Type::Fun {
                fun_kind: crate::ccl::FunKind::Compute | crate::ccl::FunKind::Data(None),
                ..
            })
        ) {
            // A function that binds no witnesses supplies its domain directly.
            &order.positions
        } else {
            return Some(view);
        };
        let names = self.names.in_type(subject, EVERY_READ);
        let values = self.premise_value_reads([(subject, &Subst::id())]);
        // A type index can become one of the premise's binders. A free read of
        // a local definition must keep that definition, as in a subtype premise.
        let (binders, lexical) = self.premise_scope(names, &values);
        if lexical.is_empty() {
            if let Some(collection) = collection {
                view.project_ordering_positions(self.solver, collection.clone(), binders);
            } else {
                view.bind_ordering_positions(self.solver, binders, subject.clone());
            }
        }
        Some(view)
    }

    fn obligation(&mut self, slot: &mut crate::ccl::expr::CallObligation) -> bool {
        let Some(o) = slot.get() else { return false };
        if o.method_level().is_some_and(|level| level <= self.cutoff) {
            // The enclosing scope selects this method for the captured receiver.
            return false;
        }
        let index = self
            .proof_indices
            .get(&o.uid)
            .expect("a call in a scheme's type must name its premise");
        *slot = crate::ccl::expr::CallObligation::Premise(*index);
        true
    }

    fn expression(&mut self, expr: &mut crate::ccl::Expr) -> bool {
        // Project the type already checked at this call. Its target is now known.
        super::super::solve::replace_selected_method(expr).is_some()
    }

    fn held_term(&mut self, held: &mut dyn crate::ccl::ty::TermHolder) -> bool {
        let memo = self.memo.clone();
        super::held::rewrite_held_term(&memo, held, |term| term.rewrite_held(self))
    }
}

/// The subtype basis can use a join's comparisons to prove other edges.
/// After the basis is chosen, the retained join supplies its own comparisons.
fn remove_replayed_join_comparisons(poly: &mut PolyType) -> bool {
    use crate::ccl::ty::cmp_type_for_term;

    let before = poly.subtypes.len();
    for premise in &poly.requires {
        if let Some(operands) = premise.join_alternatives()
            && let [(_, output)] = premise.assoc.as_slice()
        {
            poly.subtypes.retain(|bound| {
                bound.defines_family
                    || !join_replays_scope(bound.context.as_deref(), &premise.binders)
                    || cmp_type_for_term(&bound.upper, output).is_ne()
                    || !operands
                        .iter()
                        .any(|ty| cmp_type_for_term(&bound.lower, ty).is_eq())
            });
        }
    }
    before != poly.subtypes.len()
}

/// The join emits each alternative below its output in its own typed scope.
fn join_replays_scope(context: Option<&SubtypeContext>, binders: &[(Name, Type)]) -> bool {
    let Some(scope) = context else {
        return binders.is_empty();
    };
    scope.lexical.is_empty()
        && scope.guard.is_none()
        && scope.lower.is_id()
        && scope.upper.is_id()
        && same_binders(&scope.binders, binders)
}

fn same_binders(a: &[(Name, Type)], b: &[(Name, Type)]) -> bool {
    use crate::ccl::ty::cmp_type_for_term;

    a.len() == b.len()
        && a.iter().zip(b).all(|((name, ty), (binder, domain))| {
            name == binder && cmp_type_for_term(ty, domain).is_eq()
        })
}

/// A whole atom has no proper supertype. A range or a refinement can widen.
fn whole_atom(ty: &Type) -> bool {
    ty.is_closed_atom() && !matches!(ty, Type::UIntRange(_))
}

/// Subtypes of an atom have a common representation, and subtypes of
/// a closed tuple agree on its width and join componentwise. A shared
/// record bound, in contrast, can hide conflicting types of extra fields.
fn subtypes_always_join(upper: &Type) -> bool {
    match upper.peel_refinements() {
        Type::Tuple(parts) => parts.iter().all(subtypes_always_join),
        ty => ty.is_closed_atom(),
    }
}

/// Remove repeated alternatives in a Join. With no observed result it
/// suffices to prove that the actual alternatives can be joined.
fn reduce_join_alternatives(
    solver: &Solver,
    relations: &[SubtypeRequirement],
    in_scope: impl Fn(TypeParamId) -> bool,
    mut r: Rc<TraitRequirement>,
) -> Option<Rc<TraitRequirement>> {
    let Some(operands) = r.join_alternatives() else {
        return Some(r);
    };
    // The join, if it exists, is above each operand. A whole atom among
    // them therefore fixes the output. Keep the obligation to join.
    let fixed = matches!(r.assoc.as_slice(), [(_, output)] if whole_atom(output) && operands.contains(output));
    let mut distinct = Vec::new();
    for operand in operands {
        if !distinct.contains(&operand) {
            distinct.push(operand);
        }
    }
    if let [one] = distinct.as_slice() {
        return (!r.assoc.iter().all(|(_, output)| output == *one)).then_some(r);
    }
    if r.assoc.is_empty() || fixed {
        // Prove existence before projecting the operands. Replacing
        // them with a wider bound could hide a conflict in the actual join.
        let comparisons = || {
            relations.iter().filter(|relation| {
                relation
                    .pointwise_binders()
                    .is_some_and(|bs| bs.is_empty() || same_binders(bs, &r.binders))
            })
        };
        if let Some(&first) = distinct.first() {
            let upper = std::iter::once(first).chain(
                comparisons()
                    .filter(|bound| &bound.lower == first)
                    .map(|bound| &bound.upper),
            );
            if upper.filter(|ty| subtypes_always_join(ty)).any(|ty| {
                distinct[1..].iter().all(|&other| {
                    other == ty || comparisons().any(|b| &b.lower == other && &b.upper == ty)
                })
            }) {
                return None;
            }
        }
        let alternatives: Option<Vec<_>> = distinct
            .iter()
            .map(|ty| match ty {
                Type::Param(p) => Some(p),
                _ => None,
            })
            .collect();
        if let Some(alternatives) = alternatives {
            let mut upper: HashSet<_> = alternatives.iter().map(|p| p.id).collect();
            for alternative in alternatives {
                let above = solver.stated_param_supertypes_in(alternative, &in_scope);
                upper.retain(|p| above.contains(p));
                if upper.is_empty() {
                    break;
                }
            }
            if !upper.is_empty() {
                return None;
            }
        }
    }
    if distinct.len() < operands.len() {
        let reduced = distinct.into_iter().cloned().collect();
        Rc::make_mut(&mut r).args = vec![Type::Tuple(reduced)];
    }
    if fixed {
        Rc::make_mut(&mut r).assoc.clear();
    }
    Some(r)
}

fn compute_argument_domains(solver: &mut Solver, ty: &Type) -> Vec<Type> {
    use crate::ccl::{Ids, subst, ty::FunKind};

    let Type::Fun {
        binder,
        domain,
        fun_kind: FunKind::Compute,
        ..
    } = ty.former()
    else {
        return Vec::new();
    };
    if binder.parameter_count().is_none() {
        return vec![(**domain).clone()];
    }
    subst::binder_scope(solver, &subst::named_binder(binder), domain, Ids::Kept)
        .into_iter()
        .map(|(_, domain)| domain)
        .collect()
}

fn known_inhabited(ty: &Type) -> bool {
    match ty {
        Type::Base(_) => true,
        Type::UIntRange(end) => *end != 0,
        // A fixed array can repeat an inhabitant of its element type.
        Type::Fun {
            domain,
            codomain,
            fun_kind: crate::ccl::FunKind::Data(None),
            capabilities,
            ..
        } => {
            matches!(**domain, Type::UIntRange(_))
                && capabilities.known_set().is_some_and(|set| set.is_empty())
                && known_inhabited(codomain)
        }
        Type::Tuple(parts) => parts.iter().all(known_inhabited),
        Type::Record(fields) => fields.iter().all(|(_, ty)| known_inhabited(ty)),
        Type::History {
            history_kind: crate::ccl::HistoryKind::Overwrite,
            ..
        } => {
            let (_, value, _) = ty.history_parts().unwrap();
            known_inhabited(value)
        }
        _ => false,
    }
}

fn binds(binders: &[(Name, Type)], name: &Name, domain: &Type) -> bool {
    binders
        .iter()
        .any(|(binder, ty)| binder == name && crate::ccl::ty::cmp_type_for_term(ty, domain).is_eq())
}

fn bound_variable<'a>(term: &'a HeldTerm, binders: &[(Name, Type)]) -> Option<&'a Name> {
    let crate::ccl::TypedExprNode::Var(name) = &term.node else {
        return None;
    };
    binds(binders, name, &term.ty).then_some(name)
}

fn keys_of(domain: &Type, collection: &HeldTerm) -> bool {
    use crate::ccl::ty::{CollectionPart, cmp_typed_scheme_terms};
    matches!(domain, Type::CollectionProjection(keys)
        if keys.part == CollectionPart::Keys && cmp_typed_scheme_terms(&keys.term, collection).is_eq())
}

/// A read at a bound key witnesses that a collection's lookup result is inhabited.
fn lookup_value_scope<'a>(ty: &'a Type, binders: &[(Name, Type)]) -> Option<[&'a Name; 2]> {
    let Type::FamilyApp(app) = ty else {
        return None;
    };
    let (collection, key) = app.lookup_arguments()?;
    if !keys_of(&key.ty, collection) {
        return None;
    }
    Some([
        bound_variable(collection, binders)?,
        bound_variable(key, binders)?,
    ])
}

/// The requirement can be replayed from its type operands alone. A
/// refinement such as the result of r ^* r also carries the value r.
fn type_only_requirement(r: &TraitRequirement) -> bool {
    r.terms.is_empty() && r.effect_assoc.is_empty() && r.output_refinement.is_none()
}

fn is_inferred_scoped_trait(r: &TraitRequirement) -> bool {
    !r.binders.is_empty()
        && r.obligation_source.is_some()
        && type_only_requirement(r)
        && r.trait_.effect_assocs.is_empty()
}

/// An inferred proof independent of every quantified value can be
/// required once at the call. Unlike removing inhabited binders, this
/// can require an instance even when a quantified domain is empty.
fn strengthen_unused_trait_scopes(poly: &mut PolyType) -> bool {
    let mut names = HeldNames::default();
    let mut changed = false;
    for r in &mut poly.requires {
        if !is_inferred_scoped_trait(r) || r.written_at().is_some() {
            continue;
        }
        let reads = names.in_trait_operands(r, POSSIBLE_READS);
        if r.binders.iter().all(|(name, _)| !reads.contains(name)) {
            Rc::make_mut(r).binders.clear();
            changed = true;
        }
    }
    changed
}

fn member_indices(requirement: &TraitRequirement, names: &mut HeldNames) -> BTreeSet<Name> {
    let payloads = crate::ccl::free_names::Reads {
        capabilities: true,
        ..EVERY_READ
    };
    let mut reads: BTreeSet<_> = requirement
        .args
        .iter()
        .flat_map(|ty| names.in_type(ty, payloads))
        .collect();
    reads.extend(requirement.terms.iter().cloned());
    for (name, domain) in requirement.binders.iter().rev() {
        if reads.contains(name) {
            reads.extend(names.in_type(domain, payloads));
        }
    }
    reads
}

/// Type reductions can remove the last read of a value that selected a trait proof.
fn project_member_indices(
    solver: &mut Solver,
    poly: &mut PolyType,
    generated: &mut HashSet<TypeParamId>,
) -> bool {
    let mut names = HeldNames::default();
    let mut projected = HashMap::new();
    for requirement in &poly.requires {
        if requirement.written_at().is_some()
            || !requirement.effect_assoc.is_empty()
            || requirement.output_refinement.is_some()
        {
            continue;
        }
        let reads = std::cell::OnceCell::new();
        for (_, ty) in &requirement.assoc {
            let Type::FamilyApp(app) = ty else { continue };
            if !poly.is_member(&app.param)
                || !poly
                    .params
                    .iter()
                    .any(|p| p.param.id == app.param.id && has_no_stated_bound(p))
                || !at_declared_indices(&app.param, &app.args, &requirement.binders)
            {
                continue;
            }
            let reads = reads.get_or_init(|| member_indices(requirement, &mut names));
            if app
                .param
                .index_names()
                .iter()
                .any(|name| !reads.contains(name))
            {
                projected.insert(app.param.id, reads.clone());
            }
        }
    }
    if projected.is_empty() {
        return false;
    }
    project_family_indices(solver, poly, generated, |_, id, binders| {
        let reads = projected.get(&id)?;
        Some(
            binders
                .iter()
                .filter(|(name, _)| reads.contains(name))
                .cloned()
                .collect(),
        )
    })
}

/// A negative input and a quantifier over its keys can name one bounded type.
/// Its private domain and witness kind then occur only in the bound.
fn project_shared_input(
    solver: &mut Solver,
    definition: &Telescope,
    cutoff: Level,
    generated: &HashSet<TypeParamId>,
    poly: &mut PolyType,
) -> bool {
    use crate::ccl::ty::{FunKind, PolyParam, cmp_type_for_term};

    let Type::Fun {
        domain,
        fun_kind: FunKind::Compute,
        ..
    } = &poly.body
    else {
        return false;
    };
    let Type::Fun {
        fun_kind: FunKind::Var(kind),
        domain: key,
        ..
    } = &**domain
    else {
        return false;
    };
    let Some((key, _)) = key.applied_parameter() else {
        return false;
    };
    if !generated.contains(&key.id)
        || !kind.is_quantified()
        || kind.quantified_pin() != KindPin::Data
        || !poly.capability_scheme.orderings.iter().any(|r| {
            r.ordering()
                .and_then(|o| o.quantified_key_source())
                .is_some_and(|t| cmp_type_for_term(t, domain).is_eq())
        })
        || !bound_in_scope(domain, definition, &|_| false)
        || crate::ccl::subst::references_binder_beyond(domain, 0)
    {
        return false;
    }
    struct Share<'a> {
        solver: &'a mut Solver,
        domain: &'a Type,
        param: Type,
    }
    impl HeldRewriter for Share<'_> {
        fn held_term(&mut self, _: &mut dyn crate::ccl::ty::TermHolder) -> bool {
            false
        }

        fn ordering(&mut self, r: &Requirement) -> Option<Requirement> {
            let order = r.ordering()?;
            if order.iter.is_some()
                || !order.assumptions.is_empty()
                || crate::ccl::subst::clause_references_binder_beyond(&order.capabilities, 0)
                || !order.requires_order(self.solver)
                || cmp_type_for_term(order.quantified_key_source()?, self.domain).is_ne()
            {
                return None;
            }
            let mut shared = r.clone();
            shared.project_ordering_positions(self.solver, self.param.clone(), Vec::new());
            Some(shared)
        }
    }
    let mut projected = poly.clone();
    let param = TypeParam::opened(key.spelling.clone(), cutoff + 1, None, None);
    if !projected.rewrite_held(&mut Share {
        solver,
        domain,
        param: Type::Param(param.clone()),
    }) {
        return false;
    }
    let Type::Fun { domain: input, .. } = &mut projected.body else {
        unreachable!()
    };
    **input = Type::Param(param.clone());
    projected
        .params
        .push(PolyParam::with_bound(param, Some((**domain).clone()), None));
    if !project_function_holes(&mut projected, generated)
        || !matches!(projected.params.last().and_then(PolyParam::bound),
            Some(Type::Fun { fun_kind: FunKind::Var(k), .. }) if k.is_hole())
    {
        return false;
    }
    *poly = projected;
    true
}

/// Express ordering over the source's keys and remove unread, inhabited binders.
fn reduce_ordering_scopes(
    solver: &mut Solver,
    definition: &Telescope,
    poly: &mut PolyType,
) -> bool {
    use crate::ccl::{Ids, subst, ty::cmp_type_for_term};

    struct Prune<'a> {
        solver: &'a mut Solver,
        definition: &'a Telescope,
        arguments: Vec<Type>,
        memo: crate::ccl::ccl_utils::PredMemo,
    }

    impl HeldRewriter for Prune<'_> {
        fn ordering(&mut self, requirement: &Requirement) -> Option<Requirement> {
            let order = requirement.ordering()?;
            if matches!(order.positions, Type::CollectionProjection(_))
                && let Some(collection) = order.projection_source()
                && bound_in_scope(collection, self.definition, &|_| false)
                && !subst::references_binder_beyond(collection, 0)
                && !subst::clause_references_binder_beyond(&order.capabilities, 0)
                && order.assumptions.is_empty()
                && order.requires_order(self.solver)
                && self
                    .arguments
                    .iter()
                    .any(|argument| cmp_type_for_term(argument, collection).is_eq())
            {
                // Substituting a defining equality can expose the source's keys.
                let mut projected = requirement.clone();
                projected.project_ordering_positions(self.solver, collection.clone(), Vec::new());
                return Some(projected);
            }
            let Type::Family {
                binders: family_binders,
                body,
            } = &order.positions
            else {
                return None;
            };
            let effects = order.capabilities.known_set()?;
            if family_binders.is_empty()
                || order.iter.is_some()
                || !order.assumptions.is_empty()
                || subst::references_binder_beyond(body, family_binders.len() as u32)
                || subst::clause_references_binder_beyond(&order.capabilities, 0)
            {
                return None;
            }
            let binders = family_binders
                .iter()
                .map(|(name, ty)| Some((name.clone()?, ty.clone())))
                .collect::<Option<Vec<_>>>()?;
            let mut names = HeldNames::default();
            let mut needed: BTreeSet<_> = effects
                .item_refs()
                .flat_map(|item| names.in_capability(item))
                .collect();
            for (i, (name, _)) in binders.iter().rev().enumerate() {
                if subst::references_binder(body, i as u32) {
                    needed.insert(name.clone());
                }
            }
            let needed = required_binders(
                self.solver,
                &binders,
                needed,
                &self.arguments,
                &[],
                &mut names,
            );
            let mut kept = binders;
            kept.retain(|(name, _)| needed.contains(name));
            if kept.len() == family_binders.len() {
                return None;
            }
            let opened = subst::opened_family_body(self.solver, family_binders, body, Ids::Fresh)
                .unwrap_or_else(|| (**body).clone());
            let positions = if kept.is_empty() {
                opened
            } else {
                Type::family(self.solver, kept, opened)
            };
            Some(requirement.with_ordering(positions, order.capabilities.clone()))
        }

        fn held_term(&mut self, term: &mut dyn crate::ccl::ty::TermHolder) -> bool {
            let memo = self.memo.clone();
            super::held::rewrite_held_term(&memo, term, |term| term.rewrite_held(self))
        }
    }

    if !poly.capability_scheme.orderings.iter().any(|requirement| {
        requirement.ordering().is_some_and(|order| {
            matches!(&order.positions, Type::CollectionProjection(_) if order.iter.is_some())
                || matches!(&order.positions, Type::Family { binders, body }
                if !binders.is_empty()
                    && (binders.len() > 1 || !subst::references_binder(body, 0)))
        })
    }) {
        return false;
    }
    let arguments = compute_argument_domains(solver, &poly.body);
    poly.rewrite_held(&mut Prune {
        solver,
        definition,
        arguments,
        memo: Default::default(),
    })
}

/// A bound uniform over a member's lookup results is a bound on the member's data codomain.
fn project_member_lookup_bound(solver: &mut Solver, poly: &mut PolyType) -> bool {
    use crate::ccl::ty::{FunKind, TypeKind};

    let arguments = std::cell::OnceCell::new();
    let matched = poly
        .subtypes
        .iter()
        .enumerate()
        .find_map(|(i, comparison)| {
            // The same uniform bound may still be stated on the collection's
            // plain view, or pointwise after exposing the lookup at each key.
            let (binders, collection, collection_name, key, result) =
                if let Some(data) = projected_data_bound(comparison) {
                    if !data.accepts_own_keys()
                        || crate::ccl::subst::references_binder_beyond(data.codomain, 0)
                        || matches!(data.codomain, Type::Hole)
                    {
                        return None;
                    }
                    (
                        data.scope.binders.as_slice(),
                        data.collection,
                        data.name,
                        None,
                        data.codomain,
                    )
                } else {
                    let binders = comparison.pointwise_binders()?;
                    let [name, key] = lookup_value_scope(&comparison.lower, binders)?;
                    let Type::FamilyApp(app) = &comparison.lower else {
                        return None;
                    };
                    let (collection, _) = app.lookup_arguments()?;
                    (binders, collection, name, Some(key), &comparison.upper)
                };
            if crate::ccl::ty::has_free_witness_ref(result, &[]) {
                return None;
            }
            let (member, indices) = collection.ty.applied_parameter()?;
            if !poly.is_member(member) {
                return None;
            }
            let declaration = poly.params.iter().position(|p| p.param.id == member.id)?;
            if !has_no_stated_bound(&poly.params[declaration]) {
                return None;
            }
            let mut names = HeldNames::default();
            let upper_reads = names.in_type(result, POSSIBLE_READS);
            if binders.iter().any(|(name, _)| upper_reads.contains(name)) {
                return None;
            }
            let requirement = data_requirement(poly, &collection.ty, binders)?;
            // A member bound holds at every declared index. The comparison
            // must cover those indices, even if the trait binds other values.
            let variables = family_variables(member, indices, &requirement.binders)?;
            let available: BTreeSet<_> = variables
                .into_iter()
                .chain(std::iter::once(collection_name))
                .chain(key)
                .cloned()
                .collect();
            let arguments = arguments.get_or_init(|| compute_argument_domains(solver, &poly.body));
            let needed = required_binders(
                solver,
                binders,
                available.clone(),
                arguments,
                &[],
                &mut names,
            );
            if binders
                .iter()
                .any(|(name, _)| needed.contains(name) && !available.contains(name))
            {
                return None;
            }
            Some((i, declaration, result.clone(), comparison.origins.1))
        });
    let Some((position, declaration, result, origin)) = matched else {
        return false;
    };
    let bound = Type::Fun {
        binder: crate::ccl::FunBinder::None,
        fun_kind: FunKind::data_hole(),
        domain: Box::new(Type::Hole),
        codomain: Box::new(result),
        capabilities: crate::ccl::capabilities::Capabilities::none(),
    };
    let parameter = &mut poly.params[declaration];
    if let Some(domains) = parameter.kind.family_domains() {
        let binders = parameter
            .param
            .index_names()
            .iter()
            .cloned()
            .map(Some)
            .zip(domains.iter().cloned())
            .collect();
        parameter.kind = TypeKind::family(
            domains.to_vec(),
            Some(Type::Family {
                binders,
                body: Box::new(bound),
            }),
        );
    } else {
        parameter.kind = TypeKind::SubtypesOf(Box::new(bound));
    }
    parameter.bound_at = match origin {
        Some(crate::ccl::infer_var::Origin::Written(at)) => Some(at),
        _ => None,
    };
    poly.subtypes.remove(position);
    true
}

/// Removing an unread quantifier changes a vacuous condition into a demand
/// unless its domain has a value. Work backwards so the binders supplying
/// that value and the domains of all retained binders remain in scope.
fn required_binders(
    solver: &mut Solver,
    binders: &[(Name, Type)],
    mut needed: BTreeSet<Name>,
    arguments: &[Type],
    sources: &[DataBound<'_>],
    names: &mut HeldNames,
) -> BTreeSet<Name> {
    use crate::ccl::ty::cmp_type_for_term;
    for (i, (name, ty)) in binders.iter().enumerate().rev() {
        if !needed.contains(name) && !ty.holds_type(&Type::is_unresolved) {
            let earlier = &binders[..i];
            if known_inhabited(ty)
                || arguments
                    .iter()
                    .any(|arg| cmp_type_for_term(arg, ty).is_eq())
            {
                continue;
            }
            if let Some((same, _)) = earlier
                .iter()
                .find(|(_, domain)| cmp_type_for_term(domain, ty).is_eq())
            {
                needed.insert(same.clone());
                continue;
            }
            if let Some(dependencies) = lookup_value_scope(ty, earlier) {
                needed.extend(dependencies.into_iter().cloned());
                continue;
            }
            if let Some((source, key)) = value_from_data_bound(solver, earlier, ty, sources) {
                needed.extend(source.binders.iter().map(|(name, _)| name.clone()));
                needed.insert(key.clone());
                continue;
            }
        }
        needed.insert(name.clone());
        needed.extend(names.in_type(ty, POSSIBLE_READS));
    }
    needed
}

/// An unconditional comparison with no remaining binders or substitutions
/// has the same representation as one that never needed a scope.
fn retain_comparison_binders(r: &mut SubtypeRequirement, keep: impl Fn(&Name) -> bool) {
    if let Some(scope) = &mut r.context {
        scope.binders.retain(|(name, _)| keep(name));
        if r.pointwise_binders().is_some_and(<[_]>::is_empty) {
            r.context = None;
        }
    }
}

fn remove_unused_requirement_binders(solver: &mut Solver, poly: &mut PolyType) -> bool {
    if poly.requires.iter().all(|r| r.binders.is_empty())
        && poly
            .subtypes
            .iter()
            .all(|r| r.pointwise_binders().is_none_or(<[_]>::is_empty))
    {
        return false;
    }
    let unscoped: Vec<_> = poly
        .requires
        .iter()
        .filter(|r| r.binders.is_empty() && r.effect_assoc.is_empty())
        .cloned()
        .collect();
    #[expect(
        clippy::mutable_key_type,
        reason = "a trait judgment's equality does not read solver state"
    )]
    let proved: HashSet<_> = unscoped.iter().map(|r| r.judgment()).collect();
    let arguments = std::cell::OnceCell::new();
    let data_sources = std::cell::OnceCell::new();
    let mut keep = |binders: &[(Name, Type)], needed, names: &mut HeldNames| {
        let arguments = arguments.get_or_init(|| compute_argument_domains(solver, &poly.body));
        let sources = data_sources.get_or_init(|| {
            poly.subtypes
                .iter()
                .filter_map(projected_data_bound)
                .collect::<Vec<_>>()
        });
        required_binders(solver, binders, needed, arguments, sources, names)
    };
    let mut names = HeldNames::default();
    let mut changed = false;
    for requirement in &mut poly.requires {
        // A materialized member can read more than the trait's operands, through its
        // exclusions. The projected judgment has not declared those members yet.
        if requirement.binders.is_empty() || !requirement.effect_assoc.is_empty() {
            continue;
        }
        let needed = names.in_trait_operands(requirement, POSSIBLE_READS);
        // The same judgment already holds outside these binders. Dropping the
        // quantification needs no inhabitant when the proof is already required.
        if requirement.trait_.effect_assocs.is_empty()
            && requirement
                .binders
                .iter()
                .all(|(name, _)| !needed.contains(name))
            && proved.contains(&requirement.judgment())
        {
            Rc::make_mut(requirement).binders.clear();
            changed = true;
            continue;
        }
        let needed = keep(&requirement.binders, needed, &mut names);
        if requirement
            .binders
            .iter()
            .any(|(name, _)| !needed.contains(name))
        {
            Rc::make_mut(requirement)
                .binders
                .retain(|(name, _)| needed.contains(name));
            changed = true;
        }
    }
    // Only a plain pointwise comparison has no other uses of its binders.
    // Projected data bounds carry a substitution, so the comparisons we
    // simplify here cannot supply their own evidence of inhabitation.
    let mut narrowed = Vec::new();
    for (i, relation) in poly.subtypes.iter().enumerate() {
        let Some(binders) = relation.pointwise_binders().filter(|bs| !bs.is_empty()) else {
            continue;
        };
        let mut read = names.in_type(&relation.lower, POSSIBLE_READS);
        read.extend(names.in_type(&relation.upper, POSSIBLE_READS));
        let needed = keep(binders, read, &mut names);
        if binders.iter().any(|(name, _)| !needed.contains(name)) {
            narrowed.push((i, needed));
        }
    }
    for (i, needed) in narrowed {
        retain_comparison_binders(&mut poly.subtypes[i], |name| needed.contains(name));
        changed = true;
    }
    changed
}

/// A typed key of a data function supplies a value of its result type.
fn value_from_data_bound<'a>(
    solver: &mut Solver,
    earlier: &'a [(Name, Type)],
    ty: &Type,
    sources: &[DataBound<'a>],
) -> Option<(&'a SubtypeContext, &'a Name)> {
    use crate::ccl::{TypedExpr, TypedExprNode, subst, ty::cmp_type_for_term};

    for DataBound {
        scope: source,
        binder,
        domain,
        codomain,
        ..
    } in sources
    {
        if domain.holds_type(&Type::is_unresolved) {
            continue;
        }
        let mut ambient = earlier.iter();
        if !source.binders.iter().all(|(name, domain)| {
            ambient.any(|(at, ty)| at == name && cmp_type_for_term(ty, domain).is_eq())
        }) {
            continue;
        }
        for (key, key_type) in earlier {
            if cmp_type_for_term(key_type, domain).is_ne() {
                continue;
            }
            let key_value =
                TypedExpr::throwaway(TypedExprNode::Var(key.clone())).with_ty(key_type.clone());
            let result = solver
                .read(|solver| subst::discharge_at_binder_in(solver, binder, &key_value, codomain));
            if cmp_type_for_term(&result, ty).is_eq() {
                return Some((source, key));
            }
        }
    }
    None
}

/// Covariant types of quantified values and the typed arguments that read them.
/// Both a family declaration and the actual applications must preserve these domains.
struct ScopedDomainReads {
    reads: BodyProjectionReads,
    views: Vec<(Type, Type)>,
    unscoped_slots: HashSet<TypeParamId>,
}

impl ScopedDomainReads {
    fn new(solver: &Solver, poly: &PolyType) -> Self {
        use crate::ccl::capabilities::LocatedCapability;

        let mut out = Self {
            reads: BodyProjectionReads::for_local_region(),
            views: Vec::new(),
            unscoped_slots: HashSet::new(),
        };
        // A type let binds a checked value. As with a quantified binder,
        // narrowing its inferred type also retypes reads in its scope. Any
        // independent use of the definition still counts against projection.
        let roots = std::iter::once(&poly.body)
            .chain(poly.subtypes.iter().flat_map(|r| [&r.lower, &r.upper]))
            .chain(
                poly.requires
                    .iter()
                    .flat_map(|r| r.args.iter().chain(r.assoc.iter().map(|(_, ty)| ty))),
            );
        walk_type_slots(roots, |ty, _| {
            if let Type::Let(binding) = ty {
                out.record_definition(&binding.definition);
                out.read_held(
                    &binding.body,
                    std::iter::once((&binding.name, &binding.definition.ty)),
                );
            }
        });
        for parameter in &poly.params {
            let Some(domains) = parameter.kind.family_domains() else {
                continue;
            };
            let names = parameter.param.index_names();
            out.record_binders(
                solver,
                domains
                    .iter()
                    .enumerate()
                    .map(|(i, domain)| (names.get(i), domain)),
            );
        }
        for requirement in &poly.requires {
            out.record_binders(
                solver,
                Self::members(&requirement.binders).map(|(name, ty)| (Some(name), ty)),
            );
            let mut slots = ScopedSlots::new(&mut out, Self::members(&requirement.binders));
            for ty in requirement
                .args
                .iter()
                .chain(requirement.assoc.iter().map(|(_, ty)| ty))
            {
                slots.read(ty);
            }
            if let Some(output) = &requirement.output_refinement {
                slots.read(output);
            }
        }
        for comparison in &poly.subtypes {
            let binders = comparison
                .context
                .as_ref()
                .map_or(&[][..], |c| c.binders.as_slice());
            out.record_binders(
                solver,
                Self::members(binders).map(|(name, ty)| (Some(name), ty)),
            );
            if let Some(c) = &comparison.context
                && (c.lower.has_lets() || c.upper.has_lets())
            {
                for (ty, frame) in [(&comparison.lower, &c.lower), (&comparison.upper, &c.upper)] {
                    let mut scope: Vec<_> = Self::members(binders).collect();
                    for (name, definition) in frame.let_definitions() {
                        out.record_definition(definition);
                        scope.push((name, &definition.ty));
                    }
                    out.read_held(ty, scope.into_iter());
                }
            } else {
                let mut slots = ScopedSlots::new(&mut out, Self::members(binders));
                slots.read(&comparison.lower);
                slots.read(&comparison.upper);
            }
        }
        // An ordering declaration and each positive use carry their own operands.
        // Reads through upper bounds and filters still count against projection.
        let capabilities = &poly.capability_scheme;
        for requirement in
            capabilities
                .orderings
                .iter()
                .chain(
                    capabilities
                        .premises
                        .iter()
                        .filter_map(|premise| match premise {
                            CapabilityPremise::Contains {
                                value:
                                    LocatedCapability {
                                        item: Capability::Requires(requirement),
                                        ..
                                    },
                                ..
                            } => Some(requirement),
                            _ => None,
                        }),
                )
        {
            out.record_ordering(solver, requirement);
        }
        if !capabilities.orderings.is_empty() {
            Side::Pos.walk_scheme_positions(solver, &poly.body, &mut |ty, side| {
                if side == Side::Pos
                    && let Type::Fun { capabilities, .. } = ty
                    && let Some(set) = capabilities.known_set()
                {
                    for requirement in &set.requires {
                        out.record_ordering(solver, requirement);
                    }
                }
            });
        }
        out
    }

    fn record_definition(&mut self, definition: &Rc<HeldTerm>) {
        if self.reads.enter_term(definition) {
            self.reads.type_node(&definition.ty);
        }
    }

    fn record_ordering(&mut self, solver: &Solver, requirement: &Requirement) {
        if let Some(ordering) = requirement.ordering()
            && let Type::Family { binders, body } = &ordering.positions
        {
            let members = binders.iter().map(|(name, ty)| (name.as_ref(), ty));
            self.record_binders(solver, members.clone());
            let mut slots =
                ScopedSlots::new(self, members.filter_map(|(name, ty)| Some((name?, ty))));
            slots.indexed = binders;
            slots.read(body.as_ref());
        }
    }

    fn members(scope: &[(Name, Type)]) -> impl Clone + Iterator<Item = (&Name, &Type)> {
        scope.iter().map(|(name, ty)| (name, ty))
    }

    fn record_binders<'b>(
        &mut self,
        solver: &Solver,
        scope: impl Iterator<Item = (Option<&'b Name>, &'b Type)> + Clone,
    ) {
        for (i, (_, domain)) in scope.clone().enumerate() {
            self.record_domain(solver, domain);
            self.read_held(
                domain,
                scope
                    .clone()
                    .take(i)
                    .filter_map(|(name, ty)| Some((name?, ty))),
            );
        }
    }

    fn record_domain(&mut self, solver: &Solver, ty: &Type) {
        Side::Pos.walk_scheme_positions(solver, ty, &mut |ty, side| {
            if side == Side::Pos {
                self.reads.type_node(ty);
            }
        });
    }

    fn read_held<'b>(
        &mut self,
        value: &impl HoldsSolverState,
        binders: impl Iterator<Item = (&'b Name, &'b Type)>,
    ) {
        ScopedSlots::new(self, binders).read(value);
    }
}

/// Typed reads of the ambient quantified values. Shared terms contribute their
/// type slots once, but each distinct scope must accept the replacement.
struct ScopedSlots<'a, 'b> {
    out: &'a mut ScopedDomainReads,
    binders: Vec<(&'b Name, &'b Type)>,
    indexed: &'b [(Option<Name>, Type)],
    depth: u32,
    terms: HashSet<(*const HeldTerm, u32)>,
    count: bool,
    enclosing_counts: Vec<bool>,
    nested: usize,
}

impl<'a, 'b> ScopedSlots<'a, 'b> {
    fn new(
        out: &'a mut ScopedDomainReads,
        binders: impl Iterator<Item = (&'b Name, &'b Type)>,
    ) -> Self {
        Self {
            out,
            binders: binders.collect(),
            indexed: &[],
            depth: 0,
            terms: HashSet::new(),
            count: true,
            enclosing_counts: Vec::new(),
            nested: 0,
        }
    }

    fn read(&mut self, value: &impl HoldsSolverState) {
        if !self.binders.is_empty() || !self.indexed.is_empty() {
            value.walk_held(self);
        }
    }

    fn domain(&self, name: &Name, ty: &Type) -> Option<(&'b Type, bool)> {
        if let Some(index) = name.pi_bound_index() {
            if name.pi_bound_component().is_some() {
                return None;
            }
            let index = index.checked_sub(self.depth)? as usize;
            let (_, domain) = self.indexed.iter().rev().nth(index)?;
            if crate::ccl::subst::references_binder_within(domain, u32::MAX) {
                return None;
            }
            if !crate::ccl::subst::references_binder_within(ty, u32::MAX) {
                return Some((domain, false));
            }
            // A family stores a domain with named reads of its earlier binders. A
            // term in its body carries the same reads as positions. Compare at the
            // term's depth before counting the slot as a read of this domain.
            let names: Vec<_> = self
                .indexed
                .iter()
                .map(|(name, _)| name.clone())
                .chain(std::iter::repeat_n(None, self.depth as usize))
                .collect();
            let closed = crate::ccl::subst::close_pi_binders(
                &mut super::Closed::default(),
                &names,
                domain,
                crate::ccl::Ids::Kept,
            );
            return crate::ccl::ty::cmp_type_for_term(ty, &closed)
                .is_eq()
                .then_some((domain, true));
        }
        self.binders
            .iter()
            .find_map(|(binder, domain)| (*binder == name).then_some((*domain, false)))
    }
}

impl HeldVisitor for ScopedSlots<'_, '_> {
    fn held(&mut self, _: Held) {}

    fn type_binder_depth(&mut self) -> Option<&mut u32> {
        (!self.indexed.is_empty()).then_some(&mut self.depth)
    }

    fn type_node(&mut self, ty: &Type) {
        if matches!(ty, Type::Poly(_) | Type::Let(_)) {
            self.nested += 1;
        }
    }

    fn leave_type(&mut self, ty: &Type) {
        if matches!(ty, Type::Poly(_) | Type::Let(_)) {
            self.nested -= 1;
        }
    }

    fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
        if self.nested != 0 {
            return false;
        }
        let count = self.count && self.out.reads.enter_term(term);
        if !self.terms.insert((Rc::as_ptr(term), self.depth)) {
            return false;
        }
        self.enclosing_counts.push(self.count);
        self.count = count;
        true
    }

    fn leave_term(&mut self, _: &Rc<HeldTerm>) {
        self.count = self
            .enclosing_counts
            .pop()
            .expect("a held term was entered");
    }

    fn expression_node(&mut self, expression: &crate::ccl::TypedExpr) {
        use crate::ccl::{TypedExprNode, ty::cmp_type_for_term};
        if self.nested != 0 {
            return;
        }
        let TypedExprNode::Var(name) = &expression.node else {
            return;
        };
        let Some((domain, same_position_type)) = self.domain(name, &expression.ty) else {
            if let Some((parameter, _)) = expression.ty.applied_parameter() {
                self.out.unscoped_slots.insert(parameter.id);
            }
            return;
        };
        if !same_position_type && cmp_type_for_term(&expression.ty, domain).is_ne() {
            self.out.views.push((expression.ty.clone(), domain.clone()));
        }
        if self.count {
            self.out.reads.type_node(&expression.ty);
        }
    }
}

/// A type-only trait supplies the least choice for its associated demand.
/// Narrowing the demand to that type requires every other read to accept
/// the narrower type, including reads in the domains of quantified values.
fn project_scoped_member_bounds(
    solver: &mut Solver,
    cutoff: Level,
    poly: &mut PolyType,
    generated: &HashSet<TypeParamId>,
) -> bool {
    use crate::ccl::ty::{FamilyApp, cmp_type_for_term};

    let arguments = std::cell::OnceCell::new();
    let mut names = HeldNames::default();
    let candidates: Vec<_> =
        poly.requires
            .iter()
            .enumerate()
            .filter_map(|(i, r)| {
                if r.written_at().is_some()
                    || r.assoc.is_empty()
                    || !type_only_requirement(r)
                    || r.trait_.is_std(super::traits::StdTrait::Join)
                {
                    return None;
                }
                let bound_names: HashSet<_> = r.binders.iter().map(|(name, _)| name).collect();
                let reads_binders = |names: &mut HeldNames, ty| {
                    names
                        .in_type(ty, EVERY_READ)
                        .iter()
                        .any(|name| bound_names.contains(name))
                };
                if r.binders
                    .iter()
                    .any(|(_, ty)| ty.holds_type(&Type::is_unresolved))
                {
                    return None;
                }
                let global = !r.args.iter().any(|ty| reads_binders(&mut names, ty))
                    && r.binders.iter().all(|(_, ty)| {
                        !reads_binders(&mut names, ty)
                            && arguments
                                .get_or_init(|| compute_argument_domains(solver, &poly.body))
                                .iter()
                                .any(|arg| cmp_type_for_term(arg, ty).is_eq())
                    });
                let mut scoped =
                    r.assoc.iter().enumerate().filter(|(_, (_, ty))| {
                        r.binders.is_empty() || reads_binders(&mut names, ty)
                    });
                let (j, (_, demand)) = scoped.next()?;
                let (parameter, args) = demand.applied_parameter()?;
                let declaration = poly
                    .params
                    .iter()
                    .position(|p| p.param.id == parameter.id)?;
                (scoped.next().is_none()
                    && independent_parameter(poly, generated, &poly.params[declaration])
                    && family_covers_scope(parameter, args, &r.binders)
                    && (global || args.iter().zip(&r.binders).all(|(arg, (name, _))| {
                        matches!(&arg.term.node, crate::ccl::TypedExprNode::Var(at) if at == name)
                    })))
                .then_some((i, j, declaration, parameter.id, global))
            })
            .collect();
    if candidates.is_empty() {
        return false;
    }

    let mut scoped = ScopedDomainReads::new(solver, poly);
    // The function's result is also a covariant read. The member
    // supplying it must cover precisely the application in that result.
    if let Type::Fun {
        binder, codomain, ..
    } = poly.body.former()
        && candidates.iter().any(|&(i, j, ..)| {
            supplies_result(solver, binder, codomain, &poly.requires[i].assoc[j].1)
        })
    {
        scoped.reads.type_node(codomain);
    }
    for comparison in &poly.subtypes {
        if !comparison.defines_family
            && comparison
                .context
                .as_ref()
                .is_none_or(|c| c.guard.is_none() && c.lower.is_id())
        {
            scoped.record_domain(solver, &comparison.lower);
        } else if let Some(data) = projected_data_bound(comparison) {
            scoped.record_domain(solver, &comparison.lower);
            let mut slots =
                ScopedSlots::new(&mut scoped, ScopedDomainReads::members(&data.scope.binders));
            if slots.enter_term(data.collection) {
                data.collection.walk_held(&mut slots);
                slots.leave_term(data.collection);
            }
        }
    }
    let all = BodyProjectionReads::for_type_projection(poly);
    let selected = candidates
        .into_iter()
        .find_map(|(i, j, declaration, id, global)| {
            // The associated demand and its copies all use the same proof.
            let covered = scoped.reads.types.contains_key(&id)
                && !scoped.unscoped_slots.contains(&id)
                && all.accounts_for_type_reads(&scoped.reads, [id], all.premise_reads(i, id));
            if !covered {
                return None;
            }
            let requirement = &poly.requires[i];
            let (member, demand) = &requirement.assoc[j];
            // The exact member is determined by the trait's operands. Keep the
            // requirement's quantifiers, which may range over an empty type, and
            // index the member only by the values that select the proof.
            let reads = member_indices(requirement, &mut names);
            let retained: Vec<_> = requirement
                .binders
                .iter()
                .enumerate()
                .filter_map(|(i, (name, _))| reads.contains(name).then_some(i))
                .collect();
            let binders: Vec<_> = retained
                .iter()
                .map(|&i| requirement.binders[i].clone())
                .collect();
            let parameter = indexed_parameter(format!("_::{member}"), cutoff + 1, &binders);
            let source = if retained.is_empty() {
                Type::Param(Rc::clone(&parameter.param))
            } else {
                let (_, indices) = demand
                    .applied_parameter()
                    .expect("the member demand is a family");
                Type::FamilyApp(FamilyApp::new(
                    Rc::clone(&parameter.param),
                    retained
                        .into_iter()
                        .map(|i| Rc::clone(&indices[i].term))
                        .collect(),
                ))
            };
            scope_domains_accept_witnesses(
                solver,
                poly,
                [(demand, &source)],
                Side::Pos,
                &scoped.views,
            )
            .then_some((i, j, declaration, parameter, source, global))
        });
    let Some((i, j, declaration, parameter, source, global)) = selected else {
        return false;
    };

    let requirement = &poly.requires[i];
    let (member, demand) = &requirement.assoc[j];
    poly.subtypes.retain(|r| {
        let Some((p, args)) = r.lower.applied_parameter() else {
            return true;
        };
        r.defines_family
            || !demand
                .applied_parameter()
                .is_some_and(|(family, _)| family.id == p.id)
            || r.context.as_ref().is_some_and(|scope| {
                scope.guard.is_some()
                    || !scope.lexical.is_empty()
                    || !scope.lower.is_id()
                    || !scope.upper.is_id()
                    || !family_covers_scope(p, args, &scope.binders)
            })
            || !trait_bound_proves(solver, &requirement.trait_, member, &r.upper)
    });

    let requirement = Rc::make_mut(&mut poly.requires[i]);
    let (_, demand) = &mut requirement.assoc[j];
    poly.params.insert(declaration, parameter);
    let family = std::mem::replace(demand, source.clone());
    let binders = if global {
        std::mem::take(&mut requirement.binders)
    } else {
        requirement.binders.clone()
    };
    poly.subtypes
        .push(pointwise_type_definition(family, source, binders));
    substitute_family_definitions(solver, poly)
}

/// Replace indexed parameters by families with fewer indices, and reuse the
/// ordinary pointwise-definition substitution throughout the scheme.
fn project_family_indices(
    solver: &mut Solver,
    poly: &mut PolyType,
    generated: &mut HashSet<TypeParamId>,
    mut retained: impl FnMut(&mut Solver, TypeParamId, &[(Name, Type)]) -> Option<Vec<(Name, Type)>>,
) -> bool {
    let mut changed = false;
    for declaration in std::mem::take(&mut poly.params) {
        if let Some(domains) = declaration.kind.family_domains() {
            let binders: Vec<_> = declaration
                .param
                .index_names()
                .iter()
                .cloned()
                .zip(domains.iter().cloned())
                .collect();
            if let Some(retained) = retained(solver, declaration.param.id, &binders) {
                let narrowed = indexed_parameter(
                    declaration.param.spelling.clone(),
                    declaration.param.level(),
                    &retained,
                );
                generated.insert(narrowed.param.id);
                let family = parameter_at_indices(Rc::clone(&declaration.param), binders.clone());
                let value = parameter_at_indices(Rc::clone(&narrowed.param), retained);
                poly.subtypes
                    .push(pointwise_type_definition(family, value, binders));
                poly.params.push(narrowed);
                changed = true;
            }
        }
        poly.params.push(declaration);
    }
    if changed {
        substitute_family_definitions(solver, poly);
    }
    changed
}

/// A singleton index cannot distinguish two values of a family. Restrict
/// its remaining index domains at that value and omit the redundant index.
fn project_singleton_family_indices(
    solver: &mut Solver,
    poly: &mut PolyType,
    generated: &mut HashSet<TypeParamId>,
) -> bool {
    use crate::ccl::Duplicate;
    let eligible: HashSet<_> = poly
        .params
        .iter()
        .filter(|p| {
            p.kind.family_domains().is_some_and(|domains| {
                domains
                    .iter()
                    .any(|domain| crate::ccl::ty::singleton_value(domain).is_some())
            }) && independent_parameter(poly, generated, p)
        })
        .map(|p| p.param.id)
        .collect();
    if eligible.is_empty() {
        return false;
    }
    project_family_indices(solver, poly, generated, |solver, id, binders| {
        if !eligible.contains(&id) {
            return None;
        }
        let mut values = HashMap::new();
        let mut retained = Vec::new();
        for (name, domain) in binders {
            if let Some(value) = crate::ccl::ty::singleton_value(domain) {
                values.insert(name.clone(), value.clone_preserving_ids());
            } else {
                retained.push((name.clone(), domain.clone()));
            }
        }
        let substitution = Subst::discharging(&values, crate::ccl::Ids::Fresh);
        for (_, domain) in &mut retained {
            *domain = substitution.apply_type_in(solver, domain);
        }
        Some(retained)
    })
}

/// Check the remaining domains with all proposed indices omitted.
/// In G(f, x: A(f)), removing f from both A and G leaves x: A.
fn projected_domains(poly: &PolyType, indices: &HashMap<TypeParamId, usize>) -> Option<HeldNames> {
    if indices.is_empty() {
        return None;
    }
    let mut names = HeldNames::without_family_indices(indices.clone());
    for p in &poly.params {
        if let Some(&index) = indices.get(&p.param.id) {
            let name = &p.param.index_names()[index];
            let domains = p.kind.family_domains().expect("an indexed family");
            if domains[index + 1..]
                .iter()
                .any(|ty| names.in_type(ty, POSSIBLE_READS).contains(name))
            {
                return None;
            }
        }
    }
    Some(names)
}

fn remove_family_indices(
    solver: &mut Solver,
    poly: &mut PolyType,
    generated: &mut HashSet<TypeParamId>,
    indices: &HashMap<TypeParamId, usize>,
) -> bool {
    project_family_indices(solver, poly, generated, |_, id, binders| {
        let remove = *indices.get(&id)?;
        let mut retained = binders.to_vec();
        retained.remove(remove);
        Some(retained)
    })
}

/// A quantified value that only selects the same index in local families
/// imposes one uniform set of constraints at each value of its type. The
/// call supplies a value at which to restrict all those families together.
fn remove_unused_family_indices(
    solver: &mut Solver,
    poly: &mut PolyType,
    generated: &mut HashSet<TypeParamId>,
) -> bool {
    use crate::ccl::{TypedExprNode, ty::cmp_type_for_term};

    // Each candidate starts at a declared, independent index. One use
    // at another value rules out just that family.
    struct Applications<'a> {
        indices: HashMap<TypeParamId, usize>,
        name: &'a Name,
        domain: &'a Type,
        seen: HashSet<*const HeldTerm>,
    }

    impl<'a> Applications<'a> {
        fn at(
            poly: &PolyType,
            generated: &HashSet<TypeParamId>,
            name: &'a Name,
            domain: &'a Type,
        ) -> Self {
            let indices = poly
                .params
                .iter()
                .filter_map(|p| {
                    let position = p.param.index_names().iter().position(|n| n == name)?;
                    let domains = p.kind.family_domains()?;
                    (independent_parameter(poly, generated, p)
                        && cmp_type_for_term(&domains[position], domain).is_eq())
                    .then_some((p.param.id, position))
                })
                .collect();
            Self {
                indices,
                name,
                domain,
                seen: HashSet::new(),
            }
        }
    }

    impl HeldVisitor for Applications<'_> {
        fn held(&mut self, _: Held) {}

        fn capability_key(&mut self, key: &Name) {
            if key == self.name {
                self.indices.clear();
            }
        }

        fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
            !self.indices.is_empty() && self.seen.insert(Rc::as_ptr(term))
        }

        fn type_node(&mut self, ty: &Type) {
            if let Type::FamilyApp(app) = ty
                && let Some(&index) = self.indices.get(&app.param.id)
            {
                let argument = &app.args[index].term;
                if !matches!(&argument.node, TypedExprNode::Var(name) if name == self.name)
                    || argument.user_annotation.is_some()
                    || !cmp_type_for_term(&argument.ty, self.domain).is_eq()
                    || !argument
                        .capabilities
                        .known_set()
                        .is_some_and(|set| set.is_empty())
                {
                    self.indices.remove(&app.param.id);
                }
            }
        }
    }

    if project_singleton_family_indices(solver, poly, generated) {
        return true;
    }
    if !poly
        .params
        .iter()
        .any(|p| generated.contains(&p.param.id) && !p.param.index_names().is_empty())
    {
        return false;
    }

    // Compare the declared indices, the parameter list and the result
    // in one scope. A result refers to an input by slot, while a premise
    // about that input names it.
    use crate::ccl::{Ids, subst};
    let Type::Fun {
        binder,
        fun_kind: crate::ccl::FunKind::Compute,
        domain,
        codomain,
        capabilities,
    } = &poly.body
    else {
        return false;
    };
    let components = binder.parameter_count().is_some()
        && matches!(**domain, Type::DepTuple(_) | Type::Tuple(_));
    let from_premises = !poly.subtypes.is_empty()
        && poly.function_kinds.is_empty()
        && poly.result_barriers.is_empty();
    let from_inputs = components
        && poly
            .params
            .iter()
            .any(|p| p.param.index_names().iter().any(|n| binder.binds(n)));
    if !from_inputs && !from_premises {
        return false;
    }
    let binder = subst::named_binder(binder);
    let scope = subst::binder_scope(solver, &binder, domain, Ids::Kept);
    let result = std::cell::OnceCell::new();
    let check_body = |solver: &mut Solver, uses: &mut Applications<'_>| {
        if components {
            for (_, ty) in &scope {
                ty.walk_held(uses);
            }
        } else {
            domain.walk_held(uses);
        }
        result
            .get_or_init(|| subst::open_at_binder_in(solver, &binder, domain, codomain, Ids::Kept))
            .walk_held(uses);
        capabilities.walk_held(uses);
    };

    // These requirements will close over the actual arguments. Even
    // when an index can leave a universal comparison, the requirement
    // may still read that same argument independently.
    let at_call: Vec<_> = poly
        .requires
        .iter()
        .map(|r| trait_at_inputs(r, &scope))
        .collect();

    // A family supplied by a later input can be chosen at the earlier
    // argument once per call. Premises on other families are independent.
    if from_inputs {
        let mut outside = ParameterReads::default();
        poly.function_kinds.walk_metadata(&mut outside);
        poly.walk_unscoped_premises(&mut outside);
        let mut input_traits = Vec::new();
        for (r, &at_call) in poly.requires.iter().zip(&at_call) {
            if at_call {
                input_traits.push(r);
            } else {
                r.walk_held(&mut outside);
            }
        }
        // A later family declaration can mention an earlier input's type.
        // Such reads share its scope only if the declaration is itself over
        // those inputs and has no independent use.
        for p in &poly.params {
            let indices = p.param.index_names();
            if !has_no_stated_bound(p)
                || indices.is_empty()
                || !indices
                    .iter()
                    .zip(p.param.index_domains())
                    .all(|(n, ty)| binds(&scope, n, ty))
            {
                outside.declaration(p, None);
            }
        }
        // A lookup constrains its key even if projection later drops the
        // lookup's value. Treat that comparison in the very same scope.
        let mut lookups = Vec::new();
        if poly
            .subtypes
            .iter()
            .any(|r| matches!(r.upper, Type::CollectionProjection(_)))
        {
            let opened = result.get_or_init(|| {
                subst::open_at_binder_in(solver, &binder, domain, codomain, Ids::Kept)
            });
            lookups = opened.lookups();
            lookups.extend(
                input_traits
                    .iter()
                    .flat_map(|r| r.args.iter().flat_map(Type::lookups)),
            );
            lookups.extend(
                poly.subtypes
                    .iter()
                    .filter_map(|r| lookup_at_inputs(r, &scope)),
            );
        }
        for relation in &poly.subtypes {
            if lookup_at_inputs(relation, &scope).is_none()
                && !lookups.iter().any(|app| relation.is_key_of(app))
            {
                relation.walk_held(&mut outside);
            }
        }
        capabilities.walk_held(&mut outside);
        while let Some(id) = outside.pending.pop() {
            if let Some(p) = poly.params.iter().find(|p| p.param.id == id) {
                outside.declaration(p, None);
            }
        }
        let mut inputs = ParameterReads::default();
        domain.walk_held(&mut inputs);
        for (name, ty) in &scope {
            let mut uses = Applications::at(poly, generated, name, ty);
            uses.indices
                .retain(|id, _| !outside.seen.contains(id) && inputs.seen.contains(id));
            if uses.indices.is_empty() {
                continue;
            }
            check_body(solver, &mut uses);
            poly.walk_premises(&mut uses);
            if projected_domains(poly, &uses.indices).is_some() {
                return remove_family_indices(solver, poly, generated, &uses.indices);
            }
        }
    }
    if !from_premises {
        return false;
    }
    let mut binders = std::collections::BTreeMap::<&Name, Vec<&Type>>::new();
    for scope in poly
        .requires
        .iter()
        .map(|r| r.binders.as_slice())
        .chain(
            poly.subtypes
                .iter()
                .filter_map(|r| r.context.as_ref().map(|c| c.binders.as_slice())),
        )
        .chain(poly.memberships.iter().map(|r| r.binders.as_slice()))
    {
        for (name, ty) in scope {
            binders.entry(name).or_default().push(ty);
        }
    }

    let arguments = if binder.is_none() {
        vec![domain.as_ref()]
    } else {
        scope.iter().map(|(_, ty)| ty).collect()
    };
    // A capability premise lives outside the comparison's quantifier.
    // Keep any family it reads and any index used as an entry key. An
    // unrelated flow between callbacks imposes no such dependence.
    let mut unscoped = ParameterReads::default();
    poly.capability_scheme.walk_metadata(&mut unscoped);
    let mut narrowed = None;
    for (name, occurrences) in binders {
        let domain = occurrences[0];
        if !poly.capability_scheme.is_empty() && !clauses::binds_value(solver, name)
            || domain.holds_type(&Type::is_unresolved)
            || !arguments
                .iter()
                .any(|ty| cmp_type_for_term(ty, domain).is_eq())
            || !occurrences
                .iter()
                .all(|ty| cmp_type_for_term(ty, domain).is_eq())
        {
            continue;
        }
        let mut applications = Applications::at(poly, generated, name, domain);
        applications
            .indices
            .retain(|id, _| !unscoped.seen.contains(id));
        if applications.indices.is_empty() {
            continue;
        }
        poly.walk_premises(&mut applications);
        check_body(solver, &mut applications);
        let indices = applications.indices;
        let Some(mut names) = projected_domains(poly, &indices) else {
            continue;
        };
        let reads = crate::ccl::free_names::Reads {
            capabilities: true,
            ..EVERY_READ
        };
        if poly
            .types_with_argument_scope()
            .any(|(ty, at_arguments)| !at_arguments && names.in_type(ty, reads).contains(name))
            || poly.types().any(subst::references_enclosing_function)
            || poly.requires.iter().zip(&at_call).any(|(r, &at_call)| {
                !at_call
                    && (!r.effect_assoc.is_empty()
                        || r.binders
                            .iter()
                            .any(|(_, ty)| names.in_type(ty, reads).contains(name))
                        || names.in_trait_operands(r, reads).contains(name))
            })
            || poly
                .subtypes
                .iter()
                .filter_map(|r| r.context.as_ref())
                .any(|scope| {
                    scope.lower.mentioned_names().contains(name)
                        || scope.upper.mentioned_names().contains(name)
                        || scope
                            .lexical
                            .iter()
                            .any(|(n, term)| n == name || names.read(term, reads).contains(name))
                })
        {
            continue;
        }
        narrowed = Some((name.clone(), indices));
        break;
    }
    let Some((name, indices)) = narrowed else {
        return false;
    };
    remove_family_indices(solver, poly, generated, &indices);
    for (r, at_call) in poly.requires.iter_mut().zip(at_call) {
        if !at_call && r.binders.iter().any(|(n, _)| n == &name) {
            Rc::make_mut(r).binders.retain(|(n, _)| n != &name);
        }
    }
    for r in &mut poly.subtypes {
        retain_comparison_binders(r, |n| n != &name);
    }
    for r in &mut poly.memberships {
        r.binders.retain(|(n, _)| n != &name);
    }
    true
}

/// A plain data function compares its domain invariantly. A function
/// bound on a value's plain view therefore determines that value's keys.
/// The replacement follows the actual argument in the result as well as
/// in other type expressions. Preserve independent demands and definitions.
fn project_key_families(
    solver: &mut Solver,
    poly: &mut PolyType,
    generated: &HashSet<TypeParamId>,
) -> bool {
    #[derive(Default)]
    struct NonPositionReads(ParameterReads);

    impl HeldVisitor for NonPositionReads {
        fn held(&mut self, held: Held) {
            self.0.held(held);
        }

        fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
            self.0.enter_term(term)
        }

        fn type_node(&mut self, ty: &Type) {
            self.0.type_node(ty);
        }

        fn enter_ordering(&mut self, requirement: &Requirement) -> bool {
            let order = requirement
                .ordering()
                .expect("visiting an ordering premise");
            if order.iter.is_some() || !matches!(order.positions, Type::Family { .. }) {
                return true;
            }
            order.capabilities.walk_held(self);
            for premise in &order.assumptions {
                premise.walk_held(self);
            }
            false
        }
    }

    let protected = std::cell::OnceCell::new();
    let mut groups = std::collections::BTreeMap::<Name, Vec<_>>::new();
    let candidates = poly.subtypes.iter().filter_map(|r| {
        let DataBound {
            scope,
            collection,
            domain,
            name,
            ..
        } = projected_data_bound(r)?;
        let (parameter, args) = domain.applied_parameter()?;
        let declaration = poly
            .params
            .iter()
            .position(|p| p.param.id == parameter.id)?;
        if !independent_parameter(poly, generated, &poly.params[declaration])
            || !family_covers_scope(parameter, args, &scope.binders)
            || protected
                .get_or_init(|| {
                    let mut reads = NonPositionReads::default();
                    poly.capability_scheme.walk_held(&mut reads);
                    for definition in poly.subtypes.iter().filter(|r| r.defines_family) {
                        definition.walk_held(&mut reads.0);
                    }
                    // A pointwise comparison can read Keys(c) directly.
                    // Substitution retains the comparison at all its arguments.
                    let endpoints = poly
                        .subtypes
                        .iter()
                        .filter(|r| r.pointwise_binders().is_none())
                        .flat_map(|r| [&r.lower, &r.upper]);
                    let members = poly.memberships.iter().map(|r| &r.ty);
                    reads
                        .0
                        .seen
                        .extend(endpoints.chain(members).filter_map(|ty| {
                            ty.applied_parameter().map(|(parameter, _)| parameter.id)
                        }));
                    reads.0.seen
                })
                .contains(&parameter.id)
        {
            return None;
        }

        let keys = Type::CollectionProjection(crate::ccl::ty::CollectionProjection::keys(
            Rc::clone(collection),
        ));
        let mut reads = ParameterReads::default();
        keys.walk_held(&mut reads);
        if poly.params[declaration..]
            .iter()
            .any(|p| reads.seen.contains(&p.param.id))
        {
            return None;
        }
        Some((
            name,
            declaration,
            pointwise_type_definition(domain.clone(), keys, scope.binders.clone()),
        ))
    });
    // A loop and a lookup can name the same collection's domain under
    // different binders. An application can use one name as its formal
    // domain and the other as its argument type. Check both together.
    for (name, index, equation) in candidates {
        groups
            .entry(name.clone())
            .or_default()
            .push((index, equation));
    }
    let Some(group) = groups.into_values().find_map(|mut group| {
        group.sort_by_key(|(i, ..)| *i);
        group.dedup_by_key(|(i, ..)| *i);
        let witnesses = group.iter().map(|(_, d)| (&d.lower, &d.upper));
        scope_domains_accept_witnesses(solver, poly, witnesses, Side::Pos, &[]).then_some(group)
    }) else {
        return false;
    };
    // Substitute into every trait operand too. Requirement minimization
    // checks whether a retained ordering condition proves Orderable.
    poly.subtypes
        .extend(group.into_iter().map(|(_, definition)| definition));
    substitute_family_definitions(solver, poly)
}

/// The association and the result name the same family at the same arguments.
fn supplies_result(
    solver: &mut Solver,
    binder: &crate::ccl::FunBinder,
    result: &Type,
    member: &Type,
) -> bool {
    matches!((result, member), (Type::FamilyApp(a), Type::FamilyApp(b)) if a.param.id == b.param.id)
        && crate::ccl::ty::cmp_type_for_term(
            &crate::ccl::subst::close_at_binder(solver, binder, member, crate::ccl::Ids::Kept),
            result,
        )
        .is_eq()
}

/// These binders are the function inputs at their own types. An independent
/// quantifier over another value of the same type stays under its own scope.
fn at_inputs(binders: &[(Name, Type)], scope: &[(Name, Type)]) -> bool {
    !binders.is_empty() && binders.iter().all(|(name, ty)| binds(scope, name, ty))
}

fn trait_at_inputs(r: &TraitRequirement, scope: &[(Name, Type)]) -> bool {
    type_only_requirement(r)
        && at_inputs(&r.binders, scope)
        && r.args.iter().any(|ty| {
            r.binders
                .iter()
                .any(|(name, _)| crate::ccl::ccl_utils::is_free_in_type(name, ty))
        })
}

/// Only comparisons discharged at the actual arguments may use the same
/// index projection as the inputs themselves. A quantified comparison
/// about other values must still hold independently of the call.
fn lookup_at_inputs<'a>(
    relation: &'a SubtypeRequirement,
    scope: &[(Name, Type)],
) -> Option<&'a crate::ccl::ty::FamilyApp> {
    let Type::FamilyApp(app) = &relation.lower else {
        return None;
    };
    app.lookup_arguments()?;
    let binders = relation.pointwise_binders()?;
    at_inputs(binders, scope).then_some(app)
}

/// A lookup of the inputs and a proof that determines the result at those
/// inputs are scoped to the call. Other premises keep their own binders.
fn bind_requirements_to_arguments(solver: &mut Solver, poly: &mut PolyType) {
    use crate::ccl::{Ids, subst};
    let Type::Fun {
        binder,
        domain,
        codomain,
        ..
    } = poly.body.former()
    else {
        return;
    };
    let checks_keys = poly
        .subtypes
        .iter()
        .any(|r| matches!(r.upper, Type::CollectionProjection(_)));
    if !checks_keys
        && poly.requires.iter().all(|r| r.binders.is_empty())
        && !poly
            .subtypes
            .iter()
            .any(|r| matches!(&r.lower, Type::FamilyApp(app) if app.lookup_arguments().is_some()))
    {
        return;
    }
    let binder = subst::named_binder(binder);
    let scope = subst::binder_scope(solver, &binder, domain, Ids::Kept);
    let mut lookups = Vec::new();
    if checks_keys {
        let opened = subst::open_at_binder_in(solver, &binder, domain, codomain, Ids::Kept);
        lookups.extend(opened.lookups().into_iter().cloned());
    }
    for r in &mut poly.requires {
        if trait_at_inputs(r, &scope) {
            if checks_keys {
                lookups.extend(r.args.iter().flat_map(Type::lookups).cloned());
            }
        } else if !r.terms.is_empty()
            || r.output_refinement.is_some()
            || !r.binders.iter().any(|(name, _)| binder.binds(name))
            || !r
                .assoc
                .iter()
                .any(|(_, ty)| supplies_result(solver, &binder, codomain, ty))
        {
            continue;
        }
        let mut closed = r.map_types(|ty| subst::close_at_binder(solver, &binder, ty, Ids::Fresh));
        closed.binders.retain(|(name, _)| !binder.binds(name));
        *r = Rc::new(closed);
    }
    for relation in &mut poly.subtypes {
        if let Some(app) = lookup_at_inputs(relation, &scope) {
            lookups.push(app.clone());
            relation.context = None;
            *relation =
                relation.map_types(|ty| subst::close_at_binder(solver, &binder, ty, Ids::Fresh));
        }
    }
    // Wait until projection has decided whether the element type survives.
    // A discarded result must still require a valid key.
    poly.subtypes
        .retain(|r| !lookups.iter().any(|app| r.is_key_of(app)));
}

/// The ordinary solver can decide these types without further capability
/// checking, channel assembly or information from a scheme use.
fn independently_checked(ty: &Type) -> bool {
    closed_witness(ty)
        && read_trait_premises(ty).is_empty()
        && !ty.holds_type(&|part| match part {
            Type::Fun { capabilities, .. } => {
                !capabilities.known_set().is_some_and(|set| set.is_empty())
            }
            Type::ChanDom(..) | Type::BoundedHole(_) => true,
            _ => false,
        })
}

/// A comparison between closed types can leave the scheme once the ordinary
/// subtype prover can establish it without the scheme's assumptions.
fn proves_unconditional_comparison(solver: &mut Solver, relation: &SubtypeRequirement) -> bool {
    !relation.defines_family
        && independently_checked(&relation.lower)
        && independently_checked(&relation.upper)
        && relation.context.as_deref().is_none_or(|context| {
            context.guard.is_none()
                && context.lower.acting_on_type(&relation.lower).is_id()
                && context.upper.acting_on_type(&relation.upper).is_id()
        })
        && super::constrain::proves_closed_subtype(solver, &relation.lower, &relation.upper)
}

/// Kind membership follows from a known type or from every member of a
/// projection's declared witness range.
fn proves_unconditional_membership(
    solver: &mut Solver,
    premise: &crate::ccl::ty::MembershipRequirement,
) -> bool {
    if !premise.kind.children().iter().all(independently_checked) {
        return false;
    }
    let classified = || {
        let Type::CollectionProjection(projection) = premise.ty.former() else {
            return false;
        };
        projection.witness().is_some_and(|witness| {
            witness
                .type_kind()
                .children()
                .iter()
                .all(independently_checked)
        })
    };
    (independently_checked(&premise.ty) || classified())
        && super::constrain::admits_resolved(
            solver,
            &premise.ty,
            &premise.kind,
            &[],
            &super::smt::NoScope,
        )
}

fn trait_bound_proves(
    solver: &mut Solver,
    trait_: &super::traits::Trait,
    member: &super::traits::Assoc,
    demand: &Type,
) -> bool {
    trait_.assoc_bound(member).is_some_and(|declared| {
        if has_function_slot_holes(declared) && has_function_slot_holes(demand) {
            let scope = ComparisonScope::default();
            // A declaration with the same independent slots can supply its
            // choices again at the second occurrence.
            supplies_function_annotation(declared, demand, &scope)
                && supplies_function_annotation(demand, declared, &scope)
        } else {
            closed_witness(declared)
                && closed_witness(demand)
                && super::constrain::proves_closed_subtype(solver, declared, demand)
        }
    })
}

/// Proof indices read by this scheme's held terms and capability premises.
fn read_trait_premises(value: &impl HoldsSolverState) -> HashSet<usize> {
    #[derive(Default)]
    struct Reads {
        nested: usize,
        terms: HashSet<*const HeldTerm>,
        premises: HashSet<usize>,
    }
    impl HeldVisitor for Reads {
        fn held(&mut self, _: Held) {}

        fn type_node(&mut self, ty: &Type) {
            if matches!(ty, Type::Poly(_)) {
                self.nested += 1;
            }
        }

        fn leave_type(&mut self, ty: &Type) {
            if matches!(ty, Type::Poly(_)) {
                self.nested -= 1;
            }
        }

        fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
            self.nested == 0 && self.terms.insert(Rc::as_ptr(term))
        }

        fn trait_premise(&mut self, index: usize) {
            if self.nested == 0 {
                self.premises.insert(index);
            }
        }
    }
    let mut reads = Reads::default();
    value.walk_held(&mut reads);
    reads.premises
}

/// An earlier requirement can supply the same judgment throughout a longer
/// telescope. Compare each domain after renaming the preceding binders.
fn requires_in_prefix(
    solver: &mut Solver,
    proof: &TraitRequirement,
    demand: &TraitRequirement,
) -> bool {
    use crate::ccl::ty::cmp_type_for_term;

    if proof.trait_ != demand.trait_
        || proof.binders.is_empty()
        || proof.binders.len() > demand.binders.len()
        || !type_only_requirement(proof)
        || proof.args.len() != demand.args.len()
        || proof.assoc.len() != demand.assoc.len()
    {
        return false;
    }
    solver.read(|solver| {
        let mut frame = Subst::id();
        let matches = |solver: &mut Solver, frame: &Subst, a: &Type, b: &Type| {
            cmp_type_for_term(&frame.apply_type_in(solver, a), b).is_eq()
        };
        for ((from, a), (to, b)) in proof.binders.iter().zip(&demand.binders) {
            if !matches(solver, &frame, a, b) {
                return false;
            }
            frame = frame.extended_rename(from.clone(), to.clone());
        }
        proof
            .args
            .iter()
            .zip(&demand.args)
            .all(|(a, b)| matches(solver, &frame, a, b))
            && proof
                .assoc
                .iter()
                .zip(&demand.assoc)
                .all(|((member, a), (wanted, b))| member == wanted && matches(solver, &frame, a, b))
    })
}

/// Use a trait's declared bounds and fixed instances, and identify equal
/// requirements while retaining every referenced proof and effect parameter.
fn minimize_requirements(
    solver: &mut Solver,
    poly: &mut PolyType,
    instances: &InstanceTable,
) -> bool {
    if poly.requires.is_empty() {
        return false;
    }
    let closed_operands: Vec<_> = poly
        .requires
        .iter()
        .map(|r| {
            r.terms.is_empty()
                && r.args
                    .iter()
                    .all(|ty| closed_witness(ty) && !ty.holds_type(&Type::is_unresolved))
        })
        .collect();
    let observes_scoped_proofs = poly.requires.iter().any(|r| is_inferred_scoped_trait(r));
    let has_closed_operands = closed_operands.contains(&true);
    let proof_reads =
        (has_closed_operands || observes_scoped_proofs).then(|| read_trait_premises(poly));
    let members: HashSet<_> = if has_closed_operands {
        poly.requires
            .iter()
            .flat_map(|r| r.assoc.iter())
            .filter_map(|(_, ty)| ty.applied_parameter().map(|(parameter, _)| parameter))
            .filter(|parameter| poly.is_member(parameter))
            .map(|parameter| parameter.id)
            .collect()
    } else {
        HashSet::new()
    };
    let mut projected = false;
    let mut derived = Vec::new();
    #[expect(
        clippy::mutable_key_type,
        reason = "requirement equality does not read solver state"
    )]
    let mut canonical = HashMap::<Rc<TraitRequirement>, usize>::new();
    let mut mapping = Vec::with_capacity(poly.requires.len());
    let mut requirements: Vec<Rc<TraitRequirement>> = Vec::new();
    for (position, requirement) in std::mem::take(&mut poly.requires).into_iter().enumerate() {
        let in_scope = |id| poly.params.iter().any(|parameter| parameter.param.id == id);
        let original = requirement
            .trait_
            .is_std(super::traits::StdTrait::Join)
            .then(|| Rc::clone(&requirement));
        let Some(mut requirement) =
            reduce_join_alternatives(solver, &poly.subtypes, in_scope, requirement)
        else {
            mapping.push(None);
            projected = true;
            continue;
        };
        projected |= original.is_some_and(|original| {
            original.args != requirement.args || original.assoc != requirement.assoc
        });
        let unread = proof_reads
            .as_ref()
            .is_some_and(|reads| !reads.contains(&position))
            && requirement.written_at().is_none()
            && requirement.effect_assoc.is_empty()
            && requirement.trait_.effect_assocs.is_empty()
            && !requirement.reads_function_argument();
        if unread && ordering_proves_keys(solver, &poly.capability_scheme, &requirement) {
            mapping.push(None);
            projected = true;
            continue;
        }
        let can_discharge = unread && requirement.trait_.requires.is_empty();
        // Join has no implementation to select. Once the operands are
        // closed, coalesce them exactly as a call would. Its named Output
        // must equal the result, including any independent lower demands.
        if can_discharge
            && closed_operands[position]
            && requirement.binders.is_empty()
            && let Some(alternatives) = requirement.join_alternatives()
            && alternatives.iter().all(independently_checked)
            && let Ok(joined) = solver.read(|solver| {
                let graph = super::compact::compact_closed_join(solver, alternatives);
                super::super::solve::resolve_compact(solver, graph)
            })
            && independently_checked(&joined)
            && !joined.holds_type(&Type::is_unresolved)
        {
            for (_, output) in &requirement.assoc {
                derived.push(SubtypeRequirement::new(joined.clone(), output.clone()));
                derived.push(SubtypeRequirement::new(output.clone(), joined.clone()));
            }
            mapping.push(None);
            projected = true;
            continue;
        }
        let fixed = if closed_operands[position]
            && (can_discharge || !requirement.binders.is_empty() || !requirement.assoc.is_empty())
        {
            solver.read(|solver| {
                instances.unconditional_at(solver, &requirement.trait_, &requirement.args)
            })
        } else {
            None
        };
        let context = fixed.and_then(|_| {
            (!requirement.binders.is_empty()).then(|| {
                Box::new(SubtypeContext {
                    binders: requirement.binders.clone(),
                    lexical: Vec::new(),
                    lower: Subst::id(),
                    upper: Subst::id(),
                    guard: None,
                })
            })
        });
        if !requirement.assoc.is_empty() {
            let requirement = Rc::make_mut(&mut requirement);
            requirement.assoc.retain(|(member, demand)| {
                if requirement
                    .output_refinement
                    .as_ref()
                    .is_some_and(|r| r.assoc == *member)
                {
                    return true;
                }
                if trait_bound_proves(solver, &requirement.trait_, member, demand) {
                    projected = true;
                    return false;
                }
                true
            });
        }
        // A held call still needs the proof. Once the instance is fixed,
        // its associated type demands are ordinary comparisons, regardless
        // of who reads that proof. Preserve any result refinement still
        // attached to a call.
        if let Some(instance) = fixed
            && (can_discharge
                || (!requirement.assoc.is_empty()
                    && requirement.output_refinement.is_none()
                    && requirement.written_at().is_none()))
        {
            let constraints: Option<Vec<_>> = requirement
                .assoc
                .iter()
                .map(|(member, demand)| {
                    if demand
                        .applied_parameter()
                        .is_some_and(|(p, _)| members.contains(&p.id))
                    {
                        return None;
                    }
                    let ty = instance.assoc_ty(member)?;
                    if !closed_witness(&ty)
                        || ty.holds_type(&Type::is_unresolved)
                        || !read_trait_premises(&ty).is_empty()
                    {
                        return None;
                    }
                    let ty = if let Some(refinement) = &requirement.output_refinement
                        && refinement.assoc == *member
                        && crate::ccl::RefinementTemplate::supports_result(&ty)
                        && instance.primitive_refinement(&requirement.trait_, refinement.template)
                    {
                        let node = match requirement.at {
                            Some(crate::ccl::infer_var::Origin::Node(node)) => node,
                            _ => refinement.operands.first()?.node_id(),
                        };
                        let _guard = crate::ccl::provenance::enter(
                            node,
                            "infer.project_trait_refinement",
                            crate::ccl::provenance::Nature::Machinery,
                        );
                        let refined = solver.read(|solver| refinement.refine(solver, ty));
                        if !concrete_witness(&refined)
                            || !read_trait_premises(&refined).is_empty()
                            || !bound_in_scope(&refined, &Telescope::empty(), &|name| {
                                requirement.binders.iter().any(|(binder, _)| binder == name)
                            })
                        {
                            return None;
                        }
                        refined
                    } else {
                        ty
                    };
                    Some(SubtypeRequirement {
                        lower: ty,
                        upper: demand.clone(),
                        context: context.clone(),
                        defines_family: false,
                        origins: (None, requirement.at),
                    })
                })
                .collect();
            if let Some(constraints) = constraints {
                derived.extend(constraints);
                projected = true;
                if can_discharge {
                    mapping.push(None);
                    continue;
                }
                Rc::make_mut(&mut requirement).assoc.clear();
            }
        }
        if fixed.is_some()
            && !requirement.binders.is_empty()
            && requirement.assoc.is_empty()
            && requirement.output_refinement.is_none()
            && requirement.effect_assoc.is_empty()
            && requirement.trait_.effect_assocs.is_empty()
            && requirement.trait_.requires.is_empty()
        {
            // The proof is established at these operands even if a local
            // binder's type is empty. The call still names the same proof.
            Rc::make_mut(&mut requirement).binders.clear();
            projected = true;
        }
        if is_inferred_scoped_trait(&requirement)
            && proof_reads
                .as_ref()
                .is_some_and(|reads| !reads.contains(&position))
            && let Some(index) = requirements
                .iter()
                .position(|proof| requires_in_prefix(solver, proof, &requirement))
        {
            mapping.push(Some(index));
            projected = true;
            continue;
        }
        let index = if let Some(&index) = canonical.get(&requirement) {
            projected = true;
            let existing = Rc::make_mut(&mut requirements[index]);
            for association in &requirement.effect_assoc {
                if !existing.effect_assoc.contains(association) {
                    existing.effect_assoc.push(association.clone());
                }
            }
            index
        } else {
            let index = requirements.len();
            canonical.insert(Rc::clone(&requirement), index);
            requirements.push(requirement);
            index
        };
        mapping.push(Some(index));
    }
    for premise in derived {
        if !poly.subtypes.contains(&premise) {
            poly.subtypes.push(premise);
        }
    }
    poly.requires = requirements;
    for premise in &mut poly.capability_scheme.premises {
        if let CapabilityPremise::TraitEffect { premise, .. } = premise {
            *premise = mapping[*premise].expect("an associated effect has a trait proof");
        }
    }
    if mapping.iter().enumerate().any(|(i, &j)| Some(i) != j) {
        rewrite_premises(
            |r| {
                poly.rewrite_held(r);
            },
            |i| {
                let j = mapping[i].expect("a call premise has a trait proof");
                (j != i).then_some(crate::ccl::expr::CallObligation::Premise(j))
            },
        );
    }
    projected
}

fn ordering_proves_keys(
    solver: &mut Solver,
    scheme: &CapabilityScheme,
    requirement: &TraitRequirement,
) -> bool {
    use crate::ccl::ty::{CollectionPart, cmp_type_for_term};

    if !requirement
        .trait_
        .is_std(super::traits::StdTrait::Orderable)
        || !requirement.terms.is_empty()
        || !requirement.assoc.is_empty()
        || requirement.output_refinement.is_some()
    {
        return false;
    }
    let [a, b] = requirement.args.as_slice() else {
        return false;
    };
    let Type::CollectionProjection(keys) = a else {
        return false;
    };
    if keys.part != CollectionPart::Keys
        || bound_variable(&keys.term, &requirement.binders).is_none()
        || cmp_type_for_term(a, b).is_ne()
    {
        return false;
    }
    // The condition checks every collection of this type. Other
    // binders on the trait premise can only restrict that set.
    let collection = &keys.term.ty;
    scheme.orderings.iter().any(|r| {
        let order = r.ordering().expect("an ordering declaration");
        order.assumptions.is_empty()
            && order.iter.is_none()
            && order
                .quantified_key_source()
                .is_some_and(|ty| cmp_type_for_term(ty, collection).is_eq())
            && order.requires_order(solver)
    })
}

fn rewrite_premises(
    visit: impl FnOnce(&mut dyn HeldRewriter),
    replacement: impl FnMut(usize) -> Option<crate::ccl::expr::CallObligation>,
) {
    visit(&mut premise_rewriter(replacement));
}

fn premise_rewriter(
    replacement: impl FnMut(usize) -> Option<crate::ccl::expr::CallObligation>,
) -> impl HeldRewriter {
    use crate::ccl::expr::CallObligation;
    struct Rebind<F> {
        replacement: F,
        memo: crate::ccl::ccl_utils::PredMemo,
        nested: usize,
    }
    impl<F: FnMut(usize) -> Option<CallObligation>> HeldRewriter for Rebind<F> {
        fn type_node(&mut self, ty: &mut Type) -> bool {
            if matches!(ty, Type::Poly(_)) {
                self.nested += 1;
            }
            false
        }
        fn finish_type(&mut self, ty: &mut Type) -> bool {
            if matches!(ty, Type::Poly(_)) {
                self.nested -= 1;
            }
            false
        }
        fn obligation(&mut self, slot: &mut CallObligation) -> bool {
            if self.nested != 0 {
                return false;
            }
            let CallObligation::Premise(i) = slot else {
                return false;
            };
            let Some(answer) = (self.replacement)(*i) else {
                return false;
            };
            *slot = answer;
            true
        }
        fn held_term(&mut self, held: &mut dyn crate::ccl::ty::TermHolder) -> bool {
            if self.nested != 0 {
                return false;
            }
            let memo = self.memo.clone();
            super::held::rewrite_held_term(&memo, held, |term| term.rewrite_held(self))
        }
    }
    Rebind {
        replacement,
        memo: Default::default(),
        nested: 0,
    }
}

/// Connect each call in a scheme's held terms to the premise instantiated for it.
#[cfg(test)]
pub(in crate::ccl::infer) fn bind_premises<'t>(
    types: impl IntoIterator<Item = &'t mut Type>,
    proofs: &[Rc<super::traits::TraitObligation>],
) {
    let _frame = crate::ccl::provenance::copy_frame("infer.bind_scheme_premises");
    let mut rebind = bind_premises_to(|index| Rc::clone(&proofs[index]));
    for ty in types {
        ty.rewrite_held(&mut rebind);
    }
}

/// Use one rewriter for the types and premises of a use so references to the
/// same predicate also share the same term after attaching their proofs.
pub(in crate::ccl::infer) fn bind_premises_to(
    mut proof: impl FnMut(usize) -> Rc<super::traits::TraitObligation>,
) -> impl HeldRewriter {
    premise_rewriter(move |index| Some(crate::ccl::expr::CallObligation::placed(proof(index))))
}

struct ScopedEndpoint {
    view: usize,
    scope: usize,
    ty: Type,
    frame: Subst,
}

#[derive(Default)]
struct ComparisonScope {
    binders: Vec<(Name, Type)>,
    lexical: Vec<TypeLetExit>,
    edges: Vec<(usize, usize, Origins)>,
    equalities: Vec<(usize, usize)>,
    instantiated_equalities: Vec<(usize, usize)>,
}

/// A comparison does not need an unused binder when another binder in its
/// telescope supplies a value of exactly the same type. Keeping a value at
/// that type matters when the type may be empty.
fn comparison_binders(
    relation: &SubtypeRequirement,
    ctx: &SubtypeContext,
    names: &mut HeldNames,
) -> Vec<(Name, Type)> {
    #[expect(
        clippy::mutable_key_type,
        reason = "the comparison uses detached type equality"
    )]
    let mut domains = HashSet::new();
    if ctx.binders.len() < 2
        || relation.defines_family
        || !ctx.lexical.is_empty()
        || ctx.binders.iter().all(|(_, ty)| domains.insert(ty))
    {
        return ctx.binders.clone();
    }
    let mut read = names.in_framed_type(&relation.lower, &ctx.lower);
    read.extend(names.in_framed_type(&relation.upper, &ctx.upper));
    for (_, ty) in &ctx.binders {
        read.extend(names.in_type(ty, EVERY_READ));
    }
    domains.clear();
    domains.extend(
        ctx.binders
            .iter()
            .filter_map(|(name, ty)| read.contains(name).then_some(ty)),
    );
    ctx.binders
        .iter()
        .filter(|(name, ty)| read.contains(name) || domains.insert(ty))
        .cloned()
        .collect()
}

/// Function arguments in a scheme are referenced by index. Their display
/// names cannot distinguish endpoints, but parameter count, kinds, capability
/// operands and the indices themselves still can. Keep the original type for
/// replay and diagnostics.
struct EndpointKey(Type);

impl EndpointKey {
    fn of(ty: &Type) -> Self {
        fn erase_names(ty: &mut Type) {
            match ty {
                Type::Fun {
                    binder,
                    domain,
                    codomain,
                    ..
                } => {
                    *binder = binder.unread();
                    erase_names(domain);
                    erase_names(codomain);
                }
                Type::Let(_) | Type::Poly(_) => {}
                _ => ty.walk_children_mut(erase_names),
            }
        }
        let mut key = ty.clone();
        erase_names(&mut key);
        Self(key)
    }
}

impl std::hash::Hash for EndpointKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl PartialEq for EndpointKey {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0 && crate::ccl::ty::cmp_type_for_term(&self.0, &other.0).is_eq()
    }
}

impl Eq for EndpointKey {}

/// Unconditional subtype comparisons between typed views. Defining equations
/// add equality edges. Guarded premises remain outside the graph.
#[derive(Default)]
struct SubtypeGraph {
    vertices: Vec<ScopedEndpoint>,
    vertex_ids: HashMap<(usize, usize), usize>,
    scopes: Vec<ComparisonScope>,
    view_count: usize,
    retained: Vec<SubtypeRequirement>,
}

impl SubtypeGraph {
    fn new(relations: &[SubtypeRequirement]) -> Self {
        #[expect(
            clippy::mutable_key_type,
            reason = "type identity does not read solver state"
        )]
        let mut views = HashMap::new();
        let mut graph = Self {
            scopes: vec![ComparisonScope::default()],
            ..Self::default()
        };
        #[expect(clippy::mutable_key_type, reason = "scope types use detached equality")]
        let mut scope_ids = HashMap::<_, Vec<usize>>::new();
        #[expect(
            clippy::mutable_key_type,
            reason = "premise identity does not read solver state"
        )]
        let mut seen = HashMap::<&SubtypeRequirement, usize>::new();
        let identity = Subst::id();
        let mut names = HeldNames::default();
        for relation in relations {
            let context = relation.context.as_deref();
            if !context.is_some_and(|context| context.guard.is_some()) {
                let scope = context
                    .filter(|context| !context.binders.is_empty() || !context.lexical.is_empty())
                    .map_or(0, |context| {
                        let binders = comparison_binders(relation, context, &mut names);
                        let candidates = scope_ids.entry(binders.clone()).or_default();
                        if let Some(&id) = candidates.iter().find(|&&id| {
                            let scope = &graph.scopes[id];
                            scope.lexical.len() == context.lexical.len()
                                && lexical_scope_contains(&scope.lexical, &context.lexical)
                        }) {
                            id
                        } else {
                            let id = graph.scopes.len();
                            graph.scopes.push(ComparisonScope {
                                binders,
                                lexical: context.lexical.clone(),
                                ..Default::default()
                            });
                            candidates.push(id);
                            id
                        }
                    });
                let (lower_frame, upper_frame) = context
                    .map(|c| (&c.lower, &c.upper))
                    .unwrap_or((&identity, &identity));
                let lower = graph.endpoint(&mut views, scope, &relation.lower, lower_frame);
                let upper = graph.endpoint(&mut views, scope, &relation.upper, upper_frame);
                if relation.defines_family {
                    graph.scopes[scope].equalities.push((lower, upper));
                } else {
                    graph.scopes[scope]
                        .edges
                        .push((lower, upper, relation.origins));
                    continue;
                }
            }
            if let Some(&index) = seen.get(relation) {
                let origin = &mut graph.retained[index].origins;
                origin.0 = origin.0.or(relation.origins.0);
                origin.1 = origin.1.or(relation.origins.1);
            } else {
                seen.insert(relation, graph.retained.len());
                graph.retained.push(relation.clone());
            }
        }
        graph
    }

    #[expect(
        clippy::mutable_key_type,
        reason = "view identity does not read solver state"
    )]
    fn endpoint(
        &mut self,
        views: &mut HashMap<EndpointKey, Vec<usize>>,
        scope: usize,
        ty: &Type,
        frame: &Subst,
    ) -> usize {
        let candidates = views.entry(EndpointKey::of(ty)).or_default();
        let view = candidates
            .iter()
            .find_map(|&index| {
                let endpoint = &self.vertices[index];
                endpoint
                    .frame
                    .cmp_for_scheme(frame)
                    .is_eq()
                    .then_some(endpoint.view)
            })
            .unwrap_or_else(|| {
                let fresh = self.view_count;
                self.view_count += 1;
                candidates.push(self.vertices.len());
                fresh
            });
        *self.vertex_ids.entry((view, scope)).or_insert_with(|| {
            let index = self.vertices.len();
            self.vertices.push(ScopedEndpoint {
                view,
                scope,
                ty: ty.clone(),
                frame: frame.clone(),
            });
            index
        })
    }

    /// Include the types defined by this comparison's views. Their existing
    /// definitions supply the equalities when the scheme is used.
    fn add_defined_views(&mut self, solver: &mut Solver) {
        let definitions: HashMap<_, _> = self
            .scopes
            .iter()
            .filter(|scope| scope.lexical.is_empty())
            .flat_map(|scope| {
                scope.equalities.iter().filter_map(|&(lower, upper)| {
                    let formal = &self.vertices[lower];
                    let (parameter, args) = formal.ty.applied_parameter()?;
                    (formal.frame.is_id() && family_covers_scope(parameter, args, &scope.binders))
                        .then_some((parameter.id, (lower, upper)))
                })
            })
            .collect();
        let reads_keys = |endpoint: &ScopedEndpoint| {
            endpoint.frame.is_id()
                && matches!(crate::ccl::ty::TypeLet::peel(&endpoint.ty).1,
                Type::CollectionProjection(p) if p.part == crate::ccl::ty::CollectionPart::Keys)
        };
        if definitions.is_empty() && !self.vertices.iter().any(reads_keys) {
            return;
        }
        #[expect(clippy::mutable_key_type, reason = "scheme type identity is detached")]
        let mut views = HashMap::<EndpointKey, Vec<usize>>::new();
        for (index, endpoint) in self.vertices.iter().enumerate() {
            views
                .entry(EndpointKey::of(&endpoint.ty))
                .or_default()
                .push(index);
        }
        let original_endpoints = self.vertices.len();
        let mut index = 0;
        while index < self.vertices.len() {
            let current = index;
            index += 1;
            let actual = &self.vertices[current];
            let scope = actual.scope;
            let definition = actual
                .ty
                .applied_parameter()
                .and_then(|(parameter, _)| definitions.get(&parameter.id).copied());
            // The typed key yields its domain once. Family definitions name
            // earlier declarations, so their continuation is finite as well.
            let key = current < original_endpoints && reads_keys(actual);
            if !key && definition.is_none() {
                continue;
            }
            // A definition applies unchanged under a typed renaming, even
            // in a larger telescope. Contract that endpoint onto its value.
            // Other instances can still establish paths through the graph.
            let rename = definition.and_then(|(formal, value)| {
                if current == formal || !actual.frame.is_id() {
                    return None;
                }
                definition_alpha_rename(
                    &self.vertices[formal],
                    actual,
                    &self.scopes[scope],
                    &self.vertices[value],
                )
            });
            let contract = rename.is_some();

            let Some((ty, frame)) = solver.read(|solver| {
                if key {
                    return super::constrain::keys_view(solver, &actual.ty);
                }
                let (lower, upper) = definition?;
                let formal = &self.vertices[lower];
                let ambient = &self.scopes[scope];
                let source = &self.scopes[formal.scope];
                let definition = &self.vertices[upper];
                let into = if let Some(rename) = rename {
                    rename
                } else if actual.frame.is_id() {
                    family_instance_subst(solver, formal, source, actual, ambient)?
                } else {
                    framed_family_instance_subst(solver, formal, source, actual, ambient)?
                };
                Some(instantiate_comparison_endpoint(solver, definition, into))
            }) else {
                continue;
            };
            let frame = frame.copying(crate::ccl::Ids::Fresh);
            let instance = self.endpoint(&mut views, scope, &ty, &frame);
            if current != instance {
                if contract {
                    self.scopes[scope].equalities.push((current, instance));
                } else {
                    self.scopes[scope]
                        .instantiated_equalities
                        .push((current, instance));
                }
            }
        }
    }

    fn definitions(&self) -> HashMap<TypeParamId, &SubtypeRequirement> {
        self.retained
            .iter()
            .filter_map(|r| {
                r.defined_parameter()
                    .map(|(parameter, _)| (parameter.id, r))
            })
            .collect()
    }

    /// A cycle establishes equality throughout the given telescope, using
    /// any premise quantified over binders present in that telescope.
    fn equality_components(&self, scope: usize) -> Vec<Vec<usize>> {
        let mut index = HashMap::new();
        let mut representatives = Vec::new();
        let mut node = |vertex: usize| {
            let view = &self.vertices[vertex];
            let id = *index.entry(view.view).or_insert_with(|| {
                let id = representatives.len();
                representatives.push(vertex);
                id
            });
            if view.scope == scope {
                representatives[id] = vertex;
            }
            id
        };
        let mut links = Vec::new();
        for smaller in &self.scopes {
            if !scope_contains(&self.scopes[scope], smaller) {
                continue;
            }
            for &(lower, upper, _) in &smaller.edges {
                links.push((node(lower), node(upper)));
                // A parameter above Int is Int even when a trait also reads it.
                let ty = &self.vertices[lower].ty;
                if whole_atom(ty) {
                    links.push((node(upper), node(lower)));
                }
            }
            for &(lower, upper) in smaller
                .equalities
                .iter()
                .chain(&smaller.instantiated_equalities)
            {
                let (lower, upper) = (node(lower), node(upper));
                links.push((lower, upper));
                links.push((upper, lower));
            }
        }
        let mut edges = vec![Vec::new(); representatives.len()];
        for (lower, upper) in links {
            edges[lower].push(upper);
        }
        crate::util::strongly_connected(&edges)
            .into_iter()
            .filter(|c| c.len() > 1)
            // Two unequal whole atoms in one component witness a conflict.
            // Keep the contributions for resolution, which reports both
            // sources. Picking either one would turn the other into a bound
            // violation whose direction depends on the order of traversal.
            .filter(|c| {
                let mut atoms = c
                    .iter()
                    .map(|&v| &self.vertices[representatives[v]].ty)
                    .filter(|ty| whole_atom(ty));
                atoms.next().is_none_or(|first| atoms.all(|ty| ty == first))
            })
            .map(|c| c.into_iter().map(|view| representatives[view]).collect())
            .collect()
    }

    fn relation(&self, lower: usize, upper: usize, at: Origins) -> SubtypeRequirement {
        let (lower, upper) = (&self.vertices[lower], &self.vertices[upper]);
        let mut relation = SubtypeRequirement::new(lower.ty.clone(), upper.ty.clone()).at(at);
        if lower.scope != 0 || !lower.frame.is_id() || !upper.frame.is_id() {
            relation.context = Some(Box::new(SubtypeContext {
                lexical: self.scopes[lower.scope].lexical.clone(),
                binders: self.scopes[lower.scope].binders.clone(),
                lower: lower.frame.clone(),
                upper: upper.frame.clone(),
                guard: None,
            }));
        }
        relation
    }

    fn define(&mut self, family: usize, anchor: usize) {
        let scope = self.vertices[family].scope;
        let view = self.vertices[anchor].view;
        let anchor = *self.vertex_ids.entry((view, scope)).or_insert_with(|| {
            let id = self.vertices.len();
            let source = &self.vertices[anchor];
            self.vertices.push(ScopedEndpoint {
                view,
                scope,
                ty: source.ty.clone(),
                frame: source.frame.clone(),
            });
            id
        });
        let mut definition = self.relation(family, anchor, (None, None));
        definition.defines_family = true;
        self.scopes[scope].equalities.push((family, anchor));

        self.retained.push(definition);
    }

    /// Contract defining equalities onto their anchors and retain a
    /// reachability basis of the remaining comparisons.
    fn basis(self, solver: &mut Solver) -> Vec<SubtypeRequirement> {
        let equalities: Vec<_> = self
            .scopes
            .iter()
            .flat_map(|scope| scope.equalities.iter().copied())
            .collect();
        let mut representative: Vec<_> = (0..self.vertices.len()).collect();
        if !equalities.is_empty() {
            let defined: HashSet<_> = equalities.iter().map(|&(lower, _)| lower).collect();
            let mut neighbors = vec![Vec::new(); self.vertices.len()];
            for &(lower, upper) in &equalities {
                neighbors[lower].push(upper);
                neighbors[upper].push(lower);
            }
            for class in crate::util::strongly_connected(&neighbors) {
                let rep = *class
                    .iter()
                    .min_by_key(|&&vertex| (defined.contains(&vertex), vertex))
                    .unwrap();
                for vertex in class {
                    representative[vertex] = rep;
                }
            }
        }
        let mut origins = HashMap::new();
        for &(lower, upper, at) in self.scopes.iter().flat_map(|scope| &scope.edges) {
            let (lower, upper) = (representative[lower], representative[upper]);
            if lower == upper {
                continue;
            }
            let origin = origins.entry((lower, upper)).or_insert((None, None));
            origin.0 = origin.0.or(at.0);
            origin.1 = origin.1.or(at.1);
        }
        let mut basis = directed_basis(self.vertices.len(), origins);
        remove_scope_implied_edges(
            solver,
            &mut basis,
            &equalities,
            &self.vertices,
            &self.scopes,
            self.view_count,
        );
        remove_alpha_implied_edges(solver, &mut basis, &self.vertices, &self.scopes);
        // A graph walk visits sibling components in reverse order. Restore
        // the endpoints' order of appearance so a further reduction round
        // cannot reverse independent demands on the same parameter.
        basis.sort_unstable_by_key(|&(a, b, _)| (a, b));
        let mut result: Vec<_> = basis
            .into_iter()
            .map(|(a, b, at)| self.relation(a, b, at))
            .collect();
        result.extend(self.retained);
        result
    }
}

#[cfg(test)]
fn subtype_basis(relations: Vec<SubtypeRequirement>) -> Vec<SubtypeRequirement> {
    SubtypeGraph::new(&relations).basis(&mut Solver::new())
}

fn scope_contains(ambient: &ComparisonScope, smaller: &ComparisonScope) -> bool {
    let mut binders = ambient.binders.iter();
    smaller
        .binders
        .iter()
        .all(|binder| binders.any(|at| at == binder))
        && lexical_scope_contains(&ambient.lexical, &smaller.lexical)
}

fn lexical_scope_contains(ambient: &[TypeLetExit], smaller: &[TypeLetExit]) -> bool {
    smaller.iter().all(|(name, definition)| {
        ambient.iter().any(|(other, term)| {
            name == other
                && (Rc::ptr_eq(definition, term)
                    || crate::ccl::eq_term_modulo_ty_slots(definition, term))
        })
    })
}

/// Use a universally quantified family comparison at a set of arguments
/// already compared in the ambient scope. Every formal receives an argument
/// at its declared type, including arguments read by later formal types.
fn family_instance_subst(
    solver: &mut Solver,
    formal: &ScopedEndpoint,
    formal_scope: &ComparisonScope,
    actual: &ScopedEndpoint,
    ambient: &ComparisonScope,
) -> Option<Subst> {
    if formal.view == actual.view || !actual.frame.is_id() {
        return None;
    }
    typed_family_instance_subst(
        solver,
        &formal.ty,
        &formal_scope.binders,
        &actual.ty,
        |_, name, ty| binds(&ambient.binders, name, ty),
    )
}

fn typed_family_instance_subst(
    solver: &mut Solver,
    formal: &Type,
    formal_binders: &[(Name, Type)],
    actual: &Type,
    mut actual_domain: impl FnMut(&mut Solver, &Name, &Type) -> bool,
) -> Option<Subst> {
    use crate::ccl::{TypedExprNode, ty::cmp_type_for_term};

    let (parameter, indices) = formal.applied_parameter()?;
    let (observed, args) = actual.applied_parameter()?;
    if observed.id != parameter.id || args.len() != indices.len() {
        return None;
    }
    for actual in args {
        let TypedExprNode::Var(arg) = &actual.term.node else {
            return None;
        };
        if !actual_domain(solver, arg, &actual.term.ty) {
            return None;
        }
    }
    let into = family_argument_substitution(indices, args)?;
    for (formal, actual) in indices.iter().zip(args) {
        let TypedExprNode::Var(name) = &formal.term.node else {
            unreachable!("the family names each bound variable")
        };
        let (_, domain) = formal_binders.iter().find(|(n, _)| n == name)?;
        let expected = into.apply_type_in(solver, domain);
        if cmp_type_for_term(&expected, &actual.term.ty).is_ne() {
            return None;
        }
    }
    Some(into)
}

fn family_argument_substitution(
    indices: &[crate::ccl::ty::FamilyArg],
    args: &[crate::ccl::ty::FamilyArg],
) -> Option<Subst> {
    use crate::ccl::TypedExprNode;

    if args
        .iter()
        .any(|actual| !matches!(actual.term.node, TypedExprNode::Var(_)))
    {
        return None;
    }
    let names = indices.iter().map(|formal| {
        let TypedExprNode::Var(name) = &formal.term.node else {
            unreachable!("a definition names each formal argument");
        };
        name
    });
    Some(Subst::family_arguments(names, args))
}

/// A defining equation still holds under a witness projection. Check its
/// arguments in the resulting scope and carry the original frame through
/// the entire equation, including the type that it defines.
fn framed_family_instance_subst(
    solver: &mut Solver,
    formal: &ScopedEndpoint,
    formal_scope: &ComparisonScope,
    actual: &ScopedEndpoint,
    ambient: &ComparisonScope,
) -> Option<Subst> {
    use crate::ccl::{
        Ids, TypedExprNode,
        subst::{Elim, Mapping},
    };

    let (binders, witnesses, operations) = actual.frame.parts();
    if !witnesses.is_empty()
        || !operations
            .iter()
            .all(|operation| matches!(operation, Elim::Kind(..)))
        || !binders.values().all(|mapping| match mapping {
            Mapping::Rename(_) => true,
            Mapping::Discharge(term) => matches!(term.node, TypedExprNode::Var(_)),
            Mapping::Let(_) | Mapping::Join(..) => false,
        })
    {
        return None;
    }
    let frame = actual.frame.clone().copying(Ids::Kept);
    let materialized = ScopedEndpoint {
        ty: frame.apply_type_in(solver, &actual.ty),
        frame: Subst::id(),
        view: actual.view,
        scope: actual.scope,
    };
    family_instance_subst(solver, formal, formal_scope, &materialized, ambient)?;
    let (_, indices) = formal.ty.applied_parameter()?;
    let (_, args) = actual.ty.applied_parameter()?;
    let arguments = family_argument_substitution(indices, args)?;
    Some(Subst::then(solver, &arguments, &frame))
}

/// Use a renaming for a typed instance that gives every index a distinct
/// binder in the target telescope. Witness projection can keep that scope.
fn definition_alpha_rename(
    formal: &ScopedEndpoint,
    actual: &ScopedEndpoint,
    scope: &ComparisonScope,
    definition: &ScopedEndpoint,
) -> Option<Subst> {
    use crate::ccl::TypedExprNode;

    let (_, indices) = formal.ty.applied_parameter()?;
    let (parameter, args) = actual.ty.applied_parameter()?;
    family_variables(parameter, args, &scope.binders)?;
    let correspondence: Vec<_> = indices
        .iter()
        .zip(args)
        .map(|(formal, actual)| {
            let (TypedExprNode::Var(from), TypedExprNode::Var(to)) =
                (&formal.term.node, &actual.term.node)
            else {
                unreachable!("a typed scope correspondence reads binders");
            };
            (from, to)
        })
        .collect();
    let free = HeldNames::default().in_framed_type(&definition.ty, &definition.frame);
    if correspondence
        .iter()
        .any(|&(_, to)| free.contains(to) && !correspondence.iter().any(|&(from, _)| from == to))
    {
        return None;
    }
    Some(
        correspondence
            .into_iter()
            .fold(Subst::id(), |frame, (from, to)| {
                frame.extended_rename(from, to)
            }),
    )
}

fn instantiate_comparison_endpoint(
    solver: &mut Solver,
    endpoint: &ScopedEndpoint,
    into: Subst,
) -> (Type, Subst) {
    let frame = endpoint.frame.clone().copying(crate::ccl::Ids::Kept);
    let into = into.copying(crate::ccl::Ids::Kept);
    let frame = Subst::then_on_type(solver, &frame, &into, &endpoint.ty);
    if frame.is_term_substitution() {
        (frame.apply_type_in(solver, &endpoint.ty), Subst::id())
    } else {
        (endpoint.ty.clone(), frame.acting_on_type(&endpoint.ty))
    }
}

type FamilyComparisonSites = HashMap<TypeParamId, Vec<(usize, usize, usize, bool)>>;

/// Extra paths through typed instances of pointwise comparisons. Only views
/// recorded in the ambient telescope become vertices in the proof.
fn scoped_family_instances(
    solver: &mut Solver,
    scope: &ComparisonScope,
    vertices: &[ScopedEndpoint],
    scopes: &[ComparisonScope],
    ambient: &[usize],
    templates: &FamilyComparisonSites,
) -> HashMap<usize, Vec<(usize, usize)>> {
    use crate::ccl::ty::cmp_type_for_term;

    if templates.is_empty() {
        return HashMap::new();
    }
    let mut applicable = ambient
        .iter()
        .filter_map(|&index| {
            let actual = &vertices[index];
            let (parameter, _) = actual.ty.applied_parameter()?;
            let sites = templates.get(&parameter.id)?;
            actual.frame.is_id().then_some((actual, sites))
        })
        .peekable();
    if applicable.peek().is_none() {
        return HashMap::new();
    }
    #[expect(clippy::mutable_key_type, reason = "scheme type identity is detached")]
    let mut views = HashMap::<&Type, Vec<&ScopedEndpoint>>::new();
    for &index in ambient {
        let endpoint = &vertices[index];
        views.entry(&endpoint.ty).or_default().push(endpoint);
    }
    let mut instantiated = HashMap::<_, Vec<_>>::new();
    for (actual, sites) in applicable {
        for &(formal, other, edge, formal_is_lower) in sites {
            let (formal, other) = (&vertices[formal], &vertices[other]);
            let instance = solver.read(|solver| {
                let into =
                    family_instance_subst(solver, formal, &scopes[formal.scope], actual, scope)?;
                let (ty, frame) = instantiate_comparison_endpoint(solver, other, into);
                views
                    .get(&ty)?
                    .iter()
                    .find(|candidate| {
                        cmp_type_for_term(&candidate.ty, &ty).is_eq()
                            && candidate.frame.cmp_for_scheme(&frame).is_eq()
                    })
                    .map(|endpoint| endpoint.view)
            });
            if let Some(other) = instance {
                let (lower, upper) = if formal_is_lower {
                    (actual.view, other)
                } else {
                    (other, actual.view)
                };
                instantiated.entry(lower).or_default().push((upper, edge));
            }
        }
    }
    instantiated
}

fn has_function_slot_holes(ty: &Type) -> bool {
    use crate::ccl::ty::FunKind;

    let Type::Fun {
        domain,
        codomain,
        fun_kind,
        ..
    } = ty
    else {
        return false;
    };
    (matches!(fun_kind, FunKind::Compute | FunKind::Data(None))
        || matches!(fun_kind, FunKind::Var(kind) if kind.is_hole()))
        && (matches!(&**domain, Type::Hole) || matches!(&**codomain, Type::Hole))
}

/// A type can witness an independently inferred annotation slot when all
/// its reads are available where the slot is inferred.
fn supplies_function_annotation(witness: &Type, demand: &Type, scope: &ComparisonScope) -> bool {
    use crate::ccl::free_names::names_in_type_with_capabilities;
    use crate::ccl::subst::binder_reads;
    use crate::ccl::ty::{FunBinder, FunKind, cmp_capabilities_for_term, cmp_type_for_term};

    let (
        Type::Fun {
            binder,
            domain,
            codomain,
            fun_kind,
            capabilities,
        },
        Type::Fun {
            binder: expected_binder,
            domain: expected_domain,
            codomain: expected_codomain,
            fun_kind: expected_kind,
            capabilities: expected_capabilities,
        },
    ) = (witness, demand)
    else {
        return false;
    };
    let supplies = |ty: &Type, expected: &Type| {
        if matches!(expected, Type::Hole) {
            matches!(ty, Type::Hole)
                || (closed_witness(ty) && !ty.holds_type(&|ty| matches!(ty, Type::BoundedHole(_))))
        } else {
            cmp_type_for_term(ty, expected).is_eq()
        }
    };
    // Two data annotations can leave the kind and the domain to the
    // collection. The same choices then witness both domains.
    let shared_domain = matches!((&**domain, &**expected_domain), (Type::Hole, Type::Hole))
        && matches!(fun_kind, FunKind::Var(kind) if kind.is_hole())
        && matches!(expected_kind, FunKind::Var(kind) if kind.is_hole());
    if !(shared_domain || fun_kind == expected_kind)
        || binder.parameter_count() != expected_binder.parameter_count()
        || cmp_capabilities_for_term(capabilities, expected_capabilities).is_ne()
        || !(shared_domain || supplies(domain, expected_domain))
    {
        return false;
    }
    let same_binders = binder == expected_binder
        || (!binder_reads(binder, codomain) && !binder_reads(expected_binder, expected_codomain));
    if !matches!(&**expected_codomain, Type::Hole) {
        return same_binders && supplies(codomain, expected_codomain);
    }
    if same_binders && supplies(codomain, expected_codomain) {
        return true;
    }
    let covers_binders = match (binder, expected_binder) {
        (FunBinder::None, _) | (FunBinder::Whole(_), FunBinder::Whole(_)) => true,
        (FunBinder::Parameters(actual), FunBinder::Parameters(expected)) => actual
            .iter()
            .zip(expected)
            .all(|(actual, expected)| actual.is_none() || expected.is_some()),
        _ => false,
    };
    covers_binders
        && !super::held::has_solver_handles(codomain)
        && !crate::ccl::ty::has_free_witness_ref(codomain, &[])
        && !codomain.holds_type(&|ty| {
            matches!(
                ty,
                Type::Hole
                    | Type::SharedHole(_)
                    | Type::BoundedHole(_)
                    | Type::BarrierHole(_)
                    | Type::Undetermined(_)
            )
        })
        && names_in_type_with_capabilities(witness).iter().all(|name| {
            scope.binders.iter().any(|(bound, _)| name == bound)
                || scope.lexical.iter().any(|(bound, _)| name == bound)
        })
}

/// A premise quantified over a typed subscope also holds in the larger scope.
/// Remove an edge when a retained path reaches its target or supplies its
/// annotation. A fresh hole is local to that demand, so it is only a goal.
fn remove_scope_implied_edges(
    solver: &mut Solver,
    basis: &mut Vec<(usize, usize, Origins)>,
    equalities: &[(usize, usize)],
    vertices: &[ScopedEndpoint],
    scopes: &[ComparisonScope],
    view_count: usize,
) {
    let has_annotation =
        |upper: &ScopedEndpoint| upper.frame.is_id() && has_function_slot_holes(&upper.ty);
    let has_annotations = basis
        .iter()
        .any(|&(_, upper, _)| has_annotation(&vertices[upper]));
    if scopes.len() == 1 && !has_annotations {
        return;
    }
    let mut outgoing = vec![Vec::new(); view_count];
    let mut in_scope = vec![Vec::new(); scopes.len()];
    let mut occupied = vec![false; scopes.len()];
    let mut scope_vertices = vec![Vec::new(); scopes.len()];
    let mut view_endpoint = if has_annotations {
        vec![0; view_count]
    } else {
        Vec::new()
    };
    for (i, vertex) in vertices.iter().enumerate() {
        scope_vertices[vertex.scope].push(i);
        if has_annotations {
            view_endpoint[vertex.view] = i;
        }
    }
    let mut templates = FamilyComparisonSites::new();
    for (index, &(lower, upper, _)) in basis.iter().enumerate() {
        let (from, to) = (&vertices[lower], &vertices[upper]);
        outgoing[from.view].push((to.view, from.scope, Some(index)));
        in_scope[from.scope].push(index);
        occupied[from.scope] = true;
        let scope = &scopes[from.scope];
        if scope.lexical.is_empty() && !scope.binders.is_empty() {
            for (formal, other, formal_is_lower) in [(lower, upper, true), (upper, lower, false)] {
                let endpoint = &vertices[formal];
                if endpoint.scope == from.scope
                    && endpoint.frame.is_id()
                    && let Some((parameter, indices)) = endpoint.ty.applied_parameter()
                    && parameter.opened_at.is_some()
                    && family_covers_scope(parameter, indices, &scope.binders)
                {
                    templates.entry(parameter.id).or_default().push((
                        formal,
                        other,
                        index,
                        formal_is_lower,
                    ));
                }
            }
        }
    }
    for &(lower, upper) in equalities.iter().chain(
        scopes
            .iter()
            .flat_map(|scope| &scope.instantiated_equalities),
    ) {
        let (from, to) = (&vertices[lower], &vertices[upper]);
        outgoing[from.view].push((to.view, from.scope, None));
        outgoing[to.view].push((from.view, from.scope, None));
        occupied[from.scope] = true;
    }

    let mut order: Vec<_> = (usize::from(!has_annotations)..scopes.len()).collect();
    let size = |scope: &ComparisonScope| (scope.binders.len(), scope.lexical.len());
    order.sort_unstable_by_key(|&id| (size(&scopes[id]), id));
    let mut removed = vec![false; basis.len()];
    let mut visited = vec![usize::MAX; view_count];
    let mut pending = Vec::new();
    for scope in order {
        if in_scope[scope].is_empty() {
            continue;
        }
        let mut available: Vec<_> = scopes
            .iter()
            .enumerate()
            .map(|(id, smaller)| {
                occupied[id]
                    && size(smaller) < size(&scopes[scope])
                    && scope_contains(&scopes[scope], smaller)
            })
            .collect();
        let instances = scoped_family_instances(
            solver,
            &scopes[scope],
            vertices,
            scopes,
            &scope_vertices[scope],
            &templates,
        );
        let has_other_paths = !instances.is_empty()
            || !scopes[scope].instantiated_equalities.is_empty()
            || available.iter().any(|&present| present);
        available[scope] = true;
        for &index in &in_scope[scope] {
            let (lower, upper, _) = basis[index];
            let upper = &vertices[upper];
            let annotation = has_annotations && has_annotation(upper);
            if !has_other_paths && !annotation {
                continue;
            }
            let from = vertices[lower].view;
            removed[index] = true;
            pending.clear();
            pending.push(from);
            let mut proved = false;
            while let Some(view) = pending.pop() {
                if visited[view] == index {
                    continue;
                }
                visited[view] = index;
                if view == upper.view
                    || (annotation
                        && vertices[view_endpoint[view]].frame.is_id()
                        && supplies_function_annotation(
                            &vertices[view_endpoint[view]].ty,
                            &upper.ty,
                            &scopes[scope],
                        ))
                {
                    proved = true;
                    break;
                }
                pending.extend(
                    outgoing[view]
                        .iter()
                        .filter(|(_, at, edge)| {
                            available[*at] && edge.is_none_or(|edge| !removed[edge])
                        })
                        .map(|&(next, _, _)| next),
                );
                pending.extend(
                    instances
                        .get(&view)
                        .into_iter()
                        .flatten()
                        .filter_map(|&(next, edge)| (!removed[edge]).then_some(next)),
                );
            }
            removed[index] = proved;
        }
    }
    let mut index = 0;
    basis.retain(|_| {
        let keep = !removed[index];
        index += 1;
        keep
    });
}

/// Compare pointwise premises under the same typed quantifiers, regardless of
/// the names those quantifiers bind. The renames are proof views only: retained
/// premises keep their original binders, frames and diagnostic origins.
fn remove_alpha_implied_edges(
    solver: &mut Solver,
    basis: &mut Vec<(usize, usize, Origins)>,
    vertices: &[ScopedEndpoint],
    scopes: &[ComparisonScope],
) {
    use super::held::has_solver_handles;

    let mut edges = vec![Vec::new(); scopes.len()];
    for (i, &(lower, upper, _)) in basis.iter().enumerate() {
        if vertices[lower].frame.is_id() && vertices[upper].frame.is_id() {
            edges[vertices[lower].scope].push(i);
        }
    }

    let mut by_arity = HashMap::<usize, Vec<usize>>::new();
    for (id, scope) in scopes.iter().enumerate() {
        if !edges[id].is_empty() && !scope.binders.is_empty() && scope.lexical.is_empty() {
            by_arity.entry(scope.binders.len()).or_default().push(id);
        }
    }
    let mut removed = HashSet::new();
    for (arity, scopes_at_arity) in by_arity {
        if scopes_at_arity.len() < 2 {
            continue;
        }
        let names: Vec<_> = (0..arity).map(|_| Name::fresh("__basis")).collect();
        let mut groups = HashMap::<Vec<Type>, Vec<(usize, Subst)>>::new();
        for id in scopes_at_arity {
            let binders = &scopes[id].binders;
            if binders.iter().any(|(_, domain)| has_solver_handles(domain)) {
                continue;
            }
            let rename = binders
                .iter()
                .zip(&names)
                .fold(Subst::id(), |map, ((from, _), to)| {
                    map.extended_rename(from, to)
                });
            let domains = binders
                .iter()
                .map(|(_, ty)| rename.apply_type_in(solver, ty))
                .collect();
            groups.entry(domains).or_default().push((id, rename));
        }
        for group in groups.into_values().filter(|group| group.len() > 1) {
            #[expect(
                clippy::mutable_key_type,
                reason = "type identity does not read solver state"
            )]
            let mut views = HashMap::<Type, usize>::new();
            let mut numbers = HashMap::<usize, Option<usize>>::new();
            let mut occurrences = Vec::new();
            let mut original = HashMap::new();
            for (scope, rename) in group {
                let mut view = |id| {
                    *numbers.entry(id).or_insert_with(|| {
                        let ty = &vertices[id].ty;
                        if has_solver_handles(ty) {
                            return None;
                        }
                        let ty = rename.apply_type_in(solver, ty);
                        let index = views.len();
                        Some(*views.entry(ty).or_insert(index))
                    })
                };
                for &index in &edges[scope] {
                    let (lower, upper, at) = basis[index];
                    let (Some(lower), Some(upper)) = (view(lower), view(upper)) else {
                        continue;
                    };
                    // Reflexive comparisons need no premise.
                    if lower != upper {
                        original.entry((lower, upper)).or_insert((index, at));
                    }
                    occurrences.push(index);
                }
            }
            let arcs = original
                .iter()
                .map(|(&ends, &(_, at))| (ends, at))
                .collect();
            let chosen: Option<Vec<_>> = directed_basis(views.len(), arcs)
                .into_iter()
                .map(|(lower, upper, _)| original.get(&(lower, upper)).map(|&(index, _)| index))
                .collect();
            // A basis of an equality component may synthesize a cycle. This
            // pass only removes edges, so keep that group if the cycle did
            // not use original comparisons.
            if let Some(chosen) = chosen {
                removed.extend(occurrences);
                for index in chosen {
                    removed.remove(&index);
                }
            }
        }
    }
    let mut index = 0;
    basis.retain(|_| {
        let keep = !removed.contains(&index);
        index += 1;
        keep
    });
}

type Origins = (
    Option<crate::ccl::infer_var::Origin>,
    Option<crate::ccl::infer_var::Origin>,
);

/// Directed reachability basis shared by subtype and reciprocal kind
/// relations. The input vertices have no implicit semantics beyond their
/// directed arcs. Diagnostics are carried along where provided.
fn directed_basis(
    vertices: usize,
    origins: HashMap<(usize, usize), Origins>,
) -> Vec<(usize, usize, Origins)> {
    let mut edges = vec![Vec::<usize>::new(); vertices];
    for &(lower, upper) in origins.keys() {
        edges[lower].push(upper);
    }
    for successors in &mut edges {
        successors.sort_unstable();
    }
    let components = crate::util::strongly_connected(&edges);
    let mut component_of = vec![0; vertices];
    for (i, members) in components.iter().enumerate() {
        for &member in members {
            component_of[member] = i;
        }
    }
    let mut arcs = vec![std::collections::BTreeMap::new(); components.len()];
    for (&(lower, upper), &at) in &origins {
        let (a, b) = (component_of[lower], component_of[upper]);
        if a != b {
            arcs[a]
                .entry(b)
                .and_modify(|edge: &mut (usize, usize, _)| {
                    if (lower, upper) < (edge.0, edge.1) {
                        *edge = (lower, upper, at);
                    }
                })
                .or_insert((lower, upper, at));
        }
    }
    let mut result = Vec::new();
    for members in &components {
        if members.len() <= 1 {
            continue;
        }
        let mut members = members.clone();
        members.sort_unstable();
        let at = members
            .iter()
            .flat_map(|&from| {
                let origins = &origins;
                edges[from]
                    .iter()
                    .filter_map(move |&to| origins.get(&(from, to)).copied())
            })
            .fold((None, None), |(a, b), (c, d)| (a.or(c), b.or(d)));
        for (&a, &b) in members.iter().zip(members.iter().cycle().skip(1)) {
            result.push((a, b, at));
        }
    }
    // Tarjan emits components in reverse topological order. Among the direct
    // successors of a component, a larger index can reach a smaller one, never
    // the reverse. Traverse only successors not already reached by a kept arc.
    let mut visited = vec![usize::MAX; components.len()];
    let mut basis_arcs = vec![Vec::<usize>::new(); components.len()];
    let mut pending = Vec::new();
    for (source, successors) in arcs.iter().enumerate() {
        for (&target, &(lower, upper, at)) in successors.iter().rev() {
            if visited[target] == source {
                continue;
            }
            result.push((lower, upper, at));
            basis_arcs[source].push(target);
            pending.push(target);
            while let Some(next) = pending.pop() {
                if visited[next] == source {
                    continue;
                }
                visited[next] = source;
                pending.extend(
                    basis_arcs[next]
                        .iter()
                        .copied()
                        .filter(|&child| visited[child] != source),
                );
            }
        }
    }
    result
}

/// The obligations reached by a type's quantified solver state.
pub fn scheme_obligations(
    solver: &mut Solver,
    ty: &Type,
    cutoff: Level,
) -> Vec<Rc<super::traits::TraitObligation>> {
    let mut obligations = Inventory::of(solver, cutoff, [ty]).obligations;
    obligations.sort_by_key(|o| o.uid);
    obligations
}

/// Native obligations that a bounded `requires` clause must account for.
pub(in crate::ccl::infer) fn unanswered_requirements(
    solver: &mut Solver,
    ty: &Type,
    cutoff: Level,
) -> Vec<(Rc<super::traits::TraitObligation>, TraitRequirement)> {
    scheme_obligations(solver, ty, cutoff)
        .into_iter()
        .filter_map(|o| o.unanswered_requirement().map(|r| (o, r)))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::infer::solver::scheme::PolyScheme;
    use crate::ccl::infer::solver::{ConstrainCache, constrain_subtype};
    use crate::ccl::{BaseType, Name};

    #[test]
    fn a_scheme_index_tracks_the_access_key_and_the_value_a_substitution_reads() {
        use crate::ccl::{
            capabilities::{Capability, Effect},
            place::{EvaluatedKey, Footprint, FootprintStep},
        };

        let place = Name::fresh("place");
        let key = Name::fresh("key");
        let source = Name::fresh("source");
        let actual = Name::fresh("actual");
        let mut inventory = Inventory {
            omitted_indices: HashSet::from([
                place.clone(),
                key.clone(),
                source.clone(),
                actual.clone(),
            ]),
            ..Default::default()
        };
        Capability::Causes(Effect::WriteCell(Footprint {
            root: place,
            path: vec![FootprintStep::Index(Some(EvaluatedKey::Value(key.clone())))],
        }))
        .walk_held(&mut inventory);
        Subst::rename(source, &actual).walk_held_payloads(&mut inventory);
        assert_eq!(inventory.reads, HashSet::from([key, actual]));
    }

    #[rstest::rstest]
    #[case::unread_let(true, false, true)]
    #[case::read_let(true, true, false)]
    #[case::unread_opaque_value(false, false, false)]
    fn projection_needs_a_definition_to_omit_a_local_value(
        #[case] transparent: bool,
        #[case] read: bool,
        #[case] omitted: bool,
    ) {
        use crate::ccl::{Lit, Refinement, TypedExpr};

        let solver = &mut Solver::new();
        let definition = Telescope::empty();
        let name = Name::fresh("outer");
        let bool_ = Type::Base(BaseType::Bool);
        solver.binder_domains.insert(name.clone(), bool_.clone());
        if transparent {
            solver.lexical_definitions.insert(
                name.clone(),
                super::super::held::LexicalDefinition::source(
                    TypedExpr::lit(Lit::Bool(true)).with_ty(bool_.clone()),
                ),
            );
        }
        let scope = definition.clone().extended(name.clone());
        let value = Type::Infer(InferVar::fresh_in(solver, 1, &scope));
        let value = if read {
            Type::refined_one(
                value,
                Refinement::born(HeldTerm::new(TypedExpr::var(&name).with_ty(bool_))),
            )
        } else {
            value
        };
        let scheme = PolyScheme::poly(0, value);
        let poly = &scheme.polymorphic;
        let instances = crate::ccl::lower::std_instances();
        let projected = Inventory::for_scheme(solver, 0, &definition, poly, &[], &instances)
            .project_indices(
                solver,
                0,
                (&definition, &HashMap::new()),
                poly,
                &[],
                &instances,
            );
        assert_eq!(projected.omitted_indices.contains(&name), omitted);
    }

    #[rstest::rstest]
    #[case::unread(false)]
    #[case::refinement(true)]
    fn a_snapshot_and_its_storage_are_separate_index_reads(#[case] read: bool) {
        use crate::ccl::{Refinement, TypedExpr, ty::HistoryKind};
        let solver = &mut Solver::new();
        let storage = Name::fresh("storage");
        let snapshot = Name::fresh("snapshot");
        let boolean = Type::Base(BaseType::Bool);
        solver.binder_domains.insert(
            storage.clone(),
            Type::history(Type::UIntRange(1), boolean.clone(), HistoryKind::Overwrite),
        );
        solver
            .binder_domains
            .insert(snapshot.clone(), boolean.clone());
        let opaque = HashMap::from([(snapshot.clone(), boolean.clone())]);
        let scope = Telescope::empty()
            .extended(snapshot.clone())
            .extended(storage.clone())
            .extended(snapshot.clone());
        let result = Type::Infer(InferVar::fresh_in(solver, 1, &scope));
        let body = if read {
            Type::refined_one(
                result,
                Refinement::born(HeldTerm::new(TypedExpr::var(&snapshot).with_ty(boolean))),
            )
        } else {
            result
        };
        let scheme = PolyScheme::poly(0, body).generalize_in(
            solver,
            &opaque,
            &[],
            Vec::new(),
            &crate::ccl::lower::std_instances(),
        );
        let [output] = scheme.polymorphic.params.as_slice() else {
            panic!("one inferred type")
        };
        let expected = read.then_some(snapshot);
        assert_eq!(output.param.index_names(), expected.as_slice());
    }

    #[test]
    fn unread_parameters_do_not_index_later_argument_types() {
        let solver = &mut Solver::new();
        let mut scope = Telescope::empty();
        let components: Vec<_> = ["a", "b", "c", "d"]
            .into_iter()
            .map(|spelling| {
                let name = Name::fresh(spelling);
                let ty = Type::Infer(InferVar::fresh_in(solver, 1, &scope));
                solver.binder_domains.insert(name.clone(), ty.clone());
                scope = scope.extended(name.clone());
                (Some(name), ty)
            })
            .collect();
        let body = Type::fun_binding(
            crate::ccl::FunBinder::Parameters(components.iter().map(|(n, _)| n.clone()).collect()),
            Type::DepTuple(components.clone()),
            components[0].1.clone(),
            crate::ccl::ty::FunKind::Compute,
        );
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        assert_eq!(scheme.polymorphic.params.len(), components.len());
        assert!(
            scheme
                .polymorphic
                .params
                .iter()
                .all(|parameter| { matches!(parameter.kind, crate::ccl::ty::TypeKind::Type) })
        );
    }

    #[test]
    fn a_family_declares_the_lexical_dependencies_of_its_index_types() {
        use crate::ccl::{Expr, Refinement};

        let solver = &mut Solver::new();
        let outer = Name::fresh("outer");
        let index = Name::fresh("index");
        let boolean = Type::Base(BaseType::Bool);
        solver.binder_domains.insert(outer.clone(), boolean.clone());
        let predicate = HeldTerm::new(Expr::var(outer.clone()).with_ty(boolean.clone()));
        solver.binder_domains.insert(
            index.clone(),
            Type::refined_one(boolean, Refinement::born(predicate)),
        );
        let first = InferVar::fresh_in(solver, 1, &Telescope::empty().extended(outer.clone()));
        let family = InferVar::fresh_in(solver, 1, &Telescope::empty().extended(index.clone()));
        let root = Type::Tuple(vec![Type::Infer(first), Type::Infer(family)]);
        let scheme = PolyScheme::poly(0, root).generalize(solver);
        let parameter = scheme
            .polymorphic
            .params
            .iter()
            .find(|p| p.param.index_names().contains(&index))
            .expect("the family retains the index");
        assert_eq!(parameter.param.index_names(), &[outer, index]);
    }

    #[test]
    fn a_result_that_cannot_read_a_private_name_needs_no_barrier() {
        let solver = &mut Solver::new();
        let result = Type::Infer(InferVar::barrier(
            solver,
            1,
            &Telescope::empty(),
            Rc::from([Name::fresh("unused")]),
        ));
        let boolean = Type::Base(BaseType::Bool);
        constrain_subtype(solver, &boolean, &result, &mut ConstrainCache::new()).unwrap();
        let scheme = PolyScheme::poly(0, result).generalize(solver);
        assert!(scheme.polymorphic.result_barriers.is_empty());
        assert_eq!(scheme.polymorphic.body, boolean);
    }

    #[test]
    fn a_result_barrier_checks_each_use_in_its_own_scope() {
        use crate::ccl::infer::solver::constrain::constrain_subtype_premise;
        use crate::ccl::infer::solver::smt::NoScope;
        use crate::ccl::infer::solver::{barrier, coalesce, compact};
        use crate::ccl::{Expr, Refinement};

        let solver = &mut Solver::new();
        let hidden = Name::fresh("hidden");
        let unread = Name::fresh("unread");
        let boolean = Type::Base(BaseType::Bool);
        solver
            .binder_domains
            .insert(hidden.clone(), boolean.clone());
        let original = InferVar::barrier(
            solver,
            1,
            &Telescope::empty(),
            Rc::from([hidden.clone(), unread]),
        );
        let refined = Type::refined_one(
            boolean.clone(),
            Refinement::born(HeldTerm::new(
                Expr::var(hidden.clone()).with_ty(boolean.clone()),
            )),
        );
        let ty = Type::Infer(original.clone());
        constrain_subtype(solver, &refined, &ty, &mut ConstrainCache::new()).unwrap();
        let scheme = PolyScheme::poly(0, ty).generalize(solver);
        let Type::Param(result) = &scheme.polymorphic.body else {
            panic!("the result has no private indices")
        };
        let [check] = &scheme.polymorphic.result_barriers[..] else {
            panic!("the scheme has one result check")
        };
        assert_eq!(check.parameter, result.id);
        assert_eq!(*check.private, [hidden]);

        let at = crate::ccl::provenance::NodeId::fresh();
        let mut instantiate = || {
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &Telescope::empty(),
                at.into(),
                &[],
                Default::default(),
            );
            for edge in &instance.bounds {
                constrain_subtype_premise(solver, edge, &mut ConstrainCache::new(), &NoScope)
                    .unwrap();
            }
            let Type::Infer(v) = instance.ty else {
                panic!("expected a result barrier")
            };
            let (result, escaped) = compact::barrier_resolution(solver, &v);
            assert!(escaped.is_empty());
            assert_eq!(
                coalesce::coalesce_compact(solver, &result).unwrap(),
                boolean
            );
            v
        };
        let a = instantiate();
        let b = instantiate();
        assert_ne!(a.opaque().unwrap()[0], original.opaque().unwrap()[0]);
        assert_ne!(a.opaque(), b.opaque());
        constrain_subtype(
            solver,
            &Type::Infer(a),
            &Type::Base(BaseType::Int),
            &mut ConstrainCache::new(),
        )
        .unwrap();
        assert!(matches!(
            &barrier::solve_barrier_vars(solver)[..],
            [barrier::BarrierFailure::Upper { .. }]
        ));
    }

    fn edge(solver: &mut Solver, a: &Rc<InferVar>, b: &Rc<InferVar>) {
        constrain_subtype(
            solver,
            &Type::Infer(Rc::clone(a)),
            &Type::Infer(Rc::clone(b)),
            &mut ConstrainCache::new(),
        )
        .unwrap();
    }

    #[test]
    fn closed_comparisons_preserve_capability_obligations() {
        use crate::ccl::capabilities::{Capabilities, CapabilitySet, Effect};

        let mut solver = Solver::new();
        let pure = Type::fun(Type::UIntRange(2), Type::UIntRange(2));
        let demand = Type::fun(Type::UIntRange(2), Type::UIntRange(3));
        let effectful = pure
            .clone()
            .with_capabilities(Capabilities::known(CapabilitySet {
                causes: [Effect::AffectWorld].into(),
                ..CapabilitySet::default()
            }));
        let pair = |left| Type::Tuple(vec![Type::UIntRange(2), left]);
        let demand = pair(demand);
        assert!(proves_unconditional_comparison(
            &mut solver,
            &SubtypeRequirement::new(pair(pure), demand.clone()),
        ));
        assert!(!proves_unconditional_comparison(
            &mut solver,
            &SubtypeRequirement::new(pair(effectful), demand),
        ));
    }

    #[test]
    fn private_parameters_can_use_both_ends_of_a_chain_in_any_premise_order() {
        use crate::ccl::ty::PolyParam;

        let a = TypeParam::opened("A", 1, None, None);
        let b = TypeParam::opened("B", 1, None, None);
        let generated = HashSet::from([a.id, b.id]);
        let lower = Type::UIntRange(2);
        let upper = Type::UIntRange(4);
        let edges = [
            SubtypeRequirement::new(lower.clone(), Type::Param(Rc::clone(&a))),
            SubtypeRequirement::new(Type::Param(Rc::clone(&a)), Type::Param(Rc::clone(&b))),
            SubtypeRequirement::new(Type::Param(Rc::clone(&b)), upper.clone()),
        ];
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let mut scheme = PolyScheme::poly(0, Type::Tuple(vec![]));
            let poly = Rc::make_mut(&mut scheme.polymorphic);
            poly.params = [&a, &b]
                .map(|p| PolyParam::with_bound(Rc::clone(p), None, None))
                .into();
            poly.subtypes = order.map(|i| edges[i].clone()).into();
            let solver = &mut Solver::new();
            assert!(reduce_type_and_kind_relations(
                solver,
                &Telescope::empty(),
                poly,
                &mut Evidence::default(),
                &generated
            ));
            assert!(substitute_family_definitions(solver, poly));
            assert!(poly.params.is_empty(), "{order:?}");
            assert_eq!(
                poly.subtypes,
                [SubtypeRequirement::new(lower.clone(), upper.clone())],
                "{order:?}"
            );
        }
    }

    #[test]
    fn a_subtype_basis_preserves_reachability() {
        let n = 4usize;
        let pairs: Vec<_> = (0..n)
            .flat_map(|a| (0..n).filter(move |&b| b != a).map(move |b| (a, b)))
            .collect();
        let ty = |i| Type::UIntRange(i as u64);
        let index = |t: &Type| match t {
            Type::UIntRange(i) => *i as usize,
            _ => unreachable!(),
        };
        let closure = |relations: &[SubtypeRequirement]| {
            let mut reachable = vec![vec![false; n]; n];
            for (i, row) in reachable.iter_mut().enumerate() {
                row[i] = true;
            }
            for edge in relations {
                reachable[index(&edge.lower)][index(&edge.upper)] = true;
            }
            for k in 0..n {
                for a in 0..n {
                    for b in 0..n {
                        reachable[a][b] |= reachable[a][k] && reachable[k][b];
                    }
                }
            }
            reachable
        };
        for mask in 0..(1usize << pairs.len()) {
            let input: Vec<_> = pairs
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, &(a, b))| SubtypeRequirement::new(ty(a), ty(b)))
                .collect();
            let expected = closure(&input);
            let actual = subtype_basis(input);
            assert_eq!(closure(&actual), expected, "graph {mask}");
        }
    }

    #[test]
    fn a_scoped_subtype_basis_preserves_which_assignments_satisfy_the_premises() {
        use crate::ccl::{TypedExpr, ty::FamilyApp};

        let index = Name::fresh("index");
        let extra = Name::fresh("extra");
        let domain = Type::UIntRange(3);
        let family = TypeParam::opened_family("F", 1, None, None, vec![domain.clone()]);
        let indexed = Type::FamilyApp(FamilyApp::new(
            family,
            vec![HeldTerm::new(
                TypedExpr::var(index.clone()).with_ty(domain.clone()),
            )],
        ));
        let source = Name::fresh("source");
        let views = [
            (Type::UIntRange(1), Subst::id()),
            (Type::UIntRange(1), Subst::rename(source, index.clone())),
            (Type::UIntRange(2), Subst::id()),
            (indexed, Subst::id()),
        ];
        let scopes = [
            vec![],
            vec![(index.clone(), domain.clone())],
            vec![(index.clone(), domain), (extra.clone(), Type::UIntRange(2))],
            vec![(index, Type::UIntRange(4)), (extra, Type::UIntRange(2))],
        ];
        let visible: [&[usize]; 4] = [&[0], &[0, 1], &[0, 1, 2], &[0, 3]];
        let relation = |lower: usize, upper: usize, scope: usize| {
            let (lower, lower_frame) = &views[lower];
            let (upper, upper_frame) = &views[upper];
            let mut relation = SubtypeRequirement::new(lower.clone(), upper.clone());
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: scopes[scope].clone(),
                lower: lower_frame.clone(),
                upper: upper_frame.clone(),
                guard: None,
            }));
            relation
        };
        let mut definition = relation(3, 1, 1);
        definition.defines_family = true;
        let mut guarded = relation(1, 2, 1);
        guarded.context.as_mut().unwrap().guard = Some(Type::Base(BaseType::Bool));
        let candidates = [
            relation(0, 2, 0),
            relation(2, 0, 0),
            relation(0, 1, 1),
            relation(1, 0, 1),
            relation(1, 2, 2),
            relation(2, 3, 2),
            relation(3, 2, 2),
            relation(0, 3, 2),
            relation(0, 3, 3),
            relation(2, 3, 3),
        ];

        let identity = Subst::id();
        let view = |ty: &Type, frame: &Subst| {
            views
                .iter()
                .position(|(t, f)| t == ty && f == frame)
                .unwrap()
        };
        // A Boolean assignment can witness a missing directed path by making its source true
        // and its destination false. Defining equalities require both implications.
        let models = |premises: &[SubtypeRequirement], ambient: usize, guard_holds: bool| {
            let judgments: Vec<_> = premises
                .iter()
                .filter_map(|r| {
                    let context = r.context.as_deref();
                    let scope = context.map_or(0, |c| {
                        scopes.iter().position(|scope| *scope == c.binders).unwrap()
                    });
                    if !visible[ambient].contains(&scope)
                        || (!guard_holds && context.is_some_and(|c| c.guard.is_some()))
                    {
                        return None;
                    }
                    let (lower, upper) =
                        context.map_or((&identity, &identity), |c| (&c.lower, &c.upper));
                    Some((
                        view(&r.lower, lower),
                        view(&r.upper, upper),
                        r.defines_family,
                    ))
                })
                .collect();
            (0..(1 << views.len()))
                .filter(|assignment| {
                    let value = |i| assignment & (1 << i) != 0;
                    judgments.iter().all(|&(a, b, equality)| {
                        (!value(a) || value(b)) && (!equality || !value(b) || value(a))
                    })
                })
                .collect::<Vec<_>>()
        };
        for mask in 0..(1 << candidates.len()) {
            let original: Vec<_> = [definition.clone(), guarded.clone()]
                .into_iter()
                .chain(
                    candidates
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| mask & (1 << i) != 0)
                        .map(|(_, edge)| edge.clone()),
                )
                .collect();
            let reduced = SubtypeGraph::new(&original).basis(&mut Solver::new());
            for scope in 0..scopes.len() {
                for guard_holds in [false, true] {
                    assert_eq!(
                        models(&original, scope, guard_holds),
                        models(&reduced, scope, guard_holds),
                        "graph {mask}, scope {scope}, guard {guard_holds}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_subtype_basis_compares_endpoints_in_the_same_typed_scope() {
        let index = Name::fresh("index");
        let edge = |lower, upper, domain| {
            let mut premise =
                SubtypeRequirement::new(Type::UIntRange(lower), Type::UIntRange(upper));
            premise.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: vec![(index.clone(), Type::UIntRange(domain))],
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            premise
        };
        let basis = subtype_basis(vec![
            edge(0, 1, 3),
            edge(1, 2, 3),
            edge(0, 2, 3),
            edge(0, 2, 4),
        ]);
        assert_eq!(basis.len(), 3);
        assert!(basis.contains(&edge(0, 1, 3)));
        assert!(basis.contains(&edge(1, 2, 3)));
        assert!(basis.contains(&edge(0, 2, 4)));
    }

    #[test]
    fn mutually_recursive_lexical_equations_stay_as_comparisons() {
        use crate::ccl::{Lit, TypedExpr, ty::TypeLet};

        let index = Name::fresh("index");
        let int = Type::Base(BaseType::Int);
        let value = HeldTerm::new(TypedExpr::lit(Lit::int(1)).with_ty(int.clone()));
        let binders = vec![(index.clone(), int.clone())];
        let params = ["A", "B"].map(|name| indexed_parameter(name, 1, &binders));
        let at = |i: usize| parameter_at_indices(Rc::clone(&params[i].param), binders.clone());
        let body = Type::Let(Rc::new(TypeLet::new(
            index.clone(),
            Rc::clone(&value),
            at(0),
        )));
        let mut scheme = PolyScheme::poly(0, body.clone());
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        for (i, parameter) in params.iter().enumerate() {
            let kind =
                FunKindVar::quantified(1, Telescope::empty(), KindPin::Unpinned, vec![], None);
            poly.function_kinds.parameters.push(Rc::clone(&kind));
            poly.function_kinds.bindings.push(TypeParameterBinding {
                parameter: parameter.param.id,
                kind,
                witness_scopes: Vec::new(),
            });
            let mut lower =
                SubtypeRequirement::new(Type::Tuple(vec![int.clone(), at(1 - i)]), at(i));
            lower.context = Some(Box::new(SubtypeContext {
                binders: binders.clone(),
                lexical: vec![(index.clone(), Rc::clone(&value))],
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            let mut upper = lower.clone();
            std::mem::swap(&mut upper.lower, &mut upper.upper);
            poly.subtypes.extend([lower, upper]);
        }
        poly.params = params.into();
        let generated = poly.params.iter().map(|p| p.param.id).collect();
        assert!(!project_lexical_family_equalities(
            &mut Solver::new(),
            &generated,
            &SubtypeGraph::new(&poly.subtypes),
            poly
        ));
        assert_eq!(poly.body, body);
        assert_eq!(poly.subtypes.len(), 4);
    }

    #[rstest::rstest]
    #[case::all_sites_satisfy_the_premise(&[(1, Some(1), 4)], [1, 1], [Some(4), Some(4)], true)]
    #[case::a_site_has_a_different_definition(&[(1, Some(1), 4)], [1, 2], [Some(4), None], false)]
    #[case::unconditional_upper(&[(1, None, 4)], [1, 1], [Some(4), Some(4)], true)]
    #[case::only_the_upper_applies_at_the_second_site(&[(1, None, 4)], [1, 2], [Some(4), None], false)]
    #[case::incompatible_definitions(&[(1, Some(2), 4)], [1, 2], [None, None], false)]
    #[case::distinct_definitions(&[(1, Some(1), 4), (2, Some(2), 5)], [1, 2], [Some(4), Some(5)], false)]
    #[case::reversed_premises(&[(2, Some(2), 5), (1, Some(1), 4)], [1, 2], [Some(4), Some(5)], false)]
    fn lexical_family_equality_applies_only_at_matching_arguments(
        #[case] bounds: &[(i64, Option<i64>, u64)],
        #[case] sites: [i64; 2],
        #[case] expected: [Option<u64>; 2],
        #[case] removed: bool,
    ) {
        use crate::ccl::ty::{FamilyApp, PolyParam, TypeKind, TypeLet};
        use crate::ccl::{Lit, TypedExpr};

        let int = Type::Base(BaseType::Int);
        let value = |n| HeldTerm::new(TypedExpr::lit(Lit::int(n)).with_ty(int.clone()));
        let index = Name::fresh("index");
        let family = TypeParam::opened_family("Item", 1, None, None, vec![int.clone()])
            .with_index_names([index.clone()]);
        let at = |name: &Name| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(&family),
                vec![HeldTerm::new(TypedExpr::var(name).with_ty(int.clone()))],
            ))
        };
        // A range can widen, so equality really needs the upper bound.
        let comparisons = bounds.iter().flat_map(|&(lower_at, upper_at, size)| {
            let mut lower = SubtypeRequirement::new(Type::UIntRange(size), at(&index));
            lower.context = Some(Box::new(SubtypeContext {
                binders: vec![(index.clone(), int.clone())],
                lexical: vec![(index.clone(), value(lower_at))],
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            let mut upper = lower.clone();
            std::mem::swap(&mut upper.lower, &mut upper.upper);
            upper.context.as_mut().unwrap().lexical = upper_at
                .into_iter()
                .map(|n| (index.clone(), value(n)))
                .collect();
            [lower, upper]
        });
        let bound = |n| {
            let name = Name::fresh("a");
            Type::Let(Rc::new(TypeLet::new(name.clone(), value(n), at(&name))))
        };
        let mut poly = PolyScheme::poly(0, Type::Tuple(sites.map(bound).into()))
            .polymorphic
            .as_ref()
            .clone();
        poly.params.push(PolyParam {
            param: Rc::clone(&family),
            kind: TypeKind::family(vec![int.clone()], None),
            bound_at: None,
            lower: vec![],
            upper: vec![],
        });
        let kind = FunKindVar::quantified(1, Telescope::empty(), KindPin::Unpinned, vec![], None);
        poly.function_kinds.parameters.push(Rc::clone(&kind));
        poly.function_kinds.bindings.push(TypeParameterBinding {
            parameter: family.id,
            kind,
            witness_scopes: vec![],
        });
        poly.subtypes.extend(comparisons);

        project_lexical_family_equalities(
            &mut Solver::new(),
            &HashSet::from([family.id]),
            &SubtypeGraph::new(&poly.subtypes),
            &mut poly,
        );
        let Type::Tuple(parts) = &poly.body else {
            panic!("expected the result tuple")
        };
        assert_eq!(parts.len(), expected.len());
        for (part, expected) in parts.iter().zip(expected) {
            let ty = TypeLet::peel(part).1;
            match expected {
                Some(size) => assert_eq!(ty, &Type::UIntRange(size)),
                None => assert!(matches!(ty, Type::FamilyApp(_))),
            }
        }
        assert_eq!(poly.params.is_empty(), removed);
        assert_eq!(poly.subtypes.is_empty(), removed);
        assert_eq!(poly.function_kinds.bindings.is_empty(), removed);
    }

    #[rstest::rstest]
    #[case::with_quantified_binders(true)]
    #[case::with_only_a_local_definition(false)]
    fn a_subtype_basis_keeps_an_edge_under_a_different_lexical_definition(
        #[case] quantified: bool,
    ) {
        use crate::ccl::{Lit, TypedExpr};

        let index = Name::fresh("index");
        let edge = |lower, upper, defined_as| {
            let mut premise =
                SubtypeRequirement::new(Type::UIntRange(lower), Type::UIntRange(upper));
            let definition = HeldTerm::new(TypedExpr::lit(Lit::int(defined_as)));
            premise.context = Some(Box::new(SubtypeContext {
                lexical: vec![(index.clone(), definition)],
                binders: if quantified {
                    vec![(index.clone(), Type::Base(BaseType::Int))]
                } else {
                    Vec::new()
                },
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            premise
        };
        let basis = subtype_basis(vec![
            edge(0, 1, 1),
            edge(1, 2, 1),
            edge(0, 2, 1),
            edge(0, 2, 2),
        ]);
        assert_eq!(basis.len(), 3);
        assert!(!basis.contains(&edge(0, 2, 1)));
        assert!(basis.contains(&edge(0, 2, 2)));
    }

    #[test]
    fn a_pointwise_bound_checks_the_actual_arguments_lexical_definitions() {
        use crate::ccl::{
            Expr, Lit,
            ty::{FamilyArg, TypeLet},
        };

        let solver = &mut Solver::new();
        let formal = Name::fresh("formal");
        let actual = Name::fresh("actual");
        let int = Type::Base(BaseType::Int);
        let value = |n| HeldTerm::new(Expr::lit(Lit::int(n)).with_ty(int.clone()));
        let args = [FamilyArg {
            term: HeldTerm::new(Expr::var(actual.clone()).with_ty(int.clone())),
        }];
        let local = Name::fresh("local");
        let lexical = [(
            formal.clone(),
            HeldTerm::new(TypeLet::bind_term(
                &local,
                &value(2),
                Expr::var(local.clone()).with_ty(int.clone()),
            )),
        )];
        for (n, expected) in [(2, true), (3, false)] {
            let definition = value(n);
            assert_eq!(
                family_arguments_under(
                    solver,
                    std::iter::once(&formal),
                    &args,
                    &lexical,
                    std::iter::once((&actual, &definition, 0)),
                )
                .is_some(),
                expected,
            );
        }
    }

    #[test]
    fn membership_uses_the_whole_range_of_a_projected_witness() {
        use crate::ccl::Expr;
        use crate::ccl::ty::{CollectionProjection, MembershipRequirement, TypeKind};

        let solver = &mut Solver::new();
        let list = HeldTerm::new(
            Expr::var(Name::fresh("list")).with_ty(Type::list_of(Type::Base(BaseType::Int))),
        );
        let membership = MembershipRequirement {
            ty: Type::CollectionProjection(CollectionProjection::witness_at(list, 0)),
            kind: TypeKind::UIntRanges,
            binders: Vec::new(),
        };
        assert!(proves_unconditional_membership(solver, &membership));
        assert!(!proves_unconditional_membership(
            solver,
            &MembershipRequirement {
                kind: TypeKind::Enumerated(vec![Type::UIntRange(3)]),
                ..membership
            },
        ));
    }

    #[test]
    fn a_non_function_bound_classifies_a_family_at_every_declared_index() {
        use crate::ccl::{Expr, ty::FamilyApp};

        let int = Type::Base(BaseType::Int);
        let index = Name::fresh("index");
        let family = TypeParam::opened_family("At", 1, None, None, vec![int.clone()]);
        for (domain, covers) in [(int.clone(), true), (Type::UIntRange(3), false)] {
            let at_index = Type::FamilyApp(FamilyApp::new(
                Rc::clone(&family),
                vec![HeldTerm::new(Expr::var(&index).with_ty(domain.clone()))],
            ));
            let mut comparison = SubtypeRequirement::new(int.clone(), at_index);
            comparison.context = Some(Box::new(SubtypeContext {
                binders: vec![(index.clone(), domain)],
                lexical: Vec::new(),
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            let mut non_functions = HashSet::new();
            close_non_function_parameters(&Solver::new(), &mut non_functions, &[comparison]);
            assert_eq!(non_functions.contains(&family.id), covers);
        }
    }

    #[rstest::rstest]
    #[case::same_domain(false)]
    #[case::different_domain(true)]
    fn a_subtype_basis_compares_renamed_quantifiers(#[case] distinct: bool) {
        use crate::ccl::{Expr, Lit, ty::FamilyApp};
        let first = Name::fresh("first");
        let second = Name::fresh("second");
        let int = Type::Base(BaseType::Int);
        let bool_ = Type::Base(BaseType::Bool);
        let parameter = || TypeParam::opened_family("At", 1, None, None, vec![int.clone()]);
        let a = parameter();
        let b = parameter();
        let at = |family: &Rc<_>, name: &Name, domain: &Type| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(family),
                vec![HeldTerm::new(
                    Expr::var(name.clone()).with_ty(domain.clone()),
                )],
            ))
        };
        let under = |name: &Name, domain: &Type, mut relation: SubtypeRequirement| {
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: vec![(name.clone(), domain.clone())],
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            relation
        };
        let short = under(
            &first,
            &int,
            SubtypeRequirement::new(at(&a, &first, &int), at(&b, &first, &int)),
        );
        let later_domain = if distinct {
            crate::ccl::infer::lit_singleton(&Lit::int(0))
        } else {
            int.clone()
        };
        let last = under(
            &second,
            &later_domain,
            SubtypeRequirement::new(at(&b, &second, &later_domain), bool_.clone()),
        );
        let indirect = under(
            &second,
            &later_domain,
            SubtypeRequirement::new(at(&a, &second, &later_domain), bool_),
        );
        let basis = subtype_basis(vec![short.clone(), last.clone(), indirect.clone()]);
        assert!(basis.contains(&short));
        assert!(basis.contains(&last));
        assert_eq!(basis.contains(&indirect), distinct);
    }

    #[rstest::rstest]
    #[case::the_same_domain(false, false, false)]
    #[case::a_different_domain(true, false, false)]
    #[case::under_a_witness_projection(false, true, false)]
    #[case::different_domain_under_a_witness_projection(true, true, false)]
    #[case::no_argument_rename_under_a_witness_projection(false, true, true)]
    fn a_definition_proves_its_value_at_typed_arguments(
        #[case] distinct: bool,
        #[case] framed: bool,
        #[case] same_name: bool,
    ) {
        use crate::ccl::{Expr, ty::FamilyApp};

        let int = Type::Base(BaseType::Int);
        let bool_ = Type::Base(BaseType::Bool);
        let formal = Name::fresh("formal");
        let argument = if same_name {
            formal.clone()
        } else {
            Name::fresh("argument")
        };
        let family = TypeParam::opened_family("At", 1, None, None, vec![int.clone()]);
        let compare = |name: Name, domain: Type| {
            let ty = Type::FamilyApp(FamilyApp::new(
                Rc::clone(&family),
                vec![HeldTerm::new(Expr::var(&name).with_ty(domain.clone()))],
            ));
            let mut comparison = SubtypeRequirement::new(ty, bool_.clone());
            comparison.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: vec![(name, domain)],
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            comparison
        };
        let mut definition = compare(formal, int.clone());
        definition.defines_family = true;
        let actual = if distinct { Type::UIntRange(3) } else { int };
        let comparison = if framed {
            use crate::ccl::ty::FunKind;

            let original = Name::fresh("original");
            let collection = Name::fresh("collection");
            let kind = FunKindVar::quantified(1, Telescope::empty(), KindPin::Data, vec![], None);
            let collection_ty = Type::Fun {
                binder: crate::ccl::FunBinder::None,
                domain: Box::new(bool_.clone()),
                codomain: Box::new(bool_.clone()),
                fun_kind: FunKind::Var(Rc::clone(&kind)),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            };
            let term = HeldTerm::new(Expr::var(&collection).with_ty(collection_ty.clone()));
            let witnesses = Subst::kind_elim(&kind, &term);
            let mut comparison = compare(original.clone(), actual.clone());
            let scope = comparison.context.as_mut().expect("quantified comparison");
            scope.binders = vec![(argument.clone(), actual), (collection, collection_ty)];
            scope.lower = witnesses.extended_rename(original, argument);
            scope.upper = witnesses;
            comparison
        } else {
            compare(argument, actual)
        };
        let mut graph = SubtypeGraph::new(&[definition.clone(), comparison.clone()]);
        let mut solver = Solver::new();
        graph.add_defined_views(&mut solver);
        let basis = graph.basis(&mut solver);
        assert!(basis.contains(&definition));
        assert_eq!(basis.contains(&comparison), distinct);
    }

    #[rstest::rstest]
    #[case::unconstrained_domain_and_closed_result("hole", "int", true)]
    #[case::fixed_domain("fixed", "int", false)]
    #[case::value_dependent_result("hole", "family", false)]
    #[case::own_keys("keys", "int", true)]
    #[case::own_keys_and_private_result("keys", "hole", true)]
    #[case::unrelated_keys("other_keys", "hole", false)]
    #[case::incorrect_key_view("wrong_typed_keys", "hole", false)]
    fn a_witness_projection_can_share_an_independent_collection_bound(
        #[case] domain: &str,
        #[case] result: &str,
        #[case] reduced: bool,
    ) {
        use crate::ccl::ty::{CollectionProjection, FamilyApp, FunKind};

        let collection = Type::Param(TypeParam::declared("Collection"));
        let value = Name::fresh("collection");
        let term = HeldTerm::new(crate::ccl::Expr::var(&value).with_ty(collection.clone()));
        let domain = match domain {
            "hole" => Type::Hole,
            "fixed" => Type::UIntRange(3),
            "keys" => Type::CollectionProjection(CollectionProjection::keys(Rc::clone(&term))),
            "wrong_typed_keys" => Type::CollectionProjection(CollectionProjection::keys(
                HeldTerm::new(crate::ccl::Expr::var(&value).with_ty(Type::Base(BaseType::Int))),
            )),
            "other_keys" => Type::CollectionProjection(CollectionProjection::keys(HeldTerm::new(
                crate::ccl::Expr::var(Name::fresh("other")).with_ty(collection.clone()),
            ))),
            _ => unreachable!(),
        };
        let codomain = match result {
            "hole" => Type::Hole,
            "int" => Type::Base(BaseType::Int),
            "family" => {
                let result =
                    TypeParam::opened_family("Result", 1, None, None, vec![collection.clone()]);
                Type::FamilyApp(FamilyApp::new(result, vec![Rc::clone(&term)]))
            }
            _ => unreachable!(),
        };
        let shape = SubtypeRequirement::new(
            collection.clone(),
            Type::fun_binding(
                crate::ccl::FunBinder::None,
                Type::Hole,
                Type::Hole,
                FunKind::data_hole(),
            ),
        );
        let mut projected =
            SubtypeRequirement::new(collection.clone(), Type::data_fun(domain, codomain.clone()));
        projected.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders: vec![(value, collection)],
            lower: Subst::eliminating(term),
            upper: Subst::id(),
            guard: None,
        }));
        let mut poly = (*PolyScheme::poly(0, Type::Base(BaseType::Unit)).polymorphic).clone();
        poly.subtypes = vec![shape.clone(), projected.clone()];
        if !reduced {
            assert!(!fold_unboxed_result_bounds(&mut poly));
            assert_eq!(poly.subtypes, vec![shape, projected]);
        } else {
            assert!(fold_unboxed_result_bounds(&mut poly));
            let [bound] = &poly.subtypes[..] else {
                panic!("the collection shape supplies the projection's bound");
            };
            assert!(bound.context.is_none());
            assert!(
                matches!(&bound.upper, Type::Fun { fun_kind: FunKind::Var(kind), codomain: actual, .. }
                if kind.is_hole() && **actual == codomain)
            );
        }
    }

    #[rstest::rstest]
    #[case::same_domain_and_kind(false, false)]
    #[case::different_domain(true, false)]
    #[case::different_kind(false, true)]
    fn a_subtype_proof_can_supply_an_annotation_result(
        #[case] different_domain: bool,
        #[case] different_kind: bool,
    ) {
        let int = Type::Base(BaseType::Int);
        let domain = Type::UIntRange(3);
        let supplied_domain = if different_domain {
            Type::UIntRange(2)
        } else {
            domain.clone()
        };
        let value = Type::Param(TypeParam::declared("Collection"));
        let witness = if different_kind {
            Type::fun(supplied_domain, int)
        } else {
            Type::data_fun(supplied_domain, int)
        };
        let strong = SubtypeRequirement::new(value.clone(), witness);
        let shape = SubtypeRequirement::new(value, Type::data_fun(domain, Type::Hole));
        let basis = subtype_basis(vec![shape.clone(), strong.clone()]);
        assert!(basis.contains(&strong));
        assert_eq!(basis.contains(&shape), different_domain || different_kind);
    }

    #[rstest::rstest]
    #[case::inferred_kind_and_domain(true, Type::Hole, false)]
    #[case::fixed_domain(true, Type::UIntRange(3), true)]
    #[case::fixed_kind(false, Type::Hole, true)]
    fn a_collection_can_supply_both_annotation_domains(
        #[case] infer_kind: bool,
        #[case] demand_domain: Type,
        #[case] keep_demand: bool,
    ) {
        use crate::ccl::{FunBinder, FunKind};

        let value = Type::Param(TypeParam::declared("Collection"));
        let shape = |domain, result, kind| Type::fun_binding(FunBinder::None, domain, result, kind);
        let strong = SubtypeRequirement::new(
            value.clone(),
            shape(Type::Hole, Type::Base(BaseType::Int), FunKind::data_hole()),
        );
        let kind = if infer_kind {
            FunKind::data_hole()
        } else {
            FunKind::Data(None)
        };
        let demand = SubtypeRequirement::new(value, shape(demand_domain, Type::Hole, kind));
        let basis = subtype_basis(vec![demand.clone(), strong.clone()]);
        assert!(basis.contains(&strong));
        assert_eq!(basis.contains(&demand), keep_demand);
    }

    #[rstest::rstest]
    #[case::same_scope(true, true)]
    #[case::unnamed_argument(true, false)]
    #[case::unavailable_outer_value(false, true)]
    fn an_annotation_result_can_use_the_same_typed_binders(
        #[case] outer_in_scope: bool,
        #[case] binds_argument: bool,
    ) {
        use crate::ccl::ty::{FamilyApp, FunBinder, FunKind};

        let key = Name::fresh("key");
        let outer = Name::fresh("outer");
        let domain = Type::UIntRange(3);
        let outer_ty = Type::Base(BaseType::Bool);
        let parameter =
            TypeParam::opened_family("At", 1, None, None, vec![domain.clone(), outer_ty.clone()]);
        let result = Type::FamilyApp(FamilyApp::new(
            parameter,
            vec![
                HeldTerm::new(crate::ccl::Expr::var(&key).with_ty(domain.clone())),
                HeldTerm::new(crate::ccl::Expr::var(&outer).with_ty(outer_ty.clone())),
            ],
        ));
        let value = Type::Param(TypeParam::declared("Collection"));
        let scoped = |upper| {
            let mut requirement = SubtypeRequirement::new(value.clone(), upper);
            if outer_in_scope {
                requirement.context = Some(Box::new(SubtypeContext {
                    lexical: Vec::new(),
                    binders: vec![(outer.clone(), outer_ty.clone())],
                    lower: Subst::id(),
                    upper: Subst::id(),
                    guard: None,
                }));
            }
            requirement
        };
        let strong = scoped(Type::pi_kinded(
            key,
            domain.clone(),
            result,
            FunKind::Data(None),
        ));
        let binder = if binds_argument {
            FunBinder::Whole(Name::fresh("index"))
        } else {
            FunBinder::None
        };
        let demand = scoped(Type::Fun {
            binder,
            domain: Box::new(domain),
            codomain: Box::new(Type::Hole),
            fun_kind: FunKind::Data(None),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        });
        let basis = subtype_basis(vec![demand.clone(), strong.clone()]);
        assert!(basis.contains(&strong));
        assert_eq!(basis.contains(&demand), !(outer_in_scope && binds_argument));
    }

    #[rstest::rstest]
    #[case::lower(true, Some(1), false)]
    #[case::upper(false, Some(1), false)]
    #[case::other_lower(true, Some(2), false)]
    #[case::other_upper(false, Some(2), false)]
    #[case::indexed_receiver(true, Some(1), true)]
    #[case::indexed_other_lower(true, Some(2), true)]
    #[case::at_a_variable(true, None, false)]
    fn a_replayed_kind_comparison_needs_the_actual_argument(
        #[case] lower: bool,
        #[case] recorded: Option<i64>,
        #[case] indexed: bool,
    ) {
        use crate::ccl::ty::{FamilyApp, FunKind, PolyParam, TypeKind};
        use crate::ccl::{Expr, Lit};
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let index = Name::fresh("i");
        let domain = Type::UIntRange(3);
        let f = TypeParam::opened_family("F", 1, None, None, vec![domain.clone()])
            .with_index_names([index.clone()]);
        let receiver = Name::fresh("j");
        let b = if indexed {
            TypeParam::opened_family("B", 1, None, None, vec![domain.clone()])
                .with_index_names([receiver.clone()])
        } else {
            TypeParam::opened("B", 1, None, None)
        };
        let arg = |value: Option<i64>| match value {
            None => Expr::var(receiver.clone()).with_ty(domain.clone()),
            Some(i) => Expr::lit(Lit::int(i)).with_ty(domain.clone()),
        };
        let a = Type::FamilyApp(FamilyApp::new(
            Rc::clone(&f),
            vec![HeldTerm::new(arg(recorded.map(|_| 1)))],
        ));
        let mut target = PolyParam::with_bound(Rc::clone(&b), None, None);
        let mut target_scope = scope.clone();
        let mut binders = Vec::new();
        if recorded.is_none() {
            binders.push((receiver.clone(), domain.clone()));
        }
        let bound = if indexed {
            target.kind = TypeKind::family(vec![domain.clone()], None);
            target_scope = scope.extended(receiver.clone());
            binders.push((receiver.clone(), domain.clone()));
            let arg = arg(None);
            Type::FamilyApp(FamilyApp::new(Rc::clone(&b), vec![HeldTerm::new(arg)]))
        } else {
            Type::Param(Rc::clone(&b))
        };
        let mut poly = Rc::unwrap_or_clone(PolyScheme::poly(0, domain.clone()).polymorphic);
        let mut family = PolyParam::with_bound(Rc::clone(&f), None, None);
        family.kind = TypeKind::family(vec![domain.clone()], None);
        poly.params = vec![family, target];
        poly.subtypes.push(
            if lower {
                SubtypeRequirement::new(a, bound)
            } else {
                SubtypeRequirement::new(bound, a)
            }
            .under_binders(binders),
        );
        let kind = |scope| FunKindVar::quantified(1, scope, KindPin::Unpinned, Vec::new(), None);
        let owner = kind(target_scope);
        let other = kind(scope.extended(index.clone()));
        let kinds = &mut poly.function_kinds;
        kinds.parameters = vec![Rc::clone(&owner), Rc::clone(&other)];
        kinds.bindings = [(b.id, Rc::clone(&owner)), (f.id, Rc::clone(&other))]
            .map(|(parameter, kind)| TypeParameterBinding {
                parameter,
                kind,
                witness_scopes: Vec::new(),
            })
            .into();
        kinds.bounds.push(FunctionKindBound {
            owner,
            other: FunKind::Var(other),
            lower,
            frame: Subst::discharge(index, arg(recorded)),
            reciprocal_at: None,
        });
        assert_eq!(
            eliminate_default_parameter_kinds(solver, &scope, &mut poly),
            lower && recorded != Some(2)
        );
        assert_eq!(poly.function_kinds.is_empty(), lower && recorded != Some(2));
        if recorded == Some(2) {
            return;
        }
        // Isolate what the subtype premise supplies in each direction.
        // For B <: F(1), omitting the separate kind bound loses the frame.
        poly.function_kinds = FunctionKindScheme::default();
        use crate::ccl::infer::solver::{constrain::constrain_subtype_premise, smt::NoScope};
        let at = crate::ccl::provenance::NodeId::fresh();
        let instance = PolyScheme::from_poly(0, poly).instantiate_with_params(
            solver,
            0,
            &scope,
            at.into(),
            &[],
            Default::default(),
        );
        let premise = &instance.bounds[0];
        let (applied, owner) = if lower {
            (&premise.lower, &premise.upper)
        } else {
            (&premise.upper, &premise.lower)
        };
        let (Type::Infer(applied), Type::Infer(owner)) = (applied, owner) else {
            panic!("both parameters instantiate to variables: {applied:?}, {owner:?}");
        };
        let frame = applied.bounds(solver).lower()[0].ty_subst.clone();
        assert!(!frame.is_id());
        if recorded.is_none() {
            let [(name, _)] = &premise.context.as_ref().unwrap().binders[..] else {
                panic!("the argument is bound by the premise");
            };
            assert!(
                frame
                    .binders()
                    .any(|from| frame.renamed(from) == Some(name))
            );
        }
        constrain_subtype_premise(solver, premise, &mut ConstrainCache::new(), &NoScope).unwrap();
        let edges = |k: &FunKindVar, lower| {
            if lower {
                k.lower_edges(solver)
            } else {
                k.upper_edges(solver)
            }
        };
        assert_eq!(
            edges(owner.fun_kind(), lower).iter().any(|(other, f)| {
                matches!(other, FunKind::Var(k) if k.uid == applied.fun_kind().uid)
                    && f.cmp_for_scheme(&frame).is_eq()
            }),
            lower
        );
        assert!(edges(applied.fun_kind(), !lower).iter().any(|(other, f)| {
            matches!(other, FunKind::Var(k) if k.uid == owner.fun_kind().uid) && f.is_id()
        }));
    }

    #[test]
    fn a_scope_exit_replays_the_join_only_on_the_lower_kind_bound() {
        use super::super::constrain::constrain_subtype_premise;
        use super::super::smt::NoScope;
        use crate::ccl::ty::FunKind;

        let solver = &mut Solver::new();
        let input = Name::fresh("input");
        let inside = Telescope::empty().extended(input.clone());
        let family = InferVar::fresh_in(solver, 1, &inside);
        let result = InferVar::fresh(solver, 1);
        let exit = Subst::join_arm(input);
        let mut premise = SubtypeRequirement::new(
            Type::Infer(Rc::clone(&family)),
            Type::Infer(Rc::clone(&result)),
        )
        .under_binders(vec![]);
        premise.context.as_mut().unwrap().lower = exit.clone();
        constrain_subtype_premise(solver, &premise, &mut ConstrainCache::new(), &NoScope).unwrap();
        assert!(
            result
                .fun_kind()
                .lower_edges(solver)
                .iter()
                .any(|(other, frame)| {
                    matches!(other, FunKind::Var(k) if k.uid == family.fun_kind().uid)
                        && frame.cmp_for_scheme(&exit).is_eq()
                })
        );
        assert!(
            family
                .fun_kind()
                .upper_edges(solver)
                .iter()
                .any(|(other, frame)| {
                    matches!(other, FunKind::Var(k) if k.uid == result.fun_kind().uid)
                        && frame.is_id()
                })
        );
    }

    #[test]
    fn an_ordinary_parameter_can_use_its_default_kind_with_other_premises() {
        use crate::ccl::ty::PolyParam;

        let telescope = Telescope::empty();
        let input = TypeParam::declared("Input");
        let output = TypeParam::declared("Output");
        let independent = TypeParam::declared("Independent");
        let value = Type::Param(Rc::clone(&output));
        let body = Type::fun(
            Type::Tuple(vec![
                Type::Param(Rc::clone(&input)),
                Type::Param(Rc::clone(&independent)),
            ]),
            value.clone(),
        );
        let mut poly = Rc::unwrap_or_clone(PolyScheme::poly(0, body).polymorphic);
        for (parameter, pin, scope) in [
            (
                input,
                KindPin::Unpinned,
                telescope.extended(Name::fresh("unused")),
            ),
            (output, KindPin::Data, telescope.clone()),
            (independent, KindPin::Compute, telescope.clone()),
        ] {
            let kind = FunKindVar::quantified(1, scope, pin, Vec::new(), None);
            poly.function_kinds.parameters.push(Rc::clone(&kind));
            poly.function_kinds.bindings.push(TypeParameterBinding {
                parameter: parameter.id,
                kind,
                witness_scopes: Vec::new(),
            });
            poly.params
                .push(PolyParam::with_bound(parameter, None, None));
        }
        poly.subtypes.push(SubtypeRequirement::new(
            Type::data_fun(Type::UIntRange(3), Type::Base(BaseType::Int)),
            value,
        ));
        let constrained = poly.function_kinds.bindings[2].clone();
        eliminate_default_parameter_kinds(&mut Solver::new(), &telescope, &mut poly);
        assert_eq!(
            poly.function_kinds.bindings.as_slice(),
            std::slice::from_ref(&constrained)
        );
        assert_eq!(
            poly.function_kinds.parameters.as_slice(),
            std::slice::from_ref(&constrained.kind)
        );
        assert_eq!(poly.subtypes.len(), 1);
    }

    #[rstest::rstest]
    #[case::same_keys(true)]
    #[case::one_way_bound(false)]
    fn projecting_key_families_checks_the_formal_and_actual_together(#[case] same: bool) {
        use crate::ccl::ty::{CollectionProjection, cmp_type_for_term};

        let collection = Type::Param(TypeParam::declared("Collection"));
        let value = Name::fresh("c");
        let term = HeldTerm::new(crate::ccl::Expr::var(&value).with_ty(collection.clone()));
        let scope = vec![(value, collection.clone())];
        let domain = indexed_parameter("Domain", 1, &scope);
        let keys = parameter_at_indices(Rc::clone(&domain.param), scope.clone());
        let key = Name::fresh("key");
        let mut indices = scope.clone();
        indices.push((key.clone(), keys.clone()));
        let result = indexed_parameter("Result", 1, &indices);
        let positions = indexed_parameter("Positions", 1, &scope);
        let actual = parameter_at_indices(Rc::clone(&positions.param), scope.clone());
        indices[1] = (key, actual.clone());
        let application = parameter_at_indices(Rc::clone(&result.param), indices.clone());
        let mut shape =
            SubtypeRequirement::new(collection, Type::data_fun(keys.clone(), Type::Hole));
        shape.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders: scope.clone(),
            lower: Subst::eliminating(Rc::clone(&term)),
            upper: Subst::id(),
            guard: None,
        }));
        let mut poly =
            Rc::unwrap_or_clone(PolyScheme::poly(0, Type::Base(BaseType::Int)).polymorphic);
        let generated = HashSet::from([domain.param.id, positions.param.id]);
        poly.params = vec![domain, positions, result];
        poly.subtypes = vec![
            shape,
            SubtypeRequirement::new(actual.clone(), keys).under_binders(scope),
            SubtypeRequirement::new(application, Type::Base(BaseType::Int)).under_binders(indices),
        ];
        if same {
            let mut other = poly.subtypes[0].clone();
            other.upper = Type::data_fun(actual, Type::Hole);
            poly.subtypes.push(other);
        }
        assert_eq!(
            project_key_families(&mut Solver::new(), &mut poly, &generated),
            same
        );
        if !same {
            assert_eq!(poly.params.len(), 3);
            return;
        }
        assert_eq!(poly.params.len(), 1);
        assert_eq!(poly.subtypes.len(), 4);
        let expected = Type::CollectionProjection(CollectionProjection::keys(term));
        let formal = &poly.params[0].kind.family_domains().unwrap()[1];
        assert!(cmp_type_for_term(formal, &expected).is_eq());
        let check = &poly.subtypes[1];
        assert!(cmp_type_for_term(&check.lower, &expected).is_eq());
        assert!(cmp_type_for_term(&check.upper, &expected).is_eq());
    }

    #[rstest::rstest]
    #[case::exact(true, Some(vec![]), true)]
    #[case::different_collection(false, Some(vec![]), false)]
    #[case::shape_needed(true, None, false)]
    #[case::vacuous_requirement(true, Some(vec![(Name::fresh("extra"), Type::UIntRange(0))]), false)]
    fn projecting_a_lookup_needs_its_own_keys_and_a_retained_shape(
        #[case] same_collection: bool,
        #[case] proof_binders: Option<Vec<(Name, Type)>>,
        #[case] projected: bool,
    ) {
        use super::super::traits::{Assoc, StdTrait};
        use crate::ccl::ty::{CollectionProjection, FunKind};

        let solver = &mut Solver::new();
        let collection = Type::Param(TypeParam::declared("Collection"));
        let value = Name::fresh("value");
        let key = Name::fresh("key");
        let held = HeldTerm::new(crate::ccl::Expr::var(value.clone()).with_ty(collection.clone()));
        let keys_of = if same_collection {
            Rc::clone(&held)
        } else {
            HeldTerm::new(crate::ccl::Expr::var(Name::fresh("other")).with_ty(collection.clone()))
        };
        let domain = Type::CollectionProjection(CollectionProjection::keys(keys_of));
        let binders = vec![(value.clone(), collection.clone())];
        let mut indices = binders.clone();
        indices.push((key.clone(), domain.clone()));
        let result = indexed_parameter("Result", 1, &indices);
        let codomain = parameter_at_indices(Rc::clone(&result.param), indices);
        let mut relation = SubtypeRequirement::new(
            collection.clone(),
            Type::pi_kinded_in(solver, key, domain, codomain, FunKind::Data(None)),
        );
        relation.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders,
            lower: Subst::eliminating(held),
            upper: Subst::id(),
            guard: None,
        }));
        let mut poly =
            Rc::unwrap_or_clone(PolyScheme::poly(0, Type::Base(BaseType::Int)).polymorphic);
        poly.params.push(result);
        poly.subtypes.push(relation);
        if let Some(binders) = proof_binders {
            poly.requires.push(Rc::new(TraitRequirement {
                trait_: crate::ccl::lower::std_instances().std_trait(StdTrait::Iterable),
                args: vec![Type::Base(BaseType::Int)],
                terms: Vec::new(),
                assoc: vec![(Assoc::Declared("Elements".into()), collection)],
                effect_assoc: Vec::new(),
                binders,
                output_refinement: None,
                at: None,
                obligation_source: None,
            }));
        }
        assert_eq!(
            !collection_result_bounds(solver, &poly).is_empty(),
            projected
        );
    }

    #[rstest::rstest]
    #[case::whole_family(true, None, true)]
    #[case::one_application(false, None, false)]
    #[case::extra_value(true, Some(1), true)]
    #[case::vacuous(true, Some(0), false)]
    fn a_lookup_bound_must_cover_the_member_declaration(
        #[case] pointwise: bool,
        #[case] extra: Option<u64>,
        #[case] lifts: bool,
    ) {
        use super::super::traits::{Assoc, StdTrait};
        use crate::ccl::{
            Expr, Lit,
            ty::{CollectionProjection, FamilyApp},
        };

        let [index, xs, key] = ["i", "xs", "k"].map(Name::fresh);
        let indices = vec![(index.clone(), Type::Base(BaseType::Bool))];
        let member = indexed_parameter("r::Elements", 1, &indices);
        let argument = if pointwise {
            Expr::var(index)
        } else {
            Expr::lit(Lit::Bool(false))
        };
        let collection = Type::FamilyApp(FamilyApp::new(
            Rc::clone(&member.param),
            vec![HeldTerm::new(argument.with_ty(Type::Base(BaseType::Bool)))],
        ));
        let value = HeldTerm::new(Expr::var(&xs).with_ty(collection.clone()));
        let keys = Type::CollectionProjection(CollectionProjection::keys(Rc::clone(&value)));
        let lookup = FamilyApp::collection_lookup(
            value,
            HeldTerm::new(Expr::var(&key).with_ty(keys.clone())),
        );
        let mut binders = if pointwise { indices } else { Vec::new() };
        binders.extend(extra.map(|n| (Name::fresh("other"), Type::UIntRange(n))));
        let int = Type::Base(BaseType::Int);
        let mut poly = Rc::unwrap_or_clone(PolyScheme::poly(0, int.clone()).polymorphic);
        poly.params.push(member);
        poly.requires.push(Rc::new(TraitRequirement {
            trait_: crate::ccl::lower::std_instances().std_trait(StdTrait::Iterable),
            args: vec![Type::list_of(int.clone())],
            terms: vec![],
            assoc: vec![(Assoc::Declared("Elements".into()), collection.clone())],
            effect_assoc: vec![],
            binders: binders.clone(),
            output_refinement: None,
            at: None,
            obligation_source: None,
        }));
        binders.extend([(xs, collection), (key, keys)]);
        let mut premise = SubtypeRequirement::new(Type::FamilyApp(lookup), int);
        premise.context = Some(Box::new(SubtypeContext {
            lexical: vec![],
            binders,
            lower: Subst::id(),
            upper: Subst::id(),
            guard: None,
        }));
        poly.subtypes.push(premise.clone());
        assert_eq!(
            project_member_lookup_bound(&mut Solver::new(), &mut poly),
            lifts
        );
        assert_eq!(poly.params[0].kind.family_bound().is_some(), lifts);
        if lifts {
            assert!(poly.subtypes.is_empty());
        } else {
            assert_eq!(poly.subtypes, [premise]);
        }
    }

    #[rstest::rstest]
    #[case::same_argument(false)]
    #[case::different_argument(true)]
    fn a_projected_kind_needs_the_same_family_application(#[case] different: bool) {
        use crate::ccl::Duplicate;
        use crate::ccl::ty::{FamilyApp, FunKind, PolyParam, TypeKind};

        let key = Name::fresh("key");
        let formal = Name::fresh("index");
        let other = Name::fresh("other");
        let domain = Type::UIntRange(3);
        let family = |name| TypeParam::opened_family(name, 1, None, None, vec![domain.clone()]);
        let source = family("Source").with_index_names([formal.clone()]);
        let projected = family("Projected").with_index_names([key.clone()]);
        let term = |name| HeldTerm::new(crate::ccl::Expr::var(name).with_ty(domain.clone()));
        let apply = |p: &Rc<TypeParam>| {
            Type::FamilyApp(FamilyApp::new(Rc::clone(p), vec![term(key.clone())]))
        };
        let lower = apply(&source);
        let upper = apply(&projected);
        let kind = |name| {
            FunKindVar::quantified(
                1,
                Telescope::empty().extended(name),
                KindPin::Unpinned,
                Vec::new(),
                None,
            )
        };
        let (source_kind, projected_kind) = (kind(formal.clone()), kind(key.clone()));
        let observed = FunKindVar::quantified(
            1,
            Telescope::empty()
                .extended(other.clone())
                .extended(key.clone()),
            KindPin::Unpinned,
            Vec::new(),
            None,
        );
        let binding = |parameter: &TypeParam, kind| TypeParameterBinding {
            parameter: parameter.id,
            kind,
            witness_scopes: Vec::new(),
        };
        let compare = |owner, other, lower, frame| FunctionKindBound {
            owner,
            other: FunKind::Var(other),
            lower,
            frame,
            reciprocal_at: None,
        };
        let applied_at = if different { other } else { key.clone() };
        let mut poly =
            Rc::unwrap_or_clone(PolyScheme::poly(0, Type::Base(BaseType::Unit)).polymorphic);
        poly.params = [&source, &projected]
            .map(|p| PolyParam {
                kind: TypeKind::family(vec![domain.clone()], None),
                param: Rc::clone(p),
                bound_at: None,
                lower: Vec::new(),
                upper: Vec::new(),
            })
            .into();
        poly.function_kinds = FunctionKindScheme {
            parameters: vec![
                Rc::clone(&source_kind),
                Rc::clone(&projected_kind),
                Rc::clone(&observed),
            ],
            bindings: vec![
                binding(&source, Rc::clone(&source_kind)),
                binding(&projected, Rc::clone(&projected_kind)),
            ],
            bounds: vec![
                compare(
                    Rc::clone(&projected_kind),
                    Rc::clone(&observed),
                    false,
                    Subst::id(),
                ),
                compare(Rc::clone(&observed), projected_kind, true, Subst::id()),
                compare(
                    Rc::clone(&source_kind),
                    Rc::clone(&observed),
                    false,
                    Subst::id(),
                ),
                compare(
                    observed,
                    source_kind,
                    true,
                    Subst::discharge(formal, term(applied_at).clone_preserving_ids()),
                ),
            ],
            ..Default::default()
        };
        let scope = [(key, domain)];
        let mut premise = SubtypeRequirement::new(lower.clone(), upper.clone());
        premise.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders: scope.to_vec(),
            lower: Subst::id(),
            upper: Subst::id(),
            guard: None,
        }));
        poly.subtypes.push(premise);
        let generated = HashSet::from([projected.id]);
        let non_functions = HashSet::new();
        let projection = BoundProjection::new(&poly, &generated, &non_functions);
        assert_eq!(
            projection
                .private_kind_views(&mut Solver::new(), projected.id, &lower, &upper, &scope, 1)
                .is_some(),
            !different
        );
    }

    #[test]
    fn a_subtype_basis_uses_a_bound_under_more_binders() {
        let index = Name::fresh("index");
        let extra = Name::fresh("extra");
        let small = vec![(index.clone(), Type::UIntRange(3))];
        let large = vec![
            (index.clone(), Type::UIntRange(3)),
            (extra.clone(), Type::Base(BaseType::Int)),
        ];
        let different = vec![
            (index, Type::UIntRange(4)),
            (extra, Type::Base(BaseType::Int)),
        ];
        let edge = |lower, upper, binders: &[(Name, Type)]| {
            let mut relation =
                SubtypeRequirement::new(Type::UIntRange(lower), Type::UIntRange(upper));
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: binders.to_vec(),
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            relation
        };
        let first = edge(0, 1, &small);
        let last = edge(1, 2, &large);
        let implied = edge(0, 2, &large);
        let other_scope = edge(0, 2, &different);
        let basis = subtype_basis(vec![
            first.clone(),
            last.clone(),
            implied.clone(),
            edge(0, 1, &large),
            other_scope.clone(),
        ]);
        assert_eq!(basis.len(), 3);
        assert!(basis.contains(&first));
        assert!(basis.contains(&last));
        assert!(basis.contains(&other_scope));

        let throughout = edge(0, 2, &small);
        let first_larger = edge(0, 1, &large);
        let basis = subtype_basis(vec![first_larger, last.clone(), throughout.clone()]);
        assert!(basis.contains(&throughout));

        let mut guarded = first;
        guarded.context.as_mut().unwrap().guard = Some(Type::Base(BaseType::Bool));
        let basis = subtype_basis(vec![guarded, last, implied.clone()]);
        assert!(basis.contains(&implied));
    }

    #[test]
    fn a_subtype_basis_instantiates_a_family_at_the_same_argument_twice() {
        use crate::ccl::ty::FamilyApp;

        let int = Type::Base(BaseType::Int);
        let family = || TypeParam::opened_family("At", 1, None, None, vec![int.clone(); 2]);
        let (a, b) = (family(), family());
        let at = |family: &Rc<TypeParam>, x: &Name, y: &Name| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(family),
                [x, y]
                    .into_iter()
                    .map(|n| HeldTerm::new(crate::ccl::Expr::var(n.clone()).with_ty(int.clone())))
                    .collect(),
            ))
        };
        let under = |lower, upper, names: &[&Name]| {
            let mut premise = SubtypeRequirement::new(lower, upper);
            premise.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: names.iter().map(|n| ((*n).clone(), int.clone())).collect(),
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            premise
        };
        let [x, y, k, j] = ["first", "second", "index", "other"].map(Name::fresh);
        let result = Type::Base(BaseType::Bool);
        let supplied = under(at(&a, &x, &y), at(&b, &x, &y), &[&x, &y]);
        let last = under(at(&b, &k, &k), result.clone(), &[&k]);
        let implied = under(at(&a, &k, &k), result.clone(), &[&k]);
        let independent = under(at(&a, &k, &j), result, &[&k, &j]);
        let basis = subtype_basis(vec![
            supplied.clone(),
            last.clone(),
            implied.clone(),
            independent.clone(),
        ]);
        assert!(basis.contains(&supplied));
        assert!(basis.contains(&last));
        assert!(basis.contains(&independent));
        assert!(!basis.contains(&implied));
    }

    #[test]
    fn a_comparison_keeps_unused_binders_that_have_no_other_value() {
        use crate::ccl::ty::FamilyApp;

        let int = Type::Base(BaseType::Int);
        let value = Name::fresh("value");
        let unused = Name::fresh("unused");
        let family = TypeParam::opened_family("At", 1, None, None, vec![int.clone()]);
        let at = Type::FamilyApp(FamilyApp::new(
            family,
            vec![HeldTerm::new(
                crate::ccl::Expr::var(value.clone()).with_ty(int.clone()),
            )],
        ));
        for (domain, expected) in [(int.clone(), 1), (Type::UIntRange(0), 2)] {
            let mut premise = SubtypeRequirement::new(at.clone(), int.clone());
            premise.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: vec![(value.clone(), int.clone()), (unused.clone(), domain)],
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            let graph = SubtypeGraph::new(&[premise]);
            assert_eq!(graph.scopes[1].binders.len(), expected);
            assert_eq!(graph.scopes[1].binders[0].0, value);
        }
    }

    #[rstest::rstest]
    #[case::known_key(true, true, true)]
    #[case::different_domain(false, true, false)]
    #[case::no_collection(true, false, false)]
    fn an_unread_requirement_value_can_come_from_a_scoped_data_function(
        #[case] known_key: bool,
        #[case] in_scope: bool,
        #[case] removed: bool,
    ) {
        use super::super::traits::StdTrait;
        use crate::ccl::{Expr, ty::FamilyApp};

        let mut solver = Solver::new();
        let [value, formal, key, unread] =
            ["collection", "formal", "key", "unread"].map(Name::fresh);
        let collection = Type::Param(TypeParam::opened("Collection", 1, None, None));
        let key_type = Type::Base(BaseType::Bool);
        let actual = if known_key {
            key_type.clone()
        } else {
            Type::Base(BaseType::Int)
        };
        let family = TypeParam::opened_family("At", 1, None, None, vec![Type::Hole]);
        let at = |name: &Name, ty: &Type| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(&family),
                vec![HeldTerm::new(Expr::var(name.clone()).with_ty(ty.clone()))],
            ))
        };
        let mut upper = Type::pi_in(
            &mut solver,
            formal.clone(),
            key_type.clone(),
            at(&formal, &key_type),
        );
        let Type::Fun { fun_kind, .. } = &mut upper else {
            unreachable!();
        };
        *fun_kind = crate::ccl::ty::FunKind::Data(None);
        let mut bound = SubtypeRequirement::new(collection.clone(), upper);
        bound.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders: vec![(value.clone(), collection.clone())],
            lower: Subst::eliminating(HeldTerm::new(
                Expr::var(value.clone()).with_ty(collection.clone()),
            )),
            upper: Subst::id(),
            guard: None,
        }));
        let result = at(&key, &actual);
        let domain = Type::fun(collection.clone(), Type::Base(BaseType::Unit));
        let mut poly = Rc::unwrap_or_clone(PolyScheme::poly(0, domain).polymorphic);
        poly.subtypes.push(bound);
        let mut binders = Vec::new();
        if in_scope {
            binders.push((value.clone(), collection));
        }
        binders.extend([(key.clone(), actual), (unread.clone(), result.clone())]);
        poly.requires.push(Rc::new(TraitRequirement {
            trait_: crate::ccl::lower::std_instances().std_trait(StdTrait::Iterable),
            args: vec![result],
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            assoc: Vec::new(),
            output_refinement: None,
            binders,
            at: None,
            obligation_source: None,
        }));

        remove_unused_requirement_binders(&mut solver, &mut poly);
        let kept = &poly.requires[0].binders;
        assert_eq!(kept.iter().any(|(n, _)| n == &unread), !removed);
        assert!(kept.iter().any(|(n, _)| n == &key));
        if removed {
            assert!(kept.iter().any(|(n, _)| n == &value));
        }
    }

    #[rstest::rstest]
    #[case::empty(0, false, false)]
    #[case::nonempty(1, false, true)]
    #[case::unscoped_proof(0, true, true)]
    fn an_unread_requirement_binder_needs_an_inhabitant(
        #[case] extent: u64,
        #[case] unscoped_proof: bool,
        #[case] removed: bool,
    ) {
        use super::super::traits::StdTrait;

        let mut solver = Solver::new();
        let unused = Name::fresh("unused");
        let mut poly =
            Rc::unwrap_or_clone(PolyScheme::poly(0, Type::Base(BaseType::Unit)).polymorphic);
        poly.requires.push(Rc::new(TraitRequirement {
            trait_: crate::ccl::lower::std_instances().std_trait(StdTrait::Iterable),
            args: vec![Type::Base(BaseType::Int)],
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            assoc: Vec::new(),
            output_refinement: None,
            binders: vec![(unused.clone(), Type::UIntRange(extent))],
            at: None,
            obligation_source: None,
        }));

        if unscoped_proof {
            let mut proof = poly.requires[0].as_ref().clone();
            proof.binders.clear();
            poly.requires.push(Rc::new(proof));
        }
        assert_eq!(
            remove_unused_requirement_binders(&mut solver, &mut poly),
            removed
        );
        minimize_requirements(&mut solver, &mut poly, &InstanceTable::default());
        assert_eq!(poly.requires.len(), 1);
        if removed {
            assert!(poly.requires[0].binders.is_empty());
        } else {
            assert_eq!(poly.requires[0].binders[0].0, unused);
        }
    }

    #[rstest::rstest]
    #[case::empty(0, 1, 1)]
    #[case::nonempty(1, 1, 0)]
    #[case::one_value_is_enough(0, 2, 1)]
    fn an_independent_ordering_can_leave_an_inhabited_scope(
        #[case] extent: u64,
        #[case] count: usize,
        #[case] retained: usize,
    ) {
        use crate::ccl::capabilities::{Capabilities, CapabilitySet, Family};

        let mut solver = Solver::new();
        let mut poly =
            Rc::unwrap_or_clone(PolyScheme::poly(0, Type::Base(BaseType::Unit)).polymorphic);
        let positions = Type::Base(BaseType::Int);
        let binders: Vec<_> = (0..count)
            .map(|_| (Name::fresh("unused"), Type::UIntRange(extent)))
            .collect();
        let scoped = Type::family(&mut solver, binders.clone(), positions.clone());
        let effects = Capabilities::known(CapabilitySet {
            tops: [Family::Write.top()].into(),
            ..CapabilitySet::default()
        });
        let proof = Requirement::written_orderable_if_required_by(scoped.clone(), effects);
        poly.capability_scheme.orderings.push(proof);

        assert_eq!(
            reduce_ordering_scopes(&mut solver, &Telescope::empty(), &mut poly),
            retained < count
        );
        let order = poly.capability_scheme.orderings[0].ordering().unwrap();
        let expected = if retained == 0 {
            positions
        } else {
            Type::family(&mut solver, binders[..retained].to_vec(), positions)
        };
        assert_eq!(order.positions, expected);
    }

    #[rstest::rstest]
    #[case::unread(false)]
    #[case::held_predicate(true)]
    fn an_unconditional_trait_proof_remains_only_when_the_scheme_reads_it(#[case] observed: bool) {
        use super::super::traits::StdTrait;
        use crate::ccl::expr::CallObligation;
        use crate::ccl::{BinOpKind, CompareKind, Expr, Refinement};

        let instances = crate::ccl::lower::std_instances();
        let int = Type::Base(BaseType::Int);
        let boolean = Type::Base(BaseType::Bool);
        let body = if observed {
            let mut predicate = Expr::binop(
                Expr::var(Name::fresh("a")).with_ty(int.clone()),
                BinOpKind::Compare(CompareKind::Equals),
                Expr::var(Name::fresh("b")).with_ty(int.clone()),
            )
            .with_ty(boolean.clone());
            *predicate.node.call_obligation_mut().unwrap() = CallObligation::Premise(0);
            Type::refined_one(boolean, Refinement::born(HeldTerm::new(predicate)))
        } else {
            boolean
        };
        let mut poly = Rc::unwrap_or_clone(PolyScheme::poly(0, body).polymorphic);
        poly.requires.push(Rc::new(TraitRequirement {
            trait_: instances.std_trait(StdTrait::Equatable),
            args: vec![int.clone(), int],
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            assoc: Vec::new(),
            output_refinement: None,
            binders: Vec::new(),
            at: None,
            obligation_source: None,
        }));
        assert_eq!(read_trait_premises(&poly).contains(&0), observed);
        assert_eq!(
            minimize_requirements(&mut Solver::new(), &mut poly, &instances),
            !observed
        );
        assert_eq!(poly.requires.len(), usize::from(observed));
    }

    #[rstest::rstest]
    #[case::ordinary(false, false)]
    #[case::refined(true, false)]
    #[case::free_operand(true, true)]
    fn an_unread_fixed_trait_keeps_its_associated_type_demand(
        #[case] refined: bool,
        #[case] free_operand: bool,
    ) {
        use super::super::traits::{Assoc, StdTrait};
        use crate::ccl::{
            ArithmeticKind, BinOpKind, Lit, RefinementTemplate, ty::OutputRefinement,
        };
        let instances = crate::ccl::lower::std_instances();
        let int = Type::Base(BaseType::Int);
        let parameter = TypeParam::opened("T", 1, None, None);
        let demand = Type::Param(Rc::clone(&parameter));
        let mut poly = Rc::unwrap_or_clone(PolyScheme::poly(0, demand.clone()).polymorphic);
        poly.params
            .push(crate::ccl::ty::PolyParam::with_bound(parameter, None, None));
        let x = Name::fresh("x");
        let binders = if refined && !free_operand {
            vec![(x.clone(), int.clone())]
        } else {
            Vec::new()
        };
        let refinement = refined.then(|| OutputRefinement {
            assoc: Assoc::output(),
            template: RefinementTemplate::BinOp(BinOpKind::Arithmetic(ArithmeticKind::AddRefined)),
            operands: vec![
                HeldTerm::new(crate::ccl::Expr::var(x).with_ty(int.clone())),
                HeldTerm::new(crate::ccl::Expr::lit(Lit::int(1)).with_ty(int.clone())),
            ],
        });
        let mut solver = Solver::new();
        let expected = refinement
            .as_ref()
            .map_or_else(|| int.clone(), |r| r.refine(&mut solver, int.clone()));
        poly.requires.push(Rc::new(TraitRequirement {
            trait_: instances.std_trait(if refined {
                StdTrait::AddableRefined
            } else {
                StdTrait::Addable
            }),
            args: vec![int.clone(), int.clone()],
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            assoc: vec![(Assoc::output(), demand.clone())],
            output_refinement: refinement,
            binders: binders.clone(),
            at: None,
            obligation_source: None,
        }));
        assert_eq!(
            minimize_requirements(&mut solver, &mut poly, &instances),
            !free_operand
        );
        if free_operand {
            assert_eq!(poly.requires.len(), 1);
            assert!(poly.subtypes.is_empty());
            return;
        }
        assert!(poly.requires.is_empty());
        let [comparison] = poly.subtypes.as_slice() else {
            panic!("expected one associated type demand");
        };
        assert_eq!(comparison.lower, expected);
        assert_eq!(comparison.upper, demand);
        assert_eq!(
            comparison
                .context
                .as_ref()
                .map_or(&[][..], |scope| scope.binders.as_slice()),
            binders.as_slice()
        );
    }

    #[rstest::rstest]
    #[case::index_only(false, false, None, true)]
    #[case::has_a_value_read(true, false, None, false)]
    #[case::uses_another_value(false, true, None, false)]
    #[case::independent_flow(false, false, Some(false), true)]
    #[case::flow_uses_the_index(false, false, Some(true), false)]
    fn a_family_index_is_omitted_only_if_its_value_is_unused(
        #[case] reads_value: bool,
        #[case] other_value: bool,
        #[case] key_uses_index: Option<bool>,
        #[case] removed: bool,
    ) {
        use crate::ccl::{
            Expr,
            ty::{CollectionProjection, FamilyApp, PolyParam, TypeKind},
        };

        let mut solver = Solver::new();
        let [formal, other] = ["source", "other"].map(Name::fresh);
        let int = Type::Base(BaseType::Int);
        let domain = Type::data_fun(int.clone(), int.clone());
        let family = TypeParam::opened_family("At", 1, None, None, vec![domain.clone()])
            .with_index_names([formal.clone()]);
        let mut declaration = PolyParam::with_bound(Rc::clone(&family), None, None);
        declaration.kind = TypeKind::family(vec![domain.clone()], None);
        let at = |name: &Name| HeldTerm::new(Expr::var(name.clone()).with_ty(domain.clone()));
        let value = Type::FamilyApp(FamilyApp::new(
            Rc::clone(&family),
            vec![at(if other_value { &other } else { &formal })],
        ));
        let mut binders = vec![(formal.clone(), domain.clone())];
        if other_value {
            binders.push((other, domain.clone()));
        }
        let mut premise = SubtypeRequirement::new(value, int.clone());
        premise.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders,
            lower: Subst::id(),
            upper: Subst::id(),
            guard: None,
        }));
        let mut poly = Rc::unwrap_or_clone(
            PolyScheme::poly(0, Type::fun(domain.clone(), int.clone())).polymorphic,
        );
        poly.params.push(declaration);
        if reads_value {
            let mut actual_key = SubtypeRequirement::new(
                Type::CollectionProjection(CollectionProjection::keys(at(&formal))),
                int,
            );
            actual_key.context = premise.context.clone();
            poly.subtypes.push(actual_key);
        }
        if let Some(uses_index) = key_uses_index {
            use crate::ccl::{
                capabilities::{Effect, LocatedCapability},
                place::{EvaluatedKey, Footprint, FootprintStep},
            };
            solver.binder_domains.insert(formal.clone(), domain);
            let name = if uses_index { formal } else { Name::fresh("k") };
            let scope = Telescope::empty().extended(name.clone());
            let owner = CapabilityVar::declare(1, scope, Default::default());
            poly.capability_scheme.parameters.push(Rc::clone(&owner));
            poly.capability_scheme
                .premises
                .push(CapabilityPremise::Contains {
                    owner,
                    value: LocatedCapability {
                        item: Capability::Causes(Effect::WriteCell(Footprint {
                            root: Name::fresh("cell"),
                            path: vec![FootprintStep::Index(Some(EvaluatedKey::Value(name)))],
                        })),
                        at: None,
                    },
                });
        }
        poly.subtypes.push(premise);
        let mut generated = HashSet::from([family.id]);

        assert_eq!(
            remove_unused_family_indices(&mut solver, &mut poly, &mut generated),
            removed
        );
        assert_eq!(poly.params[0].param.arity, usize::from(!removed));
        assert_eq!(poly.subtypes.last().unwrap().context.is_none(), removed);
    }

    #[rstest::rstest]
    #[case::all_indices(3, true, false)]
    #[case::some_indices(2, true, false)]
    #[case::written_family(2, false, false)]
    #[case::also_returned(2, true, true)]
    fn a_restricted_family_bound_is_a_strengthening(
        #[case] width: u64,
        #[case] inferred: bool,
        #[case] returned: bool,
    ) {
        use crate::ccl::{
            Expr,
            ty::{FamilyApp, PolyParam, TypeKind},
        };

        let mut solver = Solver::new();
        let key = Name::fresh("k");
        let domain = Type::UIntRange(3);
        let int = Type::Base(BaseType::Int);
        let family = TypeParam::opened_family("F", 1, None, None, vec![domain.clone()])
            .with_index_names([key.clone()]);
        let mut declaration = PolyParam::with_bound(Rc::clone(&family), None, None);
        declaration.kind = TypeKind::family(vec![domain.clone()], None);
        let at = |ty| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(&family),
                vec![HeldTerm::new(Expr::var(key.clone()).with_ty(ty))],
            ))
        };
        let range = Type::UIntRange(width);
        let mut premise = SubtypeRequirement::new(at(range.clone()), int.clone());
        premise.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders: vec![(key.clone(), range)],
            lower: Subst::id(),
            upper: Subst::id(),
            guard: None,
        }));
        let callback = Type::fun_binding(
            crate::ccl::FunBinder::Whole(key.clone()),
            domain.clone(),
            at(domain.clone()),
            crate::ccl::ty::FunKind::Compute,
        );
        let result = if returned {
            callback.clone()
        } else {
            int.clone()
        };
        let mut poly =
            Rc::unwrap_or_clone(PolyScheme::poly(0, Type::fun(callback, result)).polymorphic);
        poly.params.push(declaration);
        poly.subtypes.push(premise);
        let generated = inferred.then_some(family.id).into_iter().collect();
        let graph = SubtypeGraph::new(&poly.subtypes);
        let exact =
            projected_type_aliases(&mut solver, &mut poly, &generated, &graph, &HashSet::new());
        assert_eq!(exact.contains_key(&family.id), width == 3);
        let strengthened = strengthen_private_family_bounds(&mut solver, &mut poly, &generated);
        assert_eq!(strengthened, inferred && !returned && width < 3);
        if strengthened {
            assert!(poly.params.is_empty());
            let callback = poly.body.domain().unwrap();
            assert_eq!(callback.domain(), Some(domain));
            assert_eq!(callback.codomain(), Some(int.clone()));
            assert_eq!(poly.body.codomain(), Some(int));
        }
    }

    #[rstest::rstest]
    #[case::hidden(true, false, false, true)]
    #[case::unconstrained(false, false, false, false)]
    #[case::exposed(true, true, false, false)]
    #[case::multiple_inputs(true, false, true, false)]
    fn a_private_family_can_take_a_single_non_function_capture(
        #[case] known: bool,
        #[case] exposed: bool,
        #[case] another: bool,
        #[case] choose: bool,
    ) {
        let solver = &mut Solver::new();
        let indices = vec![(Name::fresh("k"), Type::UIntRange(2))];
        let declaration = indexed_parameter("F", 1, &indices);
        let family = Rc::clone(&declaration.param);
        let at_key = parameter_at_indices(Rc::clone(&family), indices.clone());
        let int = Type::Base(BaseType::Int);
        let body = if exposed {
            Type::family(solver, indices.clone(), at_key.clone())
        } else {
            int.clone()
        };
        let mut poly = Rc::unwrap_or_clone(PolyScheme::poly(0, body).polymorphic);
        poly.params.push(declaration);
        let capture = Type::Infer(InferVar::fresh(solver, 0));
        if known {
            constrain_subtype(solver, &int, &capture, &mut ConstrainCache::new()).unwrap();
        }
        let relation = |lower, upper| {
            let mut r = SubtypeRequirement::new(lower, upper);
            r.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: indices.clone(),
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            r
        };
        poly.subtypes
            .push(relation(capture.clone(), at_key.clone()));
        if another {
            poly.subtypes.push(relation(int.clone(), at_key.clone()));
        }
        poly.subtypes.push(relation(at_key, int.clone()));
        assert_eq!(
            strengthen_private_family_bounds(solver, &mut poly, &HashSet::from([family.id])),
            choose
        );
        if choose {
            assert!(poly.params.is_empty());
            let demand = poly.subtypes.last().unwrap();
            assert_eq!(demand.lower, capture);
            assert_eq!(demand.upper, int);
        }
    }

    #[rstest::rstest]
    #[case::scalar(Type::Base(BaseType::Int), true)]
    #[case::invariant_domain(Type::data_fun(Type::UIntRange(2), Type::Base(BaseType::Int)), false)]
    fn a_joined_bound_requires_a_common_representation(#[case] bound: Type, #[case] lift: bool) {
        let solver = &mut Solver::new();
        let key = Name::fresh("k");
        let domain = Type::UIntRange(2);
        let indices = vec![(key.clone(), domain)];
        let declaration = indexed_parameter("F", 1, &indices);
        let family = Rc::clone(&declaration.param);
        let mut poly =
            Rc::unwrap_or_clone(PolyScheme::poly(0, Type::Base(BaseType::Int)).polymorphic);
        poly.params.push(declaration);
        let mut premise = SubtypeRequirement::new(
            parameter_at_indices(Rc::clone(&family), indices.clone()),
            bound,
        );
        premise.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders: Vec::new(),
            lower: Subst::join(key),
            upper: Subst::id(),
            guard: None,
        }));
        poly.subtypes.push(premise);
        assert_eq!(
            strengthen_private_family_bounds(solver, &mut poly, &HashSet::from([family.id])),
            lift
        );
        assert_eq!(
            poly.subtypes[0].pointwise_binders(),
            lift.then_some(indices.as_slice())
        );
    }

    #[test]
    fn a_lower_bound_proves_equality_only_when_it_cannot_widen() {
        let parameter = Type::Param(TypeParam::declared("T"));
        let equal = |lower| {
            let graph = SubtypeGraph::new(&[SubtypeRequirement::new(lower, parameter.clone())]);
            !graph.equality_components(0).is_empty()
        };
        assert!(equal(Type::Base(BaseType::UInt)));
        assert!(!equal(Type::UIntRange(3)));
    }

    #[test]
    fn incompatible_lower_bounds_do_not_choose_an_equality() {
        let parameter = Type::Param(TypeParam::declared("T"));
        let graph = SubtypeGraph::new(&[
            SubtypeRequirement::new(Type::Base(BaseType::Int), parameter.clone()),
            SubtypeRequirement::new(Type::Base(BaseType::Bool), parameter),
        ]);
        assert!(graph.equality_components(0).is_empty());
    }

    #[test]
    fn equality_components_include_bounds_under_fewer_binders() {
        let index = Name::fresh("index");
        let binders = vec![(index, Type::UIntRange(3))];
        let edge = |lower, upper, binders: &[(Name, Type)]| {
            let mut relation =
                SubtypeRequirement::new(Type::UIntRange(lower), Type::UIntRange(upper));
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: binders.to_vec(),
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            relation
        };
        let a = edge(0, 1, &[]);
        let b = edge(1, 2, &binders);
        let c = edge(2, 0, &binders);
        let graph = SubtypeGraph::new(&[a.clone(), b.clone(), c.clone()]);
        assert!(graph.equality_components(0).is_empty());
        let classes = graph.equality_components(1);
        assert_eq!(classes.len(), 1);
        assert_eq!(classes[0].len(), 3);
        let mut guarded = a;
        guarded.context.as_mut().unwrap().guard = Some(Type::Base(BaseType::Bool));
        let graph = SubtypeGraph::new(&[guarded, b, c]);
        assert!(graph.equality_components(1).is_empty());
    }

    #[test]
    fn a_subtype_basis_uses_a_defining_equality_in_its_own_scope() {
        use crate::ccl::TypedExpr;
        use crate::ccl::ty::FamilyApp;

        let index = Name::fresh("index");
        let int = Type::Base(BaseType::Int);
        let f = TypeParam::opened_family("F", 1, None, None, vec![int.clone()]);
        let app = Type::FamilyApp(FamilyApp::new(
            f,
            vec![HeldTerm::new(TypedExpr::var(&index).with_ty(int))],
        ));
        let anchor = Type::UIntRange(1);
        let other = Type::UIntRange(2);
        let edge = |lower: &Type, upper: &Type, domain| {
            let mut premise = SubtypeRequirement::new(lower.clone(), upper.clone());
            premise.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: vec![(index.clone(), Type::UIntRange(domain))],
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            premise
        };
        let mut definition = edge(&app, &anchor, 3);
        definition.defines_family = true;
        let other_scope = edge(&anchor, &app, 4);
        let basis = subtype_basis(vec![
            definition.clone(),
            edge(&app, &other, 3),
            edge(&other, &anchor, 3),
            edge(&anchor, &other, 3),
            other_scope.clone(),
        ]);
        assert_eq!(basis.len(), 4);
        assert!(basis.contains(&definition));
        assert!(basis.contains(&other_scope));
        assert!(basis.contains(&edge(&anchor, &other, 3)));
        assert!(basis.contains(&edge(&other, &anchor, 3)));
    }

    #[rstest::rstest]
    #[case::equal_in_both_positions(true, false, false)]
    #[case::closed_lower_bound_in_covariant_position(false, true, false)]
    #[case::closed_lower_bound_in_both_positions(false, false, false)]
    #[case::earlier_parameter_in_covariant_position(false, true, true)]
    #[case::earlier_parameter_in_both_positions(false, false, true)]
    fn an_unscoped_parameter_can_use_its_extremal_bound(
        #[case] reciprocal: bool,
        #[case] covariant: bool,
        #[case] open: bool,
    ) {
        use crate::ccl::ty::{PolyParam, TypeKind};

        let anchor = open.then(|| TypeParam::opened("Source", 1, None, None));
        let domain = anchor.clone().map_or(Type::UIntRange(3), Type::Param);
        let parameter = TypeParam::opened_family("Keys", 1, None, None, vec![]);
        let keys = Type::Param(Rc::clone(&parameter));
        let body = |ty: Type| {
            if covariant {
                ty
            } else {
                Type::fun(ty.clone(), ty)
            }
        };
        let mut scheme = PolyScheme::poly(0, body(keys.clone()));
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        let declaration = |param| PolyParam {
            param,
            kind: TypeKind::Type,
            bound_at: None,
            lower: Vec::new(),
            upper: Vec::new(),
        };
        poly.params.extend(anchor.iter().cloned().map(declaration));
        poly.params.push(declaration(Rc::clone(&parameter)));
        let scope = Telescope::empty();
        let kind = FunKindVar::quantified(1, scope.clone(), KindPin::Unpinned, vec![], None);
        poly.function_kinds.parameters.push(Rc::clone(&kind));
        poly.function_kinds.bindings.push(TypeParameterBinding {
            parameter: parameter.id,
            kind,
            witness_scopes: Vec::new(),
        });
        poly.subtypes
            .push(SubtypeRequirement::new(domain.clone(), keys.clone()));
        if reciprocal {
            poly.subtypes
                .push(SubtypeRequirement::new(keys.clone(), domain.clone()));
        }

        reduce_type_and_kind_relations(
            &mut Solver::new(),
            &scope,
            poly,
            &mut Evidence::default(),
            &HashSet::from([parameter.id]),
        );
        let eliminated = reciprocal || covariant;
        assert_eq!(
            substitute_family_definitions(&mut Solver::new(), poly),
            eliminated
        );
        if eliminated {
            assert_eq!(poly.body, body(domain));
            assert_eq!(poly.params.len(), usize::from(open));
            assert!(poly.subtypes.is_empty());
            assert!(poly.function_kinds.is_empty());
        } else {
            assert_eq!(poly.body, body(keys));
            assert_eq!(poly.params.len(), 1 + usize::from(open));
            assert_eq!(poly.subtypes.len(), 1);
        }
    }

    #[rstest::rstest]
    #[case::visible_comparison(true, false, true)]
    #[case::out_of_scope_comparison(false, false, false)]
    #[case::result_is_observed(true, true, false)]
    fn a_join_uses_a_stated_upper_alternative_only_in_its_scope(
        #[case] visible: bool,
        #[case] named: bool,
        #[case] discharged: bool,
    ) {
        use super::super::traits::{Assoc, StdTrait};

        let mut solver = Solver::new();
        let a = TypeParam::opened("A", 1, None, None);
        let b = TypeParam::opened("B", 1, None, None);
        let mut c = TypeParam::opened("C", 2, None, None);
        TypeParam::set_stated(
            &mut c,
            vec![(Type::Param(Rc::clone(&a)), None)],
            vec![(Type::Param(Rc::clone(&b)), None)],
        );
        solver.stated_params.push(Rc::clone(&c));

        let requirement = Rc::new(TraitRequirement {
            trait_: crate::ccl::lower::std_instances().std_trait(StdTrait::Join),
            args: vec![Type::Tuple(vec![
                Type::Param(Rc::clone(&a)),
                Type::Param(Rc::clone(&b)),
            ])],
            assoc: named
                .then(|| (Assoc::output(), Type::Param(Rc::clone(&b))))
                .into_iter()
                .collect(),
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            output_refinement: None,
            binders: Vec::new(),
            at: None,
            obligation_source: None,
        });
        assert_eq!(
            reduce_join_alternatives(
                &solver,
                &[],
                |p| p == a.id || p == b.id || (p == c.id && visible),
                requirement,
            )
            .is_none(),
            discharged,
        );
    }

    #[test]
    fn a_quantified_join_supplies_a_comparison_only_in_the_same_typed_scope() {
        let binders = vec![(Name::fresh("value"), Type::Base(BaseType::Int))];
        let mut scope = SubtypeContext {
            lexical: Vec::new(),
            binders: binders.clone(),
            lower: Subst::id(),
            upper: Subst::id(),
            guard: None,
        };
        assert!(join_replays_scope(Some(&scope), &binders));
        assert!(!join_replays_scope(None, &binders));
        scope.guard = Some(Type::Base(BaseType::Bool));
        assert!(!join_replays_scope(Some(&scope), &binders));
        scope.guard = None;
        scope.binders[0].1 = Type::Base(BaseType::Bool);
        assert!(!join_replays_scope(Some(&scope), &binders));
    }

    #[test]
    fn comparisons_from_a_join_can_prove_other_comparisons() {
        use super::super::traits::{Assoc, StdTrait};

        let a = Type::Param(TypeParam::declared("A"));
        let b = Type::Param(TypeParam::declared("B"));
        let output = Type::Param(TypeParam::declared("Output"));
        let zero = Type::UIntRange(1);
        let binders = vec![(Name::fresh("value"), Type::Base(BaseType::Int))];
        let edge = |lower: &Type, upper: &Type| {
            let mut relation = SubtypeRequirement::new(lower.clone(), upper.clone());
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: binders.clone(),
                lower: Subst::id(),
                upper: Subst::id(),
                guard: None,
            }));
            relation
        };
        let direct = edge(&a, &b);
        let mut scheme = PolyScheme::poly(0, output.clone());
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        poly.subtypes = subtype_basis(vec![
            direct.clone(),
            edge(&a, &output),
            edge(&b, &output),
            edge(&zero, &output),
        ]);
        poly.requires.push(Rc::new(TraitRequirement {
            trait_: crate::ccl::lower::std_instances().std_trait(StdTrait::Join),
            args: vec![Type::Tuple(vec![b, zero])],
            assoc: vec![(Assoc::output(), output)],
            binders,
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            output_refinement: None,
            at: None,
            obligation_source: None,
        }));
        remove_replayed_join_comparisons(poly);
        assert_eq!(poly.subtypes, [direct]);
    }

    #[rstest::rstest]
    #[case::equality_in_the_declared_scope(true, false)]
    #[case::only_one_direction(false, false)]
    #[case::enclosing_witness_is_still_in_scope(true, true)]
    fn equal_families_share_the_same_outer_collection_projection(
        #[case] reciprocal: bool,
        #[case] enclosing_witness: bool,
    ) {
        use crate::ccl::TypedExpr;
        use crate::ccl::infer_var::WitnessScope;
        use crate::ccl::ty::{FamilyApp, PolyParam, TypeKind, Witness};

        let int = Type::Base(BaseType::Int);
        let index = Name::fresh("index");
        let value = Name::fresh("collection");
        let params = ["Collection", "View", "SameView"].map(|name| {
            TypeParam::opened_family(name, 1, None, None, vec![int.clone()])
                .with_index_names([index.clone()])
        });
        let [collection, view, same_view] = params.each_ref().map(|param| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(param),
                vec![HeldTerm::new(TypedExpr::var(&index).with_ty(int.clone()))],
            ))
        });
        let term = HeldTerm::new(TypedExpr::var(&value).with_ty(collection.clone()));
        let projection = Subst::eliminating(term);
        let edge = |lower, upper, lower_frame, upper_frame| {
            let mut relation = SubtypeRequirement::new(lower, upper);
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: vec![(index.clone(), int.clone())],
                lower: lower_frame,
                upper: upper_frame,
                guard: None,
            }));
            relation
        };
        let scope = Telescope::empty().extended(value);
        let mut scheme = PolyScheme::poly(0, Type::Tuple(vec![view.clone(), same_view.clone()]));
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        for param in &params {
            poly.params.push(PolyParam {
                param: Rc::clone(param),
                kind: TypeKind::family(vec![int.clone()], None),
                bound_at: None,
                lower: Vec::new(),
                upper: Vec::new(),
            });
            let kind = FunKindVar::quantified(1, scope.clone(), KindPin::Unpinned, vec![], None);
            let mut witness_scopes = Vec::new();
            if enclosing_witness && param.id == params[0].id {
                let witness = Witness::mint(TypeKind::Enumerated(vec![int.clone()]));
                witness_scopes.push(WitnessScope::Binders(vec![*witness.id()]));
            }
            poly.function_kinds.parameters.push(Rc::clone(&kind));
            poly.function_kinds.bindings.push(TypeParameterBinding {
                parameter: param.id,
                kind,
                witness_scopes,
            });
        }
        for family in [&view, &same_view] {
            poly.subtypes.push(edge(
                family.clone(),
                collection.clone(),
                Subst::id(),
                projection.clone(),
            ));
            if reciprocal {
                poly.subtypes.push(edge(
                    collection.clone(),
                    family.clone(),
                    projection.clone(),
                    Subst::id(),
                ));
            }
        }

        let generated = HashSet::from([params[1].id, params[2].id]);
        reduce_type_and_kind_relations(
            &mut Solver::new(),
            &scope,
            poly,
            &mut Evidence::default(),
            &generated,
        );
        let expected = match (reciprocal, enclosing_witness) {
            (false, _) => HashSet::new(),
            (true, true) => HashSet::from([params[2].id]),
            (true, false) => generated,
        };
        let defined: HashSet<_> = poly
            .subtypes
            .iter()
            .filter_map(|r| r.defined_parameter().map(|(p, _)| p.id))
            .collect();
        assert_eq!(defined, expected);
        assert_eq!(poly.function_kinds.bindings.len(), 3 - defined.len());
        if reciprocal {
            assert!(substitute_family_definitions(&mut Solver::new(), poly));
            assert_eq!(poly.body, Type::Tuple(vec![view.clone(), view]));
            assert_eq!(poly.params.len(), 2);
        }
        if reciprocal && !enclosing_witness {
            let [definition] = poly.subtypes.as_slice() else {
                panic!("expected one definition of the shared projection");
            };
            assert_eq!(definition.defined_parameter().unwrap().0.id, params[1].id);
            assert_eq!(definition.context.as_ref().unwrap().upper, projection);
        } else {
            assert!(poly.subtypes.iter().all(|r| !r.defines_family));
            if enclosing_witness {
                assert_eq!(poly.subtypes.len(), 2);
                assert!(
                    poly.subtypes
                        .iter()
                        .any(|r| r.context.as_ref().unwrap().lower == projection)
                );
                assert!(
                    poly.subtypes
                        .iter()
                        .any(|r| r.context.as_ref().unwrap().upper == projection)
                );
            }
        }
    }

    #[rstest::rstest]
    #[case::matching_domain(false, BaseType::Int, true)]
    #[case::mismatched_domain(false, BaseType::Bool, false)]
    #[case::matching_argument(true, BaseType::Int, true)]
    #[case::mismatched_argument(true, BaseType::Bool, false)]
    fn a_family_application_must_agree_after_substitution(
        #[case] change_argument: bool,
        #[case] fixed: BaseType,
        #[case] allowed: bool,
    ) {
        let int = Type::Base(BaseType::Int);
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let domain = indexed_parameter("Domain", 1, &[(x.clone(), int.clone())]);
        let family = parameter_at_indices(Rc::clone(&domain.param), vec![(x.clone(), int.clone())]);
        let (declared, actual) = if change_argument {
            (Type::Base(fixed), family.clone())
        } else {
            (family.clone(), Type::Base(fixed))
        };
        let dependent = indexed_parameter(
            "Dependent",
            1,
            &[(x.clone(), int.clone()), (y.clone(), declared)],
        );
        let ty = parameter_at_indices(
            Rc::clone(&dependent.param),
            vec![(x, int.clone()), (y, actual)],
        );
        let mut scheme = PolyScheme::poly(0, ty);
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        poly.params = vec![domain, dependent];
        assert_eq!(
            scope_domains_accept_witnesses(
                &mut Solver::new(),
                poly,
                [(&family, &int)],
                if change_argument {
                    Side::Neg
                } else {
                    Side::Pos
                },
                &[]
            ),
            allowed
        );
    }

    #[rstest::rstest]
    #[case::preserved(BaseType::Int, true)]
    #[case::excluded(BaseType::Bool, false)]
    fn a_restricted_argument_slot_must_accept_its_binder(
        #[case] domain: BaseType,
        #[case] allowed: bool,
    ) {
        let int = Type::Base(BaseType::Int);
        let x = Name::fresh("x");
        let parameter = indexed_parameter("Domain", 1, &[(x.clone(), int.clone())]);
        let family = parameter_at_indices(Rc::clone(&parameter.param), vec![(x, int.clone())]);
        let mut scheme = PolyScheme::poly(0, int.clone());
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        poly.params = vec![parameter];
        assert_eq!(
            scope_domains_accept_witnesses(
                &mut Solver::new(),
                poly,
                [(&family, &int)],
                Side::Pos,
                &[(family.clone(), Type::Base(domain))]
            ),
            allowed
        );
    }

    #[test]
    fn a_shared_typed_slot_checks_each_scope() {
        let int = Type::Base(BaseType::Int);
        let x = Name::fresh("x");
        let other = Name::fresh("other");
        let parameter = TypeParam::opened("T", 1, None, None);
        let term = HeldTerm::new(
            crate::ccl::TypedExpr::var(&x).with_ty(Type::Param(Rc::clone(&parameter))),
        );
        let scheme = PolyScheme::poly(0, int.clone());
        let mut out = ScopedDomainReads::new(&Solver::new(), &scheme.polymorphic);
        for (name, domain) in [
            (&x, int.clone()),
            (&x, Type::Base(BaseType::Bool)),
            (&other, int),
        ] {
            let mut slots = ScopedSlots::new(&mut out, std::iter::once((name, &domain)));
            assert!(slots.enter_term(&term));
            term.walk_held(&mut slots);
            slots.leave_term(&term);
        }
        assert_eq!(out.reads.types.get(&parameter.id), Some(&1));
        assert_eq!(out.views.len(), 2);
        assert!(out.unscoped_slots.contains(&parameter.id));
    }

    #[test]
    fn a_defining_family_substitutes_its_argument_throughout_the_scheme() {
        use crate::ccl::capabilities::{Capabilities, Requirement};
        use crate::ccl::ty::{FamilyApp, PolyParam, TypeKind};
        use crate::ccl::{Lit, TypedExpr};

        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let index = Name::fresh("index");
        let ignored = Name::fresh("ignored");
        let source = Name::fresh("source");
        let result = TypeParam::opened_family("Result", 1, None, None, vec![int.clone()]);
        let alias = TypeParam::opened_family("Alias", 1, None, None, vec![int.clone(); 2]);
        let app = |param: &Rc<TypeParam>, argument| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(param),
                vec![HeldTerm::new(argument)],
            ))
        };
        let var = |name| TypedExpr::var(name).with_ty(int.clone());
        let arg = || TypedExpr::lit(Lit::int(42)).with_ty(int.clone());
        let alias_at = |ignored, index| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(&alias),
                vec![HeldTerm::new(ignored), HeldTerm::new(index)],
            ))
        };
        let original = alias_at(TypedExpr::lit(Lit::int(17)).with_ty(int.clone()), arg());
        let expected = app(&result, arg());
        let dependent =
            TypeParam::opened_family("Dependent", 1, None, None, vec![original.clone()]);

        let mut definition = SubtypeRequirement::new(
            alias_at(var(&ignored), var(&index)),
            app(&result, var(&source)),
        );
        definition.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders: vec![(ignored, int.clone()), (index.clone(), int.clone())],
            lower: Subst::id(),
            upper: Subst::rename(&source, &index),
            guard: None,
        }));
        definition.defines_family = true;

        let mut relation = SubtypeRequirement::new(int.clone(), int.clone());
        relation.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders: Vec::new(),
            lower: Subst::discharge(Name::fresh("value"), arg().with_ty(original.clone())),
            upper: Subst::id(),
            guard: None,
        }));
        let mut scheme = PolyScheme::poly(0, original.clone());
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        poly.params = [&result, &alias, &dependent]
            .into_iter()
            .map(|param| PolyParam {
                param: Rc::clone(param),
                kind: TypeKind::family(param.index_domains().to_vec(), None),
                bound_at: None,
                lower: Vec::new(),
                upper: Vec::new(),
            })
            .collect();
        poly.subtypes = vec![definition, relation];
        poly.capability_scheme.orderings = vec![Requirement::written_orderable_if_required_by(
            original,
            Capabilities::none(),
        )];

        assert!(substitute_family_definitions(solver, poly));
        assert_eq!(poly.body, expected);
        let [result_decl, dependent_decl] = poly.params.as_slice() else {
            panic!("only the two independent declarations should remain");
        };
        assert_eq!(result_decl.param.id, result.id);
        assert_eq!(dependent_decl.param.id, dependent.id);
        assert_eq!(
            dependent_decl.param.index_domains(),
            std::slice::from_ref(&expected)
        );
        assert_eq!(
            dependent_decl.kind.family_domains(),
            Some(std::slice::from_ref(&expected))
        );
        assert_eq!(
            poly.capability_scheme.orderings[0]
                .ordering()
                .unwrap()
                .positions,
            expected
        );
        let [relation] = poly.subtypes.as_mut_slice() else {
            panic!("only the premise with the typed substitution should remain");
        };
        let mut types = Vec::new();
        relation
            .context
            .as_mut()
            .unwrap()
            .lower
            .for_each_term_type_mut(&mut |ty| types.push(ty.clone()));
        assert_eq!(types, vec![expected]);
    }

    #[test]
    fn substituting_a_key_family_preserves_its_instantiated_domains() {
        use crate::ccl::ty::{
            CollectionProjection, FamilyApp, FunKind, PolyParam, TypeKind, Witness,
        };
        use crate::ccl::{FunBinder, TypedExpr};

        let int = Type::Base(BaseType::Int);
        let list = Type::list_of(int.clone());
        let index = Name::fresh("collection");
        let family = TypeParam::opened_family("KeysOf", 1, None, None, vec![list.clone()]);
        let apply =
            |term: Rc<HeldTerm>| Type::FamilyApp(FamilyApp::new(Rc::clone(&family), vec![term]));
        let formal = HeldTerm::new(TypedExpr::var(index.clone()).with_ty(list.clone()));
        let mut definition = SubtypeRequirement::new(
            apply(Rc::clone(&formal)),
            Type::CollectionProjection(CollectionProjection::keys(formal)),
        );
        definition.defines_family = true;
        definition.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders: vec![(index, list.clone())],
            lower: Subst::id(),
            upper: Subst::id(),
            guard: None,
        }));

        for length in [1, 3] {
            let witness = Witness::mint(TypeKind::Enumerated(vec![Type::UIntRange(length)]));
            let boxed = Type::fun_binding(
                FunBinder::None,
                Type::WitnessRef(*witness.id()),
                int.clone(),
                FunKind::Data(Some(Rc::new(vec![witness]))),
            );
            let argument = Name::fresh("argument");
            let actual = HeldTerm::new(
                TypedExpr::apply(
                    TypedExpr::var(argument.clone()).with_ty(boxed.clone()),
                    TypedExpr::builtin(crate::ccl::Builtin::Id)
                        .with_ty(Type::fun(boxed.clone(), boxed.clone())),
                )
                .with_ty(boxed.clone()),
            );
            let scheme = PolyScheme::poly(0, Type::data_fun(apply(actual), int.clone()));
            let mut original = (*scheme.polymorphic).clone();
            original.params.push(PolyParam {
                param: Rc::clone(&family),
                kind: TypeKind::family(vec![list.clone()], None),
                bound_at: None,
                lower: Vec::new(),
                upper: Vec::new(),
            });
            original.subtypes.push(definition.clone());
            let mut reduced = original.clone();
            assert!(substitute_family_definitions(
                &mut Solver::new(),
                &mut reduced
            ));
            assert!(reduced.params.is_empty() && reduced.subtypes.is_empty());

            for (label, poly) in [("original", original), ("reduced", reduced)] {
                for demanded_length in [length, length + 1] {
                    let solver = &mut Solver::new();
                    solver
                        .binder_domains
                        .insert(argument.clone(), boxed.clone());
                    let scope = Telescope::empty().extended(argument.clone());
                    let value = PolyScheme::from_poly(0, poly.clone()).instantiate_with_params(
                        solver,
                        0,
                        &scope,
                        crate::ccl::provenance::NodeId::fresh().into(),
                        &[],
                        Default::default(),
                    );
                    assert_eq!(
                        crate::ccl::subst::type_free_vars(&value.ty),
                        BTreeSet::from([argument.clone()]),
                        "{label} with length {length}",
                    );
                    let demanded = Type::data_fun(Type::UIntRange(demanded_length), int.clone());
                    let comparison =
                        constrain_subtype(solver, &value.ty, &demanded, &mut ConstrainCache::new());
                    assert_eq!(
                        comparison.is_ok(),
                        demanded_length == length,
                        "{label} with length {length} against {demanded_length}: {:?} compared as {comparison:?}",
                        value.ty
                    );
                }
            }
        }
    }

    #[rstest::rstest]
    #[case::unscoped(false)]
    #[case::scoped(true)]
    fn a_private_domain_projects_inside_an_unscoped_associated_bound(#[case] scoped: bool) {
        use super::super::traits::{Assoc, StdTrait};
        use crate::ccl::infer_var::WitnessScope;
        use crate::ccl::ty::{FunKind, PolyParam, TypeParameterBinding};

        let scope = Telescope::empty();
        let collection = FunKindVar::quantified(1, scope.clone(), KindPin::Data, vec![], None);
        let domain_kind = FunKindVar::quantified(1, scope.clone(), KindPin::Unpinned, vec![], None);
        let domain = TypeParam::opened("Domain", 1, None, None);
        let int = Type::Base(BaseType::Int);
        let mut poly = (*PolyScheme::poly(0, int.clone()).polymorphic).clone();
        poly.params
            .push(PolyParam::with_bound(Rc::clone(&domain), None, None));
        poly.function_kinds
            .parameters
            .extend([Rc::clone(&collection), Rc::clone(&domain_kind)]);
        poly.function_kinds.bindings.push(TypeParameterBinding {
            parameter: domain.id,
            kind: domain_kind,
            witness_scopes: vec![WitnessScope::Kind(Rc::clone(&collection))],
        });
        poly.requires.push(Rc::new(TraitRequirement {
            trait_: crate::ccl::lower::std_instances().std_trait(StdTrait::Iterable),
            args: vec![Type::list_of(int.clone())],
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            assoc: vec![(
                Assoc::Declared("Elements".into()),
                Type::Fun {
                    binder: crate::ccl::FunBinder::None,
                    fun_kind: FunKind::Var(collection),
                    domain: Box::new(Type::Param(Rc::clone(&domain))),
                    codomain: Box::new(int.clone()),
                    capabilities: crate::ccl::capabilities::Capabilities::none(),
                },
            )],
            binders: scoped
                .then(|| (Name::fresh("value"), int))
                .into_iter()
                .collect(),
            output_refinement: None,
            at: None,
            obligation_source: None,
        }));
        project_function_holes(&mut poly, &HashSet::from([domain.id]));
        let Type::Fun {
            fun_kind: FunKind::Var(kind),
            domain,
            ..
        } = &poly.requires[0].assoc[0].1
        else {
            panic!("expected the collection bound");
        };
        assert_eq!(matches!(&**domain, Type::Hole), !scoped);
        assert_eq!(kind.is_hole(), !scoped);
        assert_eq!(poly.params.is_empty(), !scoped);
        assert_eq!(poly.function_kinds.is_empty(), !scoped);
    }

    #[rstest::rstest]
    #[case::independent(false)]
    #[case::reads_the_private_parameter(true)]
    fn a_shared_term_keeps_only_the_parameters_it_reads(#[case] reads_parameter: bool) {
        let parameter = TypeParam::declared("Slot");
        let slot = Type::Param(Rc::clone(&parameter));
        let result = if reads_parameter {
            slot.clone()
        } else {
            Type::Base(BaseType::Int)
        };
        let collection = Type::data_fun(Type::UIntRange(3), result);
        let name = Name::fresh("collection");
        let held = HeldTerm::new(crate::ccl::Expr::var(&name).with_ty(collection));
        let keys = Type::CollectionProjection(crate::ccl::ty::CollectionProjection::keys(held));
        let mut local = BodyProjectionReads::for_local_region();
        let mut all = BodyProjectionReads::default();
        if !reads_parameter {
            slot.walk_held(&mut local);
            slot.walk_held(&mut all);
        }
        keys.walk_held(&mut local);
        keys.walk_held(&mut all);
        keys.walk_held(&mut all);
        assert_eq!(all.types.get(&parameter.id), Some(&1));
        assert_eq!(local.types.get(&parameter.id), Some(&1));
        assert_eq!(
            all.accounts_for_type_reads(&local, [parameter.id], 0),
            !reads_parameter
        );
    }

    #[rstest::rstest]
    #[case::private(false)]
    #[case::domain_used_outside_the_bound(true)]
    fn dependent_collection_slots_are_projected_only_together(#[case] shared: bool) {
        use crate::ccl::infer_var::WitnessScope;
        use crate::ccl::ty::{FamilyApp, FunKind, PolyParam};

        let int = Type::Base(BaseType::Int);
        let source = Name::fresh("source");
        let key = Name::fresh("key");
        let scope = Telescope::empty().extended(source.clone());
        let data = FunKindVar::quantified(1, scope.clone(), KindPin::Data, vec![], None);
        let mut poly = (*PolyScheme::poly(0, int.clone()).polymorphic).clone();
        poly.function_kinds.parameters.push(Rc::clone(&data));
        let mut slot = |label, telescope: &Telescope, indices: &[(Name, Type)]| {
            let domains: Vec<_> = indices.iter().map(|(_, ty)| ty.clone()).collect();
            let parameter = TypeParam::opened_family(label, 1, None, None, domains.clone())
                .with_index_names(indices.iter().map(|(name, _)| name.clone()));
            poly.params.push(PolyParam {
                param: Rc::clone(&parameter),
                kind: crate::ccl::ty::TypeKind::family(domains, None),
                bound_at: None,
                lower: vec![],
                upper: vec![],
            });
            let kind =
                FunKindVar::quantified(1, telescope.clone(), KindPin::Unpinned, vec![], None);
            poly.function_kinds.parameters.push(Rc::clone(&kind));
            poly.function_kinds.bindings.push(TypeParameterBinding {
                parameter: parameter.id,
                kind,
                witness_scopes: vec![WitnessScope::Kind(Rc::clone(&data))],
            });
            Type::FamilyApp(FamilyApp::new(
                parameter,
                indices
                    .iter()
                    .map(|(name, ty)| {
                        HeldTerm::new(crate::ccl::Expr::var(name).with_ty(ty.clone()))
                    })
                    .collect(),
            ))
        };
        let domain = slot("Domain", &scope, &[(source.clone(), int.clone())]);
        let result = slot(
            "Result",
            &scope.extended(key.clone()),
            &[(source.clone(), int.clone()), (key.clone(), domain.clone())],
        );
        let mut bound = SubtypeRequirement::new(
            Type::list_of(int.clone()),
            Type::Fun {
                binder: crate::ccl::FunBinder::Whole(key),
                fun_kind: FunKind::Var(Rc::clone(&data)),
                domain: Box::new(domain.clone()),
                codomain: Box::new(result),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            },
        );
        bound.context = Some(Box::new(SubtypeContext {
            lexical: vec![],
            binders: vec![(source, int)],
            lower: Subst::id(),
            upper: Subst::id(),
            guard: None,
        }));
        if shared {
            let mut other = SubtypeRequirement::new(domain, Type::Base(BaseType::UInt));
            other.context = bound.context.clone();
            poly.subtypes.push(other);
        }
        poly.subtypes.push(bound);
        let generated = poly.params.iter().map(|p| p.param.id).collect();
        assert_eq!(project_function_holes(&mut poly, &generated), !shared);
        assert_eq!(poly.params.len(), if shared { 2 } else { 0 });
        let Type::Fun {
            fun_kind: FunKind::Var(kind),
            domain,
            codomain,
            ..
        } = &poly.subtypes.last().unwrap().upper
        else {
            panic!("expected a collection bound");
        };
        assert_eq!(kind.is_hole(), !shared);
        assert_eq!(matches!(&**domain, Type::Hole), !shared);
        assert_eq!(matches!(&**codomain, Type::Hole), !shared);
    }

    #[rstest::rstest]
    #[case::default_kind(false, false, false)]
    #[case::same_telescope(false, false, true)]
    #[case::different_telescope(true, false, true)]
    #[case::external_kind_bound(false, true, true)]
    fn projecting_a_function_slot_requires_a_local_kind_namespace(
        #[case] different_telescope: bool,
        #[case] external_bound: bool,
        #[case] explicit_kind: bool,
    ) {
        use crate::ccl::ty::{FamilyApp, FunKind, FunctionKindBound, PolyParam, TypeKind};

        let int = Type::Base(BaseType::Int);
        let key = Name::fresh("key");
        let scope = Telescope::empty().extended(key.clone());
        let owner = FunKindVar::quantified(1, scope.clone(), KindPin::Unpinned, vec![], None);
        let view_scope = if different_telescope {
            scope.extended(Name::fresh("other"))
        } else {
            scope
        };
        let view = FunKindVar::quantified(
            1,
            view_scope,
            KindPin::Unpinned,
            vec![],
            Some(Rc::clone(&owner)),
        );
        let output = TypeParam::opened_family("Output", 1, None, None, vec![int.clone()])
            .with_index_names([key.clone()]);
        let result = Type::FamilyApp(FamilyApp::new(
            Rc::clone(&output),
            vec![HeldTerm::new(
                crate::ccl::Expr::var(&key).with_ty(int.clone()),
            )],
        ));
        let body = Type::fun_binding(
            crate::ccl::FunBinder::Whole(key.clone()),
            int.clone(),
            result,
            FunKind::Data(None),
        );
        let mut poly = (*PolyScheme::poly(0, body).polymorphic).clone();
        poly.params.push(PolyParam {
            param: Rc::clone(&output),
            kind: TypeKind::family(vec![int], None),
            bound_at: None,
            lower: vec![],
            upper: vec![],
        });
        if explicit_kind {
            let kinds = &mut poly.function_kinds;
            kinds
                .parameters
                .extend([Rc::clone(&owner), Rc::clone(&view)]);
            kinds.bindings.push(TypeParameterBinding {
                parameter: output.id,
                kind: Rc::clone(&view),
                witness_scopes: vec![],
            });
            let lower_bound = |lower: Rc<FunKindVar>| FunctionKindBound {
                owner: Rc::clone(&view),
                other: FunKind::Var(lower),
                lower: true,
                frame: Subst::id(),
                reciprocal_at: None,
            };
            kinds.bounds.push(lower_bound(owner));
            if external_bound {
                let outside =
                    FunKindVar::quantified(1, Telescope::empty(), KindPin::Unpinned, vec![], None);
                kinds.parameters.push(Rc::clone(&outside));
                kinds.bounds.push(lower_bound(outside));
            }
        }
        let project = !different_telescope && !external_bound;
        assert_eq!(
            project_function_holes(&mut poly, &HashSet::from([output.id])),
            project
        );
        assert_eq!(poly.params.is_empty(), project);
        assert_eq!(poly.function_kinds.is_empty(), project);
        assert_eq!(
            matches!(&poly.body, Type::Fun { codomain, .. } if matches!(&**codomain, Type::Hole)),
            project
        );
    }

    #[rstest::rstest]
    #[case::associated_result(false, 1)]
    #[case::independent_result_contribution(true, 1)]
    #[case::forwarding_chain(false, 64)]
    fn projecting_an_associated_bound_reconsiders_the_result(
        #[case] another_lower: bool,
        #[case] relay_count: usize,
    ) {
        use super::super::traits::{Assoc, StdTrait};
        use crate::ccl::ty::{PolyParam, TypeKind};

        let int = Type::Base(BaseType::Int);
        let relays: Vec<_> = (0..relay_count)
            .map(|i| TypeParam::opened(format!("Relay{i}"), 1, None, None))
            .collect();
        let result = TypeParam::opened("Result", 1, None, None);
        let result_ty = Type::Param(Rc::clone(&result));
        let mut poly =
            (*PolyScheme::poly(0, Type::fun(int.clone(), result_ty.clone())).polymorphic).clone();
        for parameter in relays.iter().chain([&result]) {
            poly.params
                .push(PolyParam::with_bound(Rc::clone(parameter), None, None));
        }
        poly.requires.push(Rc::new(TraitRequirement {
            trait_: crate::ccl::lower::std_instances().std_trait(StdTrait::Addable),
            args: vec![int.clone(), int.clone()],
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            assoc: vec![(Assoc::output(), Type::Param(Rc::clone(&relays[0])))],
            binders: Vec::new(),
            output_refinement: None,
            at: None,
            obligation_source: None,
        }));
        for (lower, upper) in relays.iter().zip(relays.iter().skip(1).chain([&result])) {
            poly.subtypes.push(SubtypeRequirement::new(
                Type::Param(Rc::clone(lower)),
                Type::Param(Rc::clone(upper)),
            ));
        }
        if another_lower {
            poly.subtypes.push(SubtypeRequirement::new(int, result_ty));
        }
        let generated = relays.iter().chain([&result]).map(|p| p.id).collect();
        let mut solver = Solver::new();
        let scope = Telescope::empty();
        assert!(project_bounds(
            &mut solver,
            &scope,
            &generated,
            &HashSet::new(),
            &DeclaredAssocBounds::new(),
            &mut poly
        ));
        assert_eq!(poly.params.len(), 1, "the chain reduces in one round");
        project_bounds(
            &mut solver,
            &scope,
            &generated,
            &HashSet::new(),
            &DeclaredAssocBounds::new(),
            &mut poly,
        );

        assert_eq!(poly.params.len(), 1, "{poly:?}");
        let [(_, Type::Param(output))] = poly.requires[0].assoc.as_slice() else {
            panic!("one associated result: {poly:?}");
        };
        assert_eq!(output.id, result.id);
        assert_eq!(poly.is_member(output), !another_lower);
        assert_eq!(poly.subtypes.len(), usize::from(another_lower));
        assert!(matches!(poly.params[0].kind, TypeKind::Type));
    }

    #[rstest::rstest]
    #[case::result(false)]
    #[case::argument(true)]
    fn replacing_a_sole_bound_preserves_the_types_a_caller_can_use(#[case] argument: bool) {
        use crate::ccl::infer::solver::constrain::constrain_subtype_premise;
        use crate::ccl::infer::solver::smt::NoScope;
        use crate::ccl::ty::{PolyParam, TypeKind};

        let scope = Telescope::empty();
        let int = Type::Base(BaseType::Int);
        let uint = Type::Base(BaseType::UInt);
        let parameter = TypeParam::opened_family("T", 1, None, None, Vec::new());
        let place = Type::Param(Rc::clone(&parameter));
        let kind = FunKindVar::quantified(1, scope.clone(), KindPin::Plain, Vec::new(), None);
        let signature = |ty| {
            if argument {
                Type::fun(ty, int.clone())
            } else {
                Type::fun(int.clone(), ty)
            }
        };
        let scheme = PolyScheme::poly(0, signature(place.clone()));
        let mut original = (*scheme.polymorphic).clone();
        original.params.push(PolyParam {
            param: Rc::clone(&parameter),
            kind: TypeKind::Type,
            bound_at: None,
            lower: Vec::new(),
            upper: Vec::new(),
        });
        original.function_kinds.parameters.push(Rc::clone(&kind));
        original.function_kinds.bindings.push(TypeParameterBinding {
            parameter: parameter.id,
            kind,
            witness_scopes: Vec::new(),
        });
        let bound = Type::data_fun(Type::UIntRange(3), Type::UIntRange(2));
        original.subtypes.push(if argument {
            SubtypeRequirement::new(place.clone(), bound)
        } else {
            SubtypeRequirement::new(bound, place.clone())
        });
        let generated = HashSet::from([parameter.id]);
        let project = |poly: &mut PolyType| {
            let mut solver = Solver::new();
            project_bounds(
                &mut solver,
                &scope,
                &generated,
                &HashSet::new(),
                &DeclaredAssocBounds::new(),
                poly,
            );
        };
        let mut reduced = original.clone();
        project(&mut reduced);
        assert!(reduced.params.is_empty() && reduced.subtypes.is_empty());
        assert!(reduced.function_kinds.parameters.is_empty());
        for (label, poly) in [("original", &original), ("projected", &reduced)] {
            for (keys, element, fits) in [
                (3, Type::UIntRange(2), true),
                (3, uint.clone(), !argument),
                (3, Type::UIntRange(1), argument),
                (2, uint.clone(), false),
                (3, int.clone(), false),
            ] {
                let solver = &mut Solver::new();
                let use_ = PolyScheme::from_poly(0, poly.clone()).instantiate_with_params(
                    solver,
                    0,
                    &scope,
                    crate::ccl::provenance::NodeId::fresh().into(),
                    &[],
                    Default::default(),
                );
                for premise in &use_.bounds {
                    constrain_subtype_premise(
                        solver,
                        premise,
                        &mut ConstrainCache::new(),
                        &NoScope,
                    )
                    .unwrap();
                }
                let demanded = signature(Type::data_fun(Type::UIntRange(keys), element));
                assert_eq!(
                    constrain_subtype(solver, &use_.ty, &demanded, &mut ConstrainCache::new())
                        .is_ok(),
                    fits,
                    "{label}: {demanded}",
                );
            }
        }

        // If another requirement reads the parameter, choosing the sole bound
        // for it could change whether that requirement is satisfied.
        let other_bound = Type::data_fun(Type::UIntRange(3), uint);
        original.subtypes.push(if argument {
            SubtypeRequirement::new(other_bound, place)
        } else {
            SubtypeRequirement::new(place, other_bound)
        });
        let observed = original.clone();
        project(&mut original);
        assert_eq!(original, observed);
    }

    #[test]
    fn a_scoped_association_can_use_its_only_upper_bound() {
        use crate::ccl::infer::solver::traits::{Assoc, StdTrait};
        use crate::ccl::ty::{FamilyApp, PolyParam, TypeKind};

        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let index = Name::fresh("key");
        let scope = Telescope::empty();
        let parameter = TypeParam::opened_family("Output", 1, None, None, vec![int.clone()])
            .with_index_names([index.clone()]);
        let at_key = Type::FamilyApp(FamilyApp::new(
            Rc::clone(&parameter),
            vec![HeldTerm::new(
                crate::ccl::TypedExpr::var(index.clone()).with_ty(int.clone()),
            )],
        ));
        let mut poly = (*PolyScheme::poly(0, int.clone()).polymorphic).clone();
        poly.params.push(PolyParam {
            param: Rc::clone(&parameter),
            kind: TypeKind::family(vec![int.clone()], None),
            bound_at: None,
            lower: Vec::new(),
            upper: Vec::new(),
        });
        let kind = FunKindVar::quantified(
            1,
            scope.extended(index.clone()),
            KindPin::Unpinned,
            Vec::new(),
            None,
        );
        poly.function_kinds.parameters.push(Rc::clone(&kind));
        poly.function_kinds.bindings.push(TypeParameterBinding {
            parameter: parameter.id,
            kind,
            witness_scopes: Vec::new(),
        });
        let mut premise = SubtypeRequirement::new(at_key.clone(), int.clone());
        let binders = vec![(index, int.clone())];
        premise.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders: binders.clone(),
            lower: Subst::id(),
            upper: Subst::id(),
            guard: None,
        }));
        poly.subtypes.push(premise);
        let output = Assoc::output();
        poly.requires.push(Rc::new(TraitRequirement {
            trait_: crate::ccl::lower::std_instances().std_trait(StdTrait::Addable),
            args: vec![int.clone(), int.clone()],
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            assoc: vec![(output.clone(), at_key)],
            output_refinement: None,
            binders,
            at: None,
            obligation_source: None,
        }));

        project_bounds(
            solver,
            &scope,
            &HashSet::from([parameter.id]),
            &HashSet::new(),
            &DeclaredAssocBounds::new(),
            &mut poly,
        );

        assert!(poly.subtypes.is_empty());
        assert!(poly.params.is_empty() && poly.function_kinds.is_empty());
        assert_eq!(poly.requires[0].assoc, vec![(output, int)]);
    }

    #[test]
    fn a_subtype_basis_joins_premises_without_local_binders() {
        let edge =
            |lower, upper| SubtypeRequirement::new(Type::UIntRange(lower), Type::UIntRange(upper));
        let frame = Subst::rename(Name::fresh("from"), Name::fresh("to"));
        let framed_edge = |lower, upper| {
            let mut relation = edge(lower, upper);
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: Vec::new(),
                lower: frame.clone(),
                upper: Subst::id(),
                guard: None,
            }));
            relation
        };

        let first = framed_edge(0, 1);
        let second = edge(1, 2);
        let basis = subtype_basis(vec![first.clone(), second.clone(), framed_edge(0, 2)]);
        assert_eq!(basis.len(), 2);
        assert!(basis.contains(&first));
        assert!(basis.contains(&second));
    }

    #[test]
    fn a_subtype_basis_identifies_closed_functions_up_to_parameter_names() {
        use crate::ccl::capabilities::{Capabilities, CapabilitySet, Effect};
        use crate::ccl::ty::{FunBinder, FunKind};
        let boolean = Type::Base(BaseType::Bool);
        let edge = |binder, effect| {
            let mut set = CapabilitySet::default();
            if effect {
                set.causes.insert(Effect::RunTransaction);
            }
            let function = Type::Fun {
                binder,
                fun_kind: FunKind::Compute,
                domain: Box::new(Type::Tuple(vec![boolean.clone(), boolean.clone()])),
                codomain: Box::new(boolean.clone()),
                capabilities: Capabilities::known(set),
            };
            SubtypeRequirement::new(function, Type::UIntRange(3))
        };
        let first = edge(FunBinder::Whole(Name::fresh("x")), false);
        let other = edge(FunBinder::Whole(Name::fresh("y")), false);
        let two = edge(FunBinder::Parameters(vec![None, None]), false);
        let committing = edge(FunBinder::Whole(Name::fresh("z")), true);
        let basis = subtype_basis(vec![first.clone(), other, two.clone(), committing.clone()]);
        assert_eq!(basis.len(), 3);
        assert!(basis.contains(&first));
        assert!(basis.contains(&two));
        assert!(basis.contains(&committing));
    }

    #[test]
    fn a_subtype_basis_joins_only_equal_views_of_an_endpoint() {
        let scope = vec![(Name::fresh("index"), Type::UIntRange(3))];
        let source = Name::fresh("parameter");
        let at = |value| {
            Subst::discharge(
                source.clone(),
                crate::ccl::Expr::lit(crate::ccl::Lit::int(value)),
            )
        };
        let edge = |lower, lower_frame, upper, upper_frame| {
            let mut relation =
                SubtypeRequirement::new(Type::UIntRange(lower), Type::UIntRange(upper));
            relation.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: scope.clone(),
                lower: lower_frame,
                upper: upper_frame,
                guard: None,
            }));
            relation
        };
        let first = edge(0, at(0), 1, at(1));
        let second = edge(1, at(1), 2, at(2));
        let different = edge(1, at(3), 2, at(2));
        let implied = edge(0, at(0), 2, at(2));

        let basis = subtype_basis(vec![
            first.clone(),
            second.clone(),
            different.clone(),
            implied.clone(),
        ]);
        assert_eq!(basis.len(), 3);
        assert!(basis.contains(&first));
        assert!(basis.contains(&second));
        assert!(basis.contains(&different));
        assert!(subtype_basis(vec![first, different, implied.clone()]).contains(&implied));
    }

    #[test]
    fn a_uniform_bound_entails_only_its_typed_instances() {
        let solver = &mut Solver::new();
        let index = Name::fresh("index");
        let scope = Telescope::empty().extended(index.clone());
        let ty = Type::Infer(InferVar::fresh_in(solver, 1, &scope));
        let at = |width| {
            Subst::discharge(
                &index,
                crate::ccl::Expr::lit(crate::ccl::Lit::int(1)).with_ty(Type::UIntRange(width)),
            )
        };
        let bounds = [
            Bound::conc(ty.clone()),
            Bound::edge(solver, at(3), ty.clone(), at(3)),
            Bound::edge(solver, at(3), ty, at(7)),
        ];
        let kept: Vec<_> = subtype_bounds(solver, &bounds).collect();
        assert_eq!(kept.len(), 2);
        assert!(std::ptr::eq(kept[0], &bounds[0]));
        assert!(std::ptr::eq(kept[1], &bounds[2]));
        assert_eq!(subtype_bounds(solver, &bounds[1..]).count(), 2);
    }

    #[rstest::rstest]
    #[case::satisfied(false)]
    #[case::violated(true)]
    fn a_private_fixed_clause_is_eliminated_only_if_it_holds(#[case] writes: bool) {
        use crate::ccl::capabilities::{Blame, Capabilities, LocatedCapability, Upper};

        let solver = &mut Solver::new();
        let telescope = Telescope::empty();
        let var = CapabilityVar::declare(1, telescope.clone(), Default::default());
        let mut scheme = PolyScheme::poly(0, Type::Base(BaseType::Int));
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        poly.capability_scheme.parameters.push(Rc::clone(&var));
        poly.capability_scheme
            .premises
            .push(CapabilityPremise::Within {
                owner: Rc::clone(&var),
                upper: Upper {
                    allowed: Capabilities::none(),
                    of_causes: true,
                    of_requires: true,
                    forbidden: Default::default(),
                    blame: Blame::Signature(None),
                },
            });
        if writes {
            poly.capability_scheme
                .premises
                .push(CapabilityPremise::Contains {
                    owner: var,
                    value: LocatedCapability {
                        item: Capability::Causes(Effect::AffectWorld),
                        at: None,
                    },
                });
        }
        clauses::generalize(solver, Some(&telescope), poly);
        assert_eq!(poly.capability_scheme.is_empty(), !writes);
    }

    fn cap_type(v: &Rc<CapabilityVar>) -> Type {
        Type::fun(Type::Base(BaseType::UInt), Type::Base(BaseType::UInt))
            .with_capabilities(crate::ccl::capabilities::Capabilities::var(Rc::clone(v)))
    }

    #[rstest::rstest]
    #[case::provided_effects(false, false, true)]
    #[case::retains_a_check_on_a_conditional_proof(true, false, true)]
    #[case::does_not_export_an_iteration_name(false, true, true)]
    #[case::discharges_a_condition_that_cannot_order(false, true, false)]
    fn an_effect_read_uses_the_same_clause_parameter_as_its_callback(
        #[case] checked: bool,
        #[case] private_position: bool,
        #[case] reads_callback: bool,
    ) {
        use crate::ccl::capabilities::{Blame, Capabilities, Filter, LocatedCapability, Upper};

        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let input = CapabilityVar::declare(1, scope.clone(), Default::default());
        let guard = CapabilityVar::declare(1, scope.clone(), Default::default());
        let output = CapabilityVar::declare(1, scope.clone(), Default::default());
        let positions = if private_position {
            let collection = crate::ccl::Expr::var(Name::fresh("iteration")).with_ty(
                Type::data_fun(Type::Base(BaseType::Int), Type::Base(BaseType::Int)),
            );
            Type::CollectionProjection(crate::ccl::ty::CollectionProjection::keys(HeldTerm::new(
                collection,
            )))
        } else {
            Type::Base(BaseType::Int)
        };
        let requirement = Requirement::written_orderable_if_required_by(
            positions,
            Capabilities::var(Rc::clone(&guard)),
        )
        .quantified_ordering(solver);
        let body = Type::fun(cap_type(&input), Type::Base(BaseType::Int))
            .with_capabilities(Capabilities::var(Rc::clone(&output)));
        let mut scheme = PolyScheme::poly(0, body);
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        poly.capability_scheme.parameters =
            vec![Rc::clone(&input), Rc::clone(&guard), Rc::clone(&output)];
        poly.capability_scheme.orderings.push(requirement.clone());
        let empty_requires = Upper {
            allowed: Capabilities::none(),
            of_causes: false,
            of_requires: true,
            forbidden: Default::default(),
            blame: Blame::Signature(None),
        };
        poly.capability_scheme.premises = vec![
            CapabilityPremise::OpenInput(Rc::clone(&input)),
            CapabilityPremise::Within {
                owner: Rc::clone(&input),
                upper: empty_requires.clone(),
            },
            CapabilityPremise::Flows(CapabilityFlow {
                source: Rc::clone(&input),
                target: Rc::clone(&output),
                filter: Filter::default(),
            }),
            CapabilityPremise::Contains {
                owner: Rc::clone(&output),
                value: LocatedCapability {
                    item: Capability::Requires(requirement),
                    at: None,
                },
            },
        ];
        if reads_callback {
            poly.capability_scheme
                .premises
                .push(CapabilityPremise::Flows(CapabilityFlow {
                    source: input,
                    target: guard,
                    filter: Filter {
                        of_causes: Some(true),
                        ..Default::default()
                    },
                }));
        }
        if checked {
            poly.capability_scheme
                .premises
                .push(CapabilityPremise::Within {
                    owner: output,
                    upper: empty_requires,
                });
        }

        let reducible = !checked && (!private_position || !reads_callback);
        assert_eq!(clauses::generalize(solver, Some(&scope), poly), reducible);
        if !reducible {
            assert!(!poly.capability_scheme.parameters.is_empty());
            return;
        }
        assert!(poly.capability_scheme.parameters.is_empty());
        assert!(poly.capability_scheme.premises.is_empty());
        if !reads_callback {
            assert!(crate::ccl::free_names::names_in_type_with_capabilities(&poly.body).is_empty());
            let Type::Fun { capabilities, .. } = &poly.body else {
                unreachable!()
            };
            assert!(capabilities.known_set().unwrap().requires.is_empty());
            return;
        }
        let [parameter] = poly.params.as_slice() else {
            panic!("the callback supplies exactly one effect parameter");
        };
        let required = &poly.capability_scheme.orderings[0];
        let set = required
            .ordering()
            .unwrap()
            .capabilities
            .known_set()
            .unwrap();
        assert_eq!(set.params.len(), 1);
        assert_eq!(
            set.params.iter().next().unwrap().param.id,
            parameter.param.id
        );
        let id = parameter.param.id;

        let at = crate::ccl::provenance::NodeId::fresh();
        let instance =
            scheme.instantiate_with_params(solver, 0, &scope, at.into(), &[], Default::default());
        let actual = &instance.clause_parameters[&id];
        let requirement = instance.capability_scheme.orderings[0].clone();
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        assert!(
            !requirement.is_satisfied(solver),
            "an open callback can still order its loop"
        );
        actual.set_open_input(solver, false);
        assert!(
            requirement.is_satisfied(solver),
            "an effect-free callback cannot order its loop"
        );
        actual.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::Raise(crate::ccl::capabilities::Raised::at(
                    at,
                    Type::Base(BaseType::Int),
                ))),
                at: None,
            },
        );
        assert!(
            !requirement.is_satisfied(solver),
            "an escaping raise orders the loop"
        );
    }

    #[rstest::rstest]
    #[case::independent(false, false, false, None)]
    #[case::unknown_index(true, false, false, None)]
    #[case::value_index(true, true, false, None)]
    #[case::opposite_variance(false, false, true, None)]
    #[case::value_parameter(true, false, false, Some(crate::ccl::place::ParameterMode::Value))]
    #[case::borrowed_parameter(true, false, false, Some(crate::ccl::place::ParameterMode::Borrow))]
    fn a_scoped_function_bound_exposes_its_independent_capabilities(
        #[case] scoped: bool,
        #[case] known_value: bool,
        #[case] opposite_variance: bool,
        #[case] mode: Option<crate::ccl::place::ParameterMode>,
    ) {
        use crate::ccl::ty::PolyParam;

        let solver = &mut Solver::new();
        let definition = Telescope::empty();
        let index = Name::fresh("index");
        if known_value {
            solver
                .binder_domains
                .insert(index.clone(), Type::Base(BaseType::Int));
        }
        if let Some(mode) = mode {
            solver
                .parameter_groups
                .insert(index.clone(), (index.clone(), mode));
        }
        let input_scope = if scoped {
            definition.extended(index.clone())
        } else {
            definition.clone()
        };
        let input = CapabilityVar::declare(1, input_scope, Default::default());
        let output = CapabilityVar::declare(1, definition.clone(), Default::default());
        let body = cap_type(if opposite_variance { &input } else { &output });
        let mut scheme = PolyScheme::poly(0, body);
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        let parameter = TypeParam::declared("Callback");
        poly.params
            .push(PolyParam::with_bound(Rc::clone(&parameter), None, None));
        let mut bound = SubtypeRequirement::new(Type::Param(parameter), cap_type(&input));
        bound.context = Some(Box::new(SubtypeContext {
            binders: vec![(index, Type::Base(BaseType::Int))],
            lexical: Vec::new(),
            lower: Subst::id(),
            upper: Subst::id(),
            guard: None,
        }));
        let mut second = bound.clone();
        second.upper = Type::fun(Type::Base(BaseType::Int), Type::Base(BaseType::UInt))
            .with_capabilities(crate::ccl::capabilities::Capabilities::var(Rc::clone(
                &input,
            )));
        poly.subtypes.extend([bound, second]);
        poly.capability_scheme.parameters = vec![Rc::clone(&input), Rc::clone(&output)];
        poly.capability_scheme.premises = vec![
            CapabilityPremise::OpenInput(Rc::clone(&input)),
            CapabilityPremise::Flows(CapabilityFlow {
                source: input,
                target: output,
                filter: Default::default(),
            }),
        ];
        let reducible =
            (!scoped || known_value || mode == Some(crate::ccl::place::ParameterMode::Value))
                && !opposite_variance;
        assert_eq!(
            clauses::generalize(solver, Some(&definition), poly),
            reducible
        );
        assert_eq!(poly.capability_scheme.is_empty(), reducible);
    }

    fn cap_variables(ty: &Type) -> Vec<Rc<CapabilityVar>> {
        use crate::ccl::capabilities::Repr;
        let Type::Tuple(parts) = ty else {
            panic!("tuple of functions");
        };
        parts
            .iter()
            .map(|ty| {
                let Type::Fun { capabilities, .. } = ty else {
                    panic!("function");
                };
                let Repr::Var(v) = capabilities.repr() else {
                    panic!("capability variable");
                };
                Rc::clone(v)
            })
            .collect()
    }

    #[rstest::rstest]
    #[case::identity(None, 2)]
    #[case::effects_only(Some(true), 4)]
    fn capability_flow_uses_the_same_projected_basis_as_subtyping(
        #[case] of_causes: Option<bool>,
        #[case] retained: usize,
    ) {
        use crate::ccl::capabilities::{
            Capability, Effect, Filter, LocatedCapability, Requirement,
        };
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let original: Vec<_> = (0..40)
            .map(|i| CapabilityVar::fresh(solver, 1 + (i % 2), &scope))
            .collect();
        for (i, pair) in original.windows(2).enumerate() {
            let direction = if i == 20 { of_causes } else { None };
            pair[1].flows_from(
                solver,
                &pair[0],
                Filter {
                    of_causes: direction,
                    ..Filter::default()
                },
            );
        }
        for pair in original.windows(2) {
            let flows = pair[0].generating_flows(solver);
            let mut outgoing = flows.iter().filter(|flow| flow.source.uid == pair[0].uid);
            assert_eq!(outgoing.next().unwrap().target.uid, pair[1].uid);
            assert!(outgoing.next().is_none());
        }
        let body = Type::Tuple(vec![
            cap_type(&original[0]),
            cap_type(original.last().unwrap()),
        ]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        let caps = &scheme.polymorphic.capability_scheme;
        assert_eq!(caps.parameters.len(), retained);
        assert!(
            caps.parameters
                .iter()
                .all(|v| v.is_quantified() && v.home().is_none())
        );
        assert_eq!(caps.premises.len(), retained - 1);
        assert!(
            caps.premises
                .iter()
                .all(|p| matches!(p, CapabilityPremise::Flows(_)))
        );
        let at_use = |solver: &mut Solver| {
            let at = crate::ccl::provenance::NodeId::fresh();
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &scope,
                at.into(),
                &[],
                Default::default(),
            );
            assert!(instance.capability_scheme.emit(solver, at).is_empty());
            cap_variables(&instance.ty)
        };
        let a = at_use(solver);
        let b = at_use(solver);
        a[0].record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::AffectWorld),
                at: None,
            },
        );
        let requirement = Capability::Requires(Requirement::observe_world());
        a[0].record(
            solver,
            LocatedCapability {
                item: requirement.clone(),
                at: None,
            },
        );
        let result: Vec<_> = a[1].resolved(solver).iter().cloned().collect();
        assert!(
            result
                .iter()
                .any(|c| c.item == Capability::Causes(Effect::AffectWorld))
        );
        assert_eq!(
            result.iter().any(|c| c.item == requirement),
            of_causes.is_none()
        );
        assert!(b[1].resolved(solver).is_empty());
        assert!(original.last().unwrap().resolved(solver).is_empty());
    }

    #[rstest::rstest]
    #[case::place_in_scope(true, false, 2)]
    #[case::place_leaves_scope(false, false, 3)]
    #[case::located_flow_in_scope(true, true, 2)]
    #[case::located_flow_leaves_scope(false, true, 3)]
    fn a_capability_flow_bypasses_a_scope_only_if_it_preserves_the_place(
        #[case] place_in_scope: bool,
        #[case] at_call: bool,
        #[case] retained: usize,
    ) {
        use crate::ccl::capabilities::{Capability, Effect, Filter, LocatedCapability};
        use crate::ccl::{Name, provenance::NodeId};
        let solver = &mut Solver::new();
        let place = Name::fresh("place");
        let outer = Telescope::empty();
        let scope = outer.extended(place);
        let through = if place_in_scope {
            scope.extended(Name::fresh("inner"))
        } else {
            Telescope::empty().extended(Name::fresh("sibling"))
        };
        let source = CapabilityVar::fresh(solver, 1, &scope);
        let relay = CapabilityVar::fresh(solver, 1, &through);
        let result = CapabilityVar::fresh(solver, 1, &scope);
        let call = at_call.then(NodeId::fresh);
        relay.flows_from(
            solver,
            &source,
            Filter {
                at: call,
                ..Default::default()
            },
        );
        result.flows_from(solver, &relay, Filter::default());
        relay.define_direction(solver, true);

        let body = Type::Tuple(vec![cap_type(&source), cap_type(&result)]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        assert_eq!(
            scheme.polymorphic.capability_scheme.parameters.len(),
            retained
        );
        let at = NodeId::fresh();
        let instance =
            scheme.instantiate_with_params(solver, 0, &outer, at.into(), &[], Default::default());
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        let vars = cap_variables(&instance.ty);
        let place = vars[0].telescope.iter().next().unwrap().clone();
        for item in [
            Capability::Causes(Effect::Write(place.into())),
            Capability::Causes(Effect::AffectWorld),
        ] {
            vars[0].record(solver, LocatedCapability { item, at: Some(at) });
        }
        let resolved: Vec<_> = vars[1].resolved(solver).iter().cloned().collect();
        assert_eq!(resolved.len(), if place_in_scope { 2 } else { 1 });
        assert!(resolved.iter().all(|entry| entry.at == call.or(Some(at))));
    }

    #[rstest::rstest]
    #[case::parallel_paths(false, 2)]
    #[case::return_to_source(true, 3)]
    fn projected_capability_flows_keep_each_paths_last_site(
        #[case] cyclic: bool,
        #[case] retained: usize,
    ) {
        use crate::ccl::capabilities::{Effect, Filter, LocatedCapability, Pushed};
        use crate::ccl::provenance::NodeId;
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let source = CapabilityVar::fresh(solver, 1, &scope);
        let left = CapabilityVar::fresh(solver, 1, &scope);
        let right = CapabilityVar::fresh(solver, 1, &scope);
        let result = CapabilityVar::fresh(solver, 1, &scope);
        let last_left = NodeId::fresh();
        let last_right = NodeId::fresh();
        let return_site = NodeId::fresh();
        let located = |at| Filter {
            at: Some(at),
            ..Default::default()
        };
        left.flows_from(solver, &source, located(NodeId::fresh()));
        result.flows_from(solver, &left, located(last_left));
        right.flows_from(solver, &source, located(last_right));
        result.flows_from(solver, &right, Filter::default());
        if cyclic {
            source.flows_from(solver, &left, located(return_site));
        }

        let body = Type::Tuple(vec![cap_type(&source), cap_type(&result)]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        assert_eq!(
            scheme.polymorphic.capability_scheme.parameters.len(),
            retained
        );
        let at = NodeId::fresh();
        let instance =
            scheme.instantiate_with_params(solver, 0, &scope, at.into(), &[], Default::default());
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        let vars = cap_variables(&instance.ty);
        vars[0].record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::AffectWorld),
                at: Some(at),
            },
        );
        let pushed_sites = |var: &CapabilityVar| {
            var.pushed(solver)
                .into_iter()
                .filter_map(|entry| match entry {
                    Pushed::Item(item, _) => item.at,
                    _ => None,
                })
                .collect::<BTreeSet<_>>()
        };
        assert_eq!(pushed_sites(&vars[1]), [last_left, last_right].into());
        assert_eq!(pushed_sites(&vars[0]).contains(&return_site), cyclic);
    }

    #[rstest::rstest]
    #[case::before_definition(false)]
    #[case::after_definition(true)]
    fn routing_a_filtered_flow_preserves_the_declared_generators(#[case] defined_first: bool) {
        use crate::ccl::capabilities::{
            Capability, Effect, Filter, LocatedCapability, Requirement,
        };
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let input = CapabilityVar::fresh(solver, 1, &scope);
        let relay = CapabilityVar::fresh(solver, 2, &scope);
        let declared = CapabilityVar::fresh(solver, 2, &scope);
        declared.flows_from(
            solver,
            &relay,
            Filter {
                of_causes: Some(true),
                ..Filter::default()
            },
        );
        if defined_first {
            declared.define_direction(solver, true);
        }
        relay.flows_from(solver, &input, Filter::default());
        if !defined_first {
            declared.define_direction(solver, true);
        }
        let flows = declared.generating_flows(solver);
        assert_eq!(flows.len(), 1);
        assert_eq!(flows[0].source.uid, relay.uid);
        assert!(
            !declared
                .generating_premises(solver)
                .iter()
                .any(|p| matches!(p, CapabilityPremise::InputProxy { .. }))
        );
        for item in [
            Capability::Causes(Effect::AffectWorld),
            Capability::Requires(Requirement::observe_world()),
        ] {
            input.record(solver, LocatedCapability { item, at: None });
        }
        let result: Vec<_> = declared
            .resolved(solver)
            .into_iter()
            .map(|c| c.item)
            .collect();
        assert_eq!(result, vec![Capability::Causes(Effect::AffectWorld)]);
    }

    #[rstest::rstest]
    #[case::route_first(true)]
    #[case::extrude_first(false)]
    fn an_extruded_input_survives_a_shared_propagation_path(#[case] route_first: bool) {
        use crate::ccl::capabilities::{Capability, Effect, Filter, LocatedCapability};
        use crate::ccl::infer::solver::constrain::extrude;
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let input = CapabilityVar::fresh(solver, 1, &scope);
        let target = CapabilityVar::fresh(solver, 2, &scope);
        if route_first {
            target.flows_from(solver, &input, Filter::default());
        }
        let exposed = extrude(solver, &cap_type(&target), false, 1);
        if !route_first {
            target.flows_from(solver, &input, Filter::default());
        }
        let body = Type::Tuple(vec![cap_type(&input), exposed, cap_type(&target)]);
        let vars = cap_variables(&body);
        assert_eq!(input.out_edges(solver)[0].0.uid, vars[1].uid);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        let at = crate::ccl::provenance::NodeId::fresh();
        let instance =
            scheme.instantiate_with_params(solver, 0, &scope, at.into(), &[], Default::default());
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        let vars = cap_variables(&instance.ty);
        let effect = LocatedCapability {
            item: Capability::Causes(Effect::AffectWorld),
            at: None,
        };
        vars[1].record(solver, effect.clone());
        assert!(vars[2].resolved(solver).contains(&effect));
        assert!(vars[0].resolved(solver).is_empty());
        assert!(target.resolved(solver).is_empty());
    }

    #[test]
    fn an_internal_capability_limit_is_reached_from_its_input() {
        use crate::ccl::capabilities::{
            Blame, Capability, CapabilityCheckpoint, Effect, Filter, LocatedCapability, Upper,
            exceeded_uppers,
        };
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let input = CapabilityVar::fresh(solver, 1, &scope);
        let checked = CapabilityVar::fresh(solver, 2, &scope);
        checked.bound_above(
            solver,
            Upper {
                allowed: crate::ccl::capabilities::Capabilities::none(),
                of_causes: true,
                of_requires: false,
                forbidden: Default::default(),
                blame: Blame::Signature(None),
            },
        );
        checked.flows_from(solver, &input, Filter::default());
        let flows = input.generating_flows(solver);
        assert_eq!(flows.len(), 1);
        assert_eq!(flows[0].target.uid, checked.uid);
        assert_eq!(checked.generating_flows(solver).len(), 1);
        let scheme = PolyScheme::poly(0, Type::Tuple(vec![cap_type(&input)])).generalize(solver);
        assert_eq!(scheme.polymorphic.capability_scheme.parameters.len(), 2);
        let checkpoint = CapabilityCheckpoint::of(solver);
        let at = crate::ccl::provenance::NodeId::fresh();
        let instance =
            scheme.instantiate_with_params(solver, 0, &scope, at.into(), &[], Default::default());
        let input = cap_variables(&instance.ty).remove(0);
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        input.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::AffectWorld),
                at: Some(at),
            },
        );
        let errors = exceeded_uppers(solver, checkpoint);
        assert_eq!(errors.len(), 1);
        assert_eq!(
            errors[0].capability.item,
            Capability::Causes(Effect::AffectWorld)
        );
    }

    #[test]
    fn a_parameter_dependent_subset_check_survives_generalization() {
        use crate::ccl::capabilities::{
            Blame, Capabilities, Capability, CapabilityCheckpoint, Effect, Filter,
            LocatedCapability, Upper, exceeded_uppers,
        };
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let actual = CapabilityVar::fresh(solver, 1, &scope);
        let provided = CapabilityVar::fresh(solver, 1, &scope);
        let parameter = CapabilityVar::fresh(solver, 1, &scope);
        let fixed = Capability::Causes(Effect::AffectWorld);
        provided.record(
            solver,
            LocatedCapability {
                item: fixed.clone(),
                at: None,
            },
        );
        provided.flows_from(solver, &parameter, Filter::default());
        parameter.flows_from(
            solver,
            &actual,
            Filter {
                stated: [fixed.clone()].into(),
                ..Default::default()
            },
        );
        actual.bound_above(
            solver,
            Upper {
                allowed: Capabilities::var(Rc::clone(&provided)),
                of_causes: true,
                of_requires: false,
                forbidden: Default::default(),
                blame: Blame::Signature(None),
            },
        );
        // Preserve both positions and their shared parameter when instantiating the type.
        let body = Type::Tuple(vec![
            cap_type(&provided).with_capabilities(Capabilities::split(actual, provided)),
            cap_type(&parameter),
        ]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        let checkpoint = CapabilityCheckpoint::of(solver);
        let at_use = |solver: &mut Solver| {
            let at = crate::ccl::provenance::NodeId::fresh();
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &scope,
                at.into(),
                &[],
                Default::default(),
            );
            assert!(instance.capability_scheme.emit(solver, at).is_empty());
            let Type::Tuple(parts) = instance.ty else {
                panic!()
            };
            let Type::Fun {
                capabilities: ports,
                ..
            } = &parts[0]
            else {
                panic!()
            };
            let Type::Fun {
                capabilities: parameter,
                ..
            } = &parts[1]
            else {
                panic!()
            };
            let (actual, provided) = ports.variable_positions().unwrap();
            let upper = actual.uppers(solver).pop().unwrap();
            assert_eq!(upper.allowed.provided_var().unwrap().uid, provided.uid);
            (
                actual.clone(),
                provided.clone(),
                parameter.provided_var().unwrap().clone(),
            )
        };
        let (actual, provided, parameter) = at_use(solver);
        let (_, other_provided, other_parameter) = at_use(solver);
        let added = Capability::Causes(Effect::RunTransaction);
        actual.record(
            solver,
            LocatedCapability {
                item: added.clone(),
                at: None,
            },
        );
        assert!(provided.resolved(solver).iter().any(|c| c.item == added));
        assert!(parameter.resolved(solver).iter().any(|c| c.item == added));
        assert!(
            !other_provided
                .resolved(solver)
                .iter()
                .any(|c| c.item == added)
        );
        assert!(other_parameter.resolved(solver).is_empty());
        assert!(exceeded_uppers(solver, checkpoint).is_empty());
    }

    #[test]
    fn a_subset_check_is_reached_from_its_allowed_variable() {
        use crate::ccl::capabilities::{
            Blame, Capabilities, Capability, CapabilityCheckpoint, Effect, LocatedCapability,
            Upper, exceeded_uppers,
        };
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let actual = CapabilityVar::fresh(solver, 2, &scope);
        let allowed = CapabilityVar::fresh(solver, 1, &scope);
        actual.bound_above(
            solver,
            Upper {
                allowed: Capabilities::var(Rc::clone(&allowed)),
                of_causes: true,
                of_requires: false,
                forbidden: Default::default(),
                blame: Blame::Signature(None),
            },
        );
        actual.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::RunTransaction),
                at: None,
            },
        );
        let body = Type::Tuple(vec![cap_type(&allowed)]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        assert_eq!(scheme.polymorphic.capability_scheme.parameters.len(), 2);
        let checkpoint = CapabilityCheckpoint::of(solver);
        let at = crate::ccl::provenance::NodeId::fresh();
        let instance =
            scheme.instantiate_with_params(solver, 0, &scope, at.into(), &[], Default::default());
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        assert_eq!(exceeded_uppers(solver, checkpoint).len(), 1);
        let allowed = cap_variables(&instance.ty).remove(0);
        allowed.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::RunTransaction),
                at: None,
            },
        );
        assert!(exceeded_uppers(solver, checkpoint).is_empty());
    }

    #[test]
    fn a_catch_is_a_filter_premise_not_a_resolved_effect_set() {
        use crate::ccl::capabilities::{
            Capability, Catch, Effect, Filter, LocatedCapability, Raised,
        };
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let source = CapabilityVar::fresh(solver, 1, &scope);
        let result = CapabilityVar::fresh(solver, 1, &scope);
        let at = crate::ccl::provenance::NodeId::fresh();
        let caught = Type::Base(BaseType::Int);
        source.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::Raise(Raised::at(at, caught.clone()))),
                at: None,
            },
        );
        result.flows_from(
            solver,
            &source,
            Filter {
                catches: Some(Rc::new(Catch::new(at, vec![caught]))),
                ..Filter::default()
            },
        );
        let scheme = PolyScheme::poly(0, Type::Tuple(vec![cap_type(&source), cap_type(&result)]))
            .generalize(solver);
        let instance =
            scheme.instantiate_with_params(solver, 0, &scope, at.into(), &[], Default::default());
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        let actual = cap_variables(&instance.ty);
        assert!(actual[1].resolved(solver).is_empty());
        actual[0].record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::Raise(Raised::at(
                    crate::ccl::provenance::NodeId::fresh(),
                    Type::Base(BaseType::String),
                ))),
                at: None,
            },
        );
        let remaining: Vec<_> = actual[1].resolved(solver).iter().cloned().collect();
        assert_eq!(remaining.len(), 1);
        assert!(
            matches!(&remaining.first().unwrap().item,Capability::Causes(Effect::Raise(r)) if r.ty==Type::Base(BaseType::String))
        );
    }

    #[test]
    fn conditional_ordering_views_share_only_their_instantiated_proof() {
        use crate::ccl::capabilities::{Capabilities, Capability, LocatedCapability};
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let input = CapabilityVar::fresh(solver, 1, &scope);
        input.set_open_input(solver, true);
        let a = CapabilityVar::fresh(solver, 1, &scope);
        let b = CapabilityVar::fresh(solver, 1, &scope);
        let at = crate::ccl::provenance::NodeId::fresh();
        let r = Requirement::orderable_if_required_by(
            solver,
            Type::UIntRange(3),
            Capabilities::var(Rc::clone(&input)),
            at,
            at,
            None,
            Vec::new(),
        );
        r.record(solver);
        r.ordering().unwrap().decide(solver, true);
        a.record(
            solver,
            LocatedCapability {
                item: Capability::Requires(r.clone()),
                at: None,
            },
        );
        b.record(
            solver,
            LocatedCapability {
                item: Capability::Requires(
                    r.with_ordering(Type::UIntRange(7), Capabilities::var(input)),
                ),
                at: None,
            },
        );
        let scheme =
            PolyScheme::poly(0, Type::Tuple(vec![cap_type(&a), cap_type(&b)])).generalize(solver);
        assert_eq!(scheme.polymorphic.capability_scheme.orderings.len(), 1);
        let at_use = |solver: &mut Solver| {
            let at = crate::ccl::provenance::NodeId::fresh();
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &scope,
                at.into(),
                &[],
                Default::default(),
            );
            assert!(instance.capability_scheme.emit(solver, at).is_empty());
            let actual = cap_variables(&instance.ty);
            let views: Vec<_> = actual
                .iter()
                .map(
                    |v| match &v.own(solver).iter().next().expect("one requirement").item {
                        Capability::Requires(r) => Rc::clone(r.ordering().unwrap()),
                        _ => panic!("ordering requirement"),
                    },
                )
                .collect();
            assert_eq!(views[0].id, views[1].id);
            assert_eq!(views[0].positions, Type::UIntRange(3));
            assert_eq!(views[1].positions, Type::UIntRange(7));
            assert_eq!(views[0].decision(solver), None);
            views[0].id
        };
        assert_ne!(at_use(solver), at_use(solver));
        assert_eq!(r.ordering().unwrap().decision(solver), Some(true));
    }

    #[test]
    fn associated_effects_name_the_trait_premise_not_its_selected_evidence() {
        use crate::ccl::capabilities::{Capability, Effect, LocatedCapability};
        use crate::ccl::infer::solver::traits::{
            ProductReading, Supplier, Trait, TraitDecl, TraitObligation,
        };
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let actual = CapabilityVar::fresh(solver, 1, &scope);
        let selected = CapabilityVar::fresh(solver, 1, &scope);
        let second = CapabilityVar::fresh(solver, 1, &scope);
        let join = CapabilityVar::fresh(solver, 1, &scope);
        let at = crate::ccl::provenance::NodeId::fresh();
        let ty = Type::Infer(InferVar::fresh(solver, 1));
        let effect = TypeParam::declared("E");
        let assoc = effect.id;
        let trait_ = Trait::declared(TraitDecl {
            module: Vec::new(),
            name: "HasEffect".into(),
            span: chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0),
            operands: vec![TypeParam::declared("T")],
            term_params: Vec::new(),
            supplied_by: Supplier::Instances,
            assocs: Vec::new(),
            assoc_bounds: Vec::new(),
            effect_assocs: vec![crate::ccl::capabilities::ClauseParam::whole(effect, true)],
            functions: Vec::new(),
            requires: Vec::new(),
            named: Vec::new(),
            products: ProductReading::None,
            structural_reading: None,
            method: false,
            prelude_shadowed: false,
        });
        let o = TraitObligation::new(
            &Rc::new(InstanceTable::default()),
            trait_,
            Vec::new(),
            at,
            crate::ccl::infer_var::Origin::Node(at),
        );
        o.watch(solver, &ty, 0);

        actual.bind_trait_effect(solver, &o, assoc);
        selected.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::AffectWorld),
                at: None,
            },
        );
        actual.flows_from_trait_evidence(solver, &selected);
        second.bind_trait_effect(solver, &o, assoc);
        join.flows_from(solver, &actual, Default::default());
        join.flows_from(solver, &second, Default::default());
        let scheme = PolyScheme::poly(0, Type::Tuple(vec![cap_type(&join)])).generalize(solver);
        assert_eq!(scheme.polymorphic.requires.len(), 1);
        assert!(scheme.polymorphic.capability_scheme.is_empty());
        let [(member_id, member)] = scheme.polymorphic.requires[0].effect_assoc.as_slice() else {
            panic!("expected one associated effect member");
        };
        assert_eq!(*member_id, assoc);
        let Type::Tuple(parts) = &scheme.polymorphic.body else {
            panic!("expected tuple");
        };
        let Type::Fun { capabilities, .. } = &parts[0] else {
            panic!("expected function");
        };
        let set = capabilities.known_set().unwrap();
        assert_eq!(set.params, BTreeSet::from([member.clone()]));
        assert!(set.causes.is_empty());
        let instance =
            scheme.instantiate_with_params(solver, 0, &scope, at.into(), &[], Default::default());
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        assert!(
            instance.clause_parameters[&member.param.id]
                .resolved(solver)
                .is_empty()
        );
    }

    #[test]
    fn a_dense_order_uses_only_the_generating_chain() {
        let n = 40;
        let premises = (0..n)
            .flat_map(|a| {
                (a + 1..n)
                    .map(move |b| SubtypeRequirement::new(Type::UIntRange(a), Type::UIntRange(b)))
            })
            .collect();
        let basis = subtype_basis(premises);
        assert_eq!(basis.len(), n as usize - 1);
        assert!(basis.iter().all(|r| matches!((&r.lower,&r.upper),
            (Type::UIntRange(a),Type::UIntRange(b)) if a+1 == *b)));
    }

    #[test]
    fn identity_framed_kind_relations_share_the_subtype_basis() {
        let solver = &mut Solver::new();
        let variables: Vec<_> = (0..20).map(|_| InferVar::fresh(solver, 1)).collect();
        for (i, a) in variables.iter().enumerate() {
            for b in &variables[i + 1..] {
                a.fun_kind().record(
                    solver,
                    crate::ccl::FunKind::Var(Rc::clone(b.fun_kind())),
                    false,
                );
                b.fun_kind().record(
                    solver,
                    crate::ccl::FunKind::Var(Rc::clone(a.fun_kind())),
                    true,
                );
            }
        }
        let n = variables.len();
        let body = Type::Tuple(variables.into_iter().map(Type::Infer).collect());
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        assert_eq!(scheme.polymorphic.function_kinds.parameters.len(), n);
        assert_eq!(scheme.polymorphic.function_kinds.bounds.len(), n - 1);
    }

    #[rstest::rstest]
    #[case::plain(KindPin::Plain)]
    #[case::compute(KindPin::Compute)]
    #[case::open(KindPin::Unpinned)]
    fn a_kind_edge_has_a_frame_only_if_it_can_carry_ranges(#[case] pin: KindPin) {
        use crate::ccl::ty::FunKind;
        let solver = &mut Solver::new();
        let index = Name::fresh("index");
        let uint = Type::Base(BaseType::UInt);
        solver.binder_domains.insert(index.clone(), uint.clone());
        let scope = Telescope::empty().extended(index.clone());
        let owner = FunKindVar::fresh(solver, 1, &scope);
        let other = FunKindVar::fresh(solver, 1, &scope);
        match pin {
            KindPin::Plain => owner.record(solver, FunKind::Data(None), true),
            KindPin::Compute => owner.record(solver, FunKind::Compute, true),
            KindPin::Unpinned => {}
            _ => unreachable!(),
        }
        owner.record(solver, FunKind::Var(Rc::clone(&other)), false);
        let payload = Type::Infer(InferVar::fresh(solver, 1));
        owner.record_under(
            solver,
            FunKind::Var(Rc::clone(&other)),
            false,
            Subst::discharge(
                &index,
                crate::ccl::Expr::lit(crate::ccl::Lit::int(1)).with_ty(payload),
            ),
        );
        let body = Type::Tuple(
            [owner, other]
                .into_iter()
                .map(|kind| {
                    Type::fun_binding(
                        crate::ccl::FunBinder::None,
                        uint.clone(),
                        uint.clone(),
                        FunKind::Var(kind),
                    )
                })
                .collect(),
        );
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        let poly = &scheme.polymorphic;
        let Type::Tuple(parts) = &poly.body else {
            panic!("the signature is a pair")
        };
        assert_eq!(parts.len(), 2);
        let kinds = &poly.function_kinds;
        if pin == KindPin::Unpinned {
            assert!(
                parts
                    .iter()
                    .all(|p| matches!(p.fun_kind(), Some(FunKind::Var(_))))
            );
            assert_eq!(kinds.parameters.len(), 2);
            assert_eq!(kinds.bounds.len(), 2);
            assert_eq!(kinds.bounds.iter().filter(|b| !b.frame.is_id()).count(), 1);
            assert_eq!(poly.params.len(), 1);
        } else {
            assert!(kinds.is_empty());
            assert!(poly.params.is_empty());
            let expected = if pin == KindPin::Plain {
                FunKind::Data(None)
            } else {
                FunKind::Compute
            };
            for part in parts {
                assert_eq!(part.fun_kind(), Some(&expected));
            }
        }
    }

    #[rstest::rstest]
    #[case::fixed(true)]
    #[case::unresolved(false)]
    fn a_kind_class_keeps_agreement_across_private_relations(#[case] fixed: bool) {
        use crate::ccl::ty::FunKind;
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let index = Name::fresh("index");
        let uint = Type::Base(BaseType::UInt);
        solver.binder_domains.insert(index.clone(), uint.clone());
        let inner = scope.clone().extended(index);
        let input = FunKindVar::fresh(solver, 1, &scope);
        let first = FunKindVar::fresh(solver, 1, &inner);
        let second = FunKindVar::fresh(solver, 1, &inner);
        let output = FunKindVar::fresh(solver, 1, &scope);
        if fixed {
            input.record(solver, FunKind::Data(None), true);
        }
        input.record(solver, FunKind::Var(Rc::clone(&first)), false);
        second.record(solver, FunKind::Var(first), false);
        output.record(solver, FunKind::Var(second), true);
        let function = |kind| {
            Type::fun_binding(
                crate::ccl::FunBinder::None,
                uint.clone(),
                uint.clone(),
                FunKind::Var(kind),
            )
        };
        let scheme = PolyScheme::poly(0, Type::Tuple(vec![function(input), function(output)]))
            .generalize(solver);
        let kinds = &scheme.polymorphic.function_kinds;
        if fixed {
            assert!(kinds.is_empty());
        } else {
            // Until the pin is known, the inner scope can still carry
            // ranges. Check agreement through it after instantiation.
            assert!(!kinds.is_empty());
        }

        let site = crate::ccl::provenance::NodeId::fresh().into();
        let instance =
            scheme.instantiate_with_params(solver, 1, &scope, site, &[], Default::default());
        instance.function_kinds.emit(solver);
        let Type::Tuple(parts) = instance.ty else {
            panic!("the instantiated signature is a tuple");
        };
        if fixed {
            assert_eq!(parts[0].fun_kind(), Some(&FunKind::Data(None)));
            assert_eq!(parts[1].fun_kind(), Some(&FunKind::Data(None)));
            return;
        }
        let (Some(FunKind::Var(input)), Some(FunKind::Var(output))) =
            (parts[0].fun_kind(), parts[1].fun_kind())
        else {
            panic!("both functions have instantiated kinds");
        };
        assert!(input.same_component(solver, output));
        assert_eq!(input.resolved_in(solver), KindPin::Unpinned);
        input.record(solver, FunKind::Data(None), true);
        assert_eq!(input.resolved_in(solver), KindPin::Plain);
        assert_eq!(output.resolved_in(solver), KindPin::Plain);
    }

    #[rstest::rstest]
    #[case::private(false)]
    #[case::independent(true)]
    fn a_bound_supplies_a_private_kind_and_its_views(#[case] independent: bool) {
        use crate::ccl::ty::{FunKind, PolyParam, TypeKind};

        let source = TypeParam::declared("Source");
        let result = TypeParam::declared("Result");
        let scope = Telescope::empty();
        let make_kind =
            |owner| FunKindVar::quantified(1, scope.clone(), KindPin::Unpinned, Vec::new(), owner);
        let source_kind = make_kind(None);
        let result_kind = make_kind(None);
        let view = make_kind(Some(Rc::clone(&result_kind)));
        let binding = |p: &TypeParam, kind: &Rc<FunKindVar>| TypeParameterBinding {
            parameter: p.id,
            kind: Rc::clone(kind),
            witness_scopes: Vec::new(),
        };
        let lower = |owner: &Rc<FunKindVar>, other| FunctionKindBound {
            owner: Rc::clone(owner),
            other,
            lower: true,
            frame: Subst::id(),
            reciprocal_at: None,
        };
        let body = Type::fun_binding(
            crate::ccl::FunBinder::None,
            Type::Param(Rc::clone(&source)),
            Type::Param(Rc::clone(&result)),
            FunKind::Compute,
        );
        let mut scheme = PolyScheme::poly(0, body);
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        for p in [&source, &result] {
            poly.params.push(PolyParam {
                param: Rc::clone(p),
                kind: TypeKind::Type,
                bound_at: None,
                lower: Vec::new(),
                upper: Vec::new(),
            });
        }
        poly.subtypes.push(SubtypeRequirement::new(
            Type::Param(Rc::clone(&source)),
            Type::Param(Rc::clone(&result)),
        ));
        poly.function_kinds = FunctionKindScheme {
            parameters: vec![
                Rc::clone(&source_kind),
                Rc::clone(&result_kind),
                Rc::clone(&view),
            ],
            bindings: vec![
                binding(&source, &source_kind),
                binding(&result, &result_kind),
            ],
            bounds: vec![
                lower(&view, FunKind::Var(Rc::clone(&source_kind))),
                lower(&result_kind, FunKind::Var(Rc::clone(&view))),
            ],
            ..Default::default()
        };
        if independent {
            poly.function_kinds
                .bounds
                .push(lower(&view, FunKind::Compute));
        }
        project_bounds(
            &mut Solver::new(),
            &scope,
            &HashSet::from([result.id]),
            &HashSet::new(),
            &HashMap::new(),
            poly,
        );
        assert_eq!(poly.params.len(), if independent { 2 } else { 1 });
        assert_eq!(
            poly.function_kinds.parameters.len(),
            if independent { 3 } else { 1 }
        );
        let expected = if independent { result } else { source };
        assert_eq!(poly.body.codomain(), Some(Type::Param(expected)));
    }

    #[test]
    fn a_kind_frame_keeps_the_domains_its_binders_depend_on() {
        use crate::ccl::TypedExpr;
        use crate::ccl::ty::{FamilyApp, FunKind};

        let int = Type::Base(BaseType::Int);
        let base = Name::fresh("base");
        let dependent = Name::fresh("dependent");
        let unused = Name::fresh("unused");
        let family = TypeParam::opened_family("F", 1, None, None, vec![int.clone()]);
        let domain = Type::FamilyApp(FamilyApp::new(
            family,
            vec![HeldTerm::new(
                TypedExpr::var(base.clone()).with_ty(int.clone()),
            )],
        ));
        let telescope = Telescope::empty()
            .extended(base.clone())
            .extended(dependent.clone());
        let kind = FunKindVar::quantified(1, telescope, KindPin::Unpinned, Vec::new(), None);
        let mut scheme = FunctionKindScheme {
            term_binders: vec![
                (base.clone(), int.clone()),
                (unused, int),
                (dependent.clone(), domain),
            ],
            bounds: vec![FunctionKindBound {
                owner: kind,
                other: FunKind::Compute,
                lower: true,
                frame: Subst::rename(Name::fresh("old"), &dependent),
                reciprocal_at: None,
            }],
            ..Default::default()
        };
        retain_kind_frame_binders(&mut scheme);
        assert!(
            scheme
                .term_binders
                .iter()
                .map(|(name, _)| name)
                .eq([&base, &dependent])
        );
        scheme.bounds.clear();
        retain_kind_frame_binders(&mut scheme);
        assert!(scheme.term_binders.is_empty());
    }

    #[rstest::rstest]
    #[case::unused(false, false)]
    #[case::read_by_a_range(true, false)]
    #[case::read_by_a_retained_mapping(false, true)]
    fn a_kind_frame_drops_only_unread_definitions(#[case] reads: bool, #[case] mapped: bool) {
        use crate::ccl::{Builtin, Expr, Lit, ty::FunKind};

        let value = Type::Base(BaseType::Int);
        let local = Name::fresh("local");
        let outer = Telescope::empty();
        let inner = outer.extended(local.clone());
        let quantified =
            |scope| FunKindVar::quantified(1, scope, KindPin::Unpinned, Vec::new(), None);
        let source = quantified(if reads { inner.clone() } else { outer.clone() });
        let bridge = quantified(inner);
        let target = quantified(outer);
        let definition = Expr::apply(
            Expr::lit(Lit::int(1)).with_ty(value.clone()),
            Expr::builtin(Builtin::Id).with_ty(Type::fun(value.clone(), value.clone())),
        )
        .with_ty(value);
        let mut frame = Subst::let_exit(&local, HeldTerm::new(definition));
        if mapped {
            frame = frame.extended_rename(Name::fresh("alias"), local);
        }
        assert!(frame.has_lets());
        let bound = |owner: &Rc<FunKindVar>, source: &Rc<FunKindVar>, frame| FunctionKindBound {
            owner: Rc::clone(owner),
            other: FunKind::Var(Rc::clone(source)),
            lower: true,
            frame,
            reciprocal_at: None,
        };
        let mut scheme = FunctionKindScheme {
            bounds: vec![
                bound(&bridge, &source, Subst::id()),
                bound(&target, &bridge, frame.clone()),
            ],
            parameters: vec![Rc::clone(&source), bridge, target],
            ..Default::default()
        };
        let observed = HashSet::from([source.uid]);
        let keep = reads || mapped;
        assert_eq!(trim_unread_kind_definitions(&mut scheme, &observed), !keep);
        assert_eq!(
            scheme.bounds[1].frame,
            if keep { frame } else { Subst::id() }
        );
        assert!(!trim_unread_kind_definitions(&mut scheme, &observed));
    }

    #[test]
    fn private_kind_components_preserve_boundary_relations() {
        use crate::ccl::ty::FunKind;
        let scope = Telescope::empty();
        let kind = |pin, owner| FunKindVar::quantified(1, scope.clone(), pin, Vec::new(), owner);
        let a = kind(KindPin::Unpinned, None);
        let b = kind(KindPin::Unpinned, None);
        let bridge = kind(KindPin::Unpinned, None);
        let leaf = kind(KindPin::Unpinned, None);
        let tip = kind(KindPin::Unpinned, None);
        let pinned = kind(KindPin::Data, None);
        let isolated = kind(KindPin::Plain, None);
        let conflict = kind(KindPin::Conflict, None);
        let owner = kind(KindPin::Unpinned, None);
        let view = kind(KindPin::Unpinned, Some(Rc::clone(&owner)));
        let shared = kind(KindPin::Unpinned, Some(Rc::clone(&a)));
        let parameters = vec![
            a.clone(),
            b.clone(),
            bridge.clone(),
            leaf.clone(),
            tip.clone(),
            pinned.clone(),
            isolated.clone(),
            conflict.clone(),
            owner.clone(),
            view.clone(),
            shared.clone(),
        ];
        let bound = |owner: &Rc<FunKindVar>, other: &Rc<FunKindVar>| FunctionKindBound {
            owner: Rc::clone(owner),
            other: FunKind::Var(Rc::clone(other)),
            lower: true,
            frame: Subst::id(),
            reciprocal_at: None,
        };
        let mut kinds = FunctionKindScheme {
            parameters,
            bounds: vec![
                bound(&a, &bridge),
                bound(&b, &bridge),
                bound(&a, &leaf),
                bound(&leaf, &tip),
                bound(&b, &pinned),
                bound(&b, &owner),
                bound(&b, &shared),
            ],
            ..Default::default()
        };
        let observed = HashSet::from([a.uid, b.uid, view.uid]);
        let removed = discard_unobserved_kind_components(
            &mut kinds,
            &observed,
            &HashMap::new(),
            &HashMap::new(),
            &HashSet::new(),
            |_| true,
        );
        assert_eq!(removed, HashSet::from([leaf.uid, tip.uid, isolated.uid]));
        let retained: HashSet<_> = kinds.parameters.iter().map(|k| k.uid).collect();
        assert!(retained.contains(&conflict.uid));
        assert!(retained.contains(&owner.uid));
        assert!(retained.contains(&bridge.uid));
        assert!(retained.contains(&pinned.uid));
        assert!(retained.contains(&shared.uid));
    }

    #[rstest::rstest]
    #[case::common_upper(true, false, false, true)]
    #[case::separate_pin_classes(false, false, false, false)]
    #[case::outward_range(true, true, false, false)]
    #[case::shared_owner(true, false, true, false)]
    fn a_private_upper_kind_can_leave_when_the_boundary_already_agrees(
        #[case] connected: bool,
        #[case] outward: bool,
        #[case] shared_owner: bool,
        #[case] removed: bool,
    ) {
        use crate::ccl::{Lit, ty::FunKind};
        let scope = Telescope::empty();
        let make =
            |owner| FunKindVar::quantified(1, scope.clone(), KindPin::Unpinned, Vec::new(), owner);
        let a = make(None);
        let b = make(None);
        let upper = make(shared_owner.then(|| Rc::clone(&a)));
        let edge = |lower: &Rc<FunKindVar>, upper: &Rc<FunKindVar>, frame| FunctionKindBound {
            owner: Rc::clone(upper),
            other: FunKind::Var(Rc::clone(lower)),
            lower: true,
            frame,
            reciprocal_at: None,
        };
        let frame = Subst::discharge(
            Name::fresh("index"),
            crate::ccl::Expr::lit(Lit::int(1)).with_ty(Type::Base(BaseType::Int)),
        );
        let mut kinds = FunctionKindScheme {
            parameters: vec![Rc::clone(&a), Rc::clone(&b), Rc::clone(&upper)],
            bounds: vec![edge(&a, &upper, Subst::id()), edge(&b, &upper, frame)],
            ..Default::default()
        };
        if connected {
            kinds.bounds.push(edge(&a, &b, Subst::id()));
        }
        if outward {
            kinds.bounds.push(edge(&upper, &a, Subst::id()));
        }
        let discarded = discard_unobserved_kind_components(
            &mut kinds,
            &HashSet::from([a.uid, b.uid]),
            &HashMap::new(),
            &HashMap::new(),
            &HashSet::new(),
            |_| true,
        );
        assert_eq!(discarded.contains(&upper.uid), removed);
        assert_eq!(kinds.parameters.len(), if removed { 2 } else { 3 });
    }

    #[rstest::rstest]
    #[case::private_upper(true)]
    #[case::private_lower(false)]
    fn only_a_private_upper_can_forget_an_anchors_index(#[case] inward: bool) {
        use crate::ccl::ty::FunKind;

        let indexed = Telescope::empty().extended(Name::fresh("i"));
        let kind = |scope| FunKindVar::quantified(1, scope, KindPin::Unpinned, vec![], None);
        let anchor = kind(indexed.clone());
        let alias = kind(indexed);
        let common = kind(Telescope::empty());
        let bound = |other| FunctionKindBound {
            owner: Rc::clone(&common),
            other: FunKind::Var(other),
            lower: inward,
            frame: Subst::id(),
            reciprocal_at: None,
        };
        let mut kinds = FunctionKindScheme {
            parameters: vec![Rc::clone(&alias), Rc::clone(&anchor), Rc::clone(&common)],
            bounds: vec![bound(Rc::clone(&alias)), bound(Rc::clone(&anchor))],
            ..Default::default()
        };
        let removed = discard_unobserved_kind_components(
            &mut kinds,
            &HashSet::new(),
            &HashMap::new(),
            &HashMap::from([(alias.uid, vec![anchor.uid])]),
            &HashSet::new(),
            |_| true,
        );
        assert_eq!(removed.contains(&alias.uid), inward);
        assert_eq!(removed.contains(&common.uid), inward);
        assert!(!removed.contains(&anchor.uid));
    }

    #[rstest::rstest]
    #[case::sole_anchor(false, None, false, true)]
    #[case::additional_boundary(true, None, false, false)]
    #[case::renamed_anchor(false, Some(false), false, false)]
    #[case::renamed_private_index(false, Some(true), false, true)]
    #[case::unavailable_telescope(false, None, true, false)]
    fn a_kind_component_can_take_only_its_required_anchor(
        #[case] additional_boundary: bool,
        #[case] rename_private_index: Option<bool>,
        #[case] unavailable_telescope: bool,
        #[case] projected: bool,
    ) {
        use crate::ccl::ty::FunKind;

        let enclosing = Name::fresh("enclosing");
        let local = Name::fresh("local");
        let outer = Telescope::empty().extended(enclosing.clone());
        let inner = if unavailable_telescope {
            Telescope::empty().extended(local.clone())
        } else {
            outer.extended(local.clone())
        };
        let kind = |scope| FunKindVar::quantified(1, scope, KindPin::Unpinned, Vec::new(), None);
        let anchor = kind(outer.clone());
        let other = kind(outer);
        let source = kind(inner.clone());
        let relay = kind(inner);
        let bound = |source: &Rc<FunKindVar>, target: &Rc<FunKindVar>, frame| FunctionKindBound {
            owner: Rc::clone(target),
            other: FunKind::Var(Rc::clone(source)),
            lower: true,
            frame,
            reciprocal_at: None,
        };
        let frame = match rename_private_index {
            None => Subst::id(),
            Some(false) => Subst::id().extended_rename(enclosing, local),
            Some(true) => Subst::id().extended_rename(local, enclosing),
        };
        let mut kinds = FunctionKindScheme {
            parameters: vec![
                Rc::clone(&anchor),
                Rc::clone(&other),
                Rc::clone(&source),
                Rc::clone(&relay),
            ],
            bounds: vec![
                bound(&source, &relay, Subst::id()),
                bound(&relay, &anchor, frame),
            ],
            ..Default::default()
        };
        if additional_boundary {
            kinds.bounds.push(bound(&relay, &other, Subst::id()));
        }
        let removed = discard_unobserved_kind_components(
            &mut kinds,
            &HashSet::from([other.uid]),
            &HashMap::new(),
            &HashMap::from([(source.uid, vec![anchor.uid])]),
            &HashSet::new(),
            |_| true,
        );
        assert_eq!(removed.contains(&source.uid), projected);
        assert_eq!(removed.contains(&relay.uid), projected);
        assert!(!removed.contains(&anchor.uid));
    }

    #[rstest::rstest]
    #[case::lower_bound_before_lowering(true, true)]
    #[case::lower_bound_after_lowering(false, true)]
    #[case::upper_bound_before_lowering(true, false)]
    #[case::upper_bound_after_lowering(false, false)]
    fn an_empty_kind_in_a_scheme_transports_ranges_when_its_consumer_is_lowered(
        #[case] arrives_before: bool,
        #[case] lower: bool,
    ) {
        use crate::ccl::ty::{FunKind, TypeKind, Witness};

        let scope = Telescope::empty();
        let solver = &mut Solver::new();
        let producer = FunKindVar::fresh(solver, 2, &scope);
        let consumer = FunKindVar::fresh(solver, 2, &scope);
        let proxy = FunKindVar::proxy(solver, 2, &consumer);
        producer.record(solver, FunKind::Var(Rc::clone(&proxy)), !lower);
        consumer.record(solver, FunKind::Var(proxy), true);
        let function = |kind| {
            Type::fun_binding(
                crate::ccl::FunBinder::None,
                Type::Base(BaseType::UInt),
                Type::Base(BaseType::UInt),
                FunKind::Var(kind),
            )
        };
        let body = Type::Tuple(vec![function(producer), function(consumer)]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);

        let solver = &mut Solver::new();
        let instance = scheme.instantiate_with_params(
            solver,
            2,
            &scope,
            crate::ccl::provenance::NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        instance.function_kinds.emit(solver);
        let Type::Tuple(parts) = instance.ty else {
            panic!("expected both instantiated functions");
        };
        let (Some(FunKind::Var(producer)), Some(FunKind::Var(consumer))) =
            (parts[0].fun_kind(), parts[1].fun_kind())
        else {
            panic!("expected both instantiated fun kinds");
        };
        let expected = TypeKind::Enumerated(vec![Type::UIntRange(3)]);
        let supply_range = |solver: &mut Solver| {
            let sum = FunKind::Data(Some(Rc::new(vec![Witness::mint(expected.clone())])));
            producer.record(solver, sum, lower);
        };
        if arrives_before {
            supply_range(solver);
        }
        super::super::constrain::lower_levels(solver, &parts[1], 1);
        assert_eq!(producer.level(solver), 2);
        assert_eq!(consumer.level(solver), 1);
        if !arrives_before {
            supply_range(solver);
        }
        let check_range = |solver: &mut Solver| {
            assert_eq!(consumer.resolved_in(solver), KindPin::Sum(1));
            assert_eq!(
                super::super::kind_range::fold(
                    solver,
                    consumer,
                    0,
                    &Subst::id(),
                    |_, range, _| range.clone(),
                    |_, _, _, _| panic!("the producer supplies the only witness range"),
                ),
                Some(expected.clone()),
            );
        };
        check_range(solver);

        super::super::constrain::lower_levels(solver, &parts[0], 1);
        super::super::constrain::lower_levels(solver, &parts[1], 0);
        check_range(solver);
    }

    #[test]
    fn a_kind_path_in_the_other_direction_cannot_deliver_a_lower_range() {
        use crate::ccl::ty::{FunKind, TypeKind, Witness};

        let scope = Telescope::empty();
        let solver = &mut Solver::new();
        let middle = FunKindVar::fresh(solver, 2, &scope);
        let producer = FunKindVar::fresh(solver, 2, &scope);
        let consumer = FunKindVar::proxy(solver, 2, &producer);
        // The lower edges already reach the consumer for agreement and level lowering.
        middle.record(solver, FunKind::Var(Rc::clone(&consumer)), true);
        producer.record(solver, FunKind::Var(Rc::clone(&middle)), true);
        producer.record(solver, FunKind::Var(Rc::clone(&consumer)), false);
        let body = Type::Tuple(
            [producer, middle, consumer]
                .into_iter()
                .map(|kind| {
                    Type::fun_binding(
                        crate::ccl::FunBinder::None,
                        Type::Base(BaseType::UInt),
                        Type::Base(BaseType::UInt),
                        FunKind::Var(kind),
                    )
                })
                .collect(),
        );
        let scheme = PolyScheme::poly(0, body).generalize(solver);

        let solver = &mut Solver::new();
        let instance = scheme.instantiate_with_params(
            solver,
            2,
            &scope,
            crate::ccl::provenance::NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        instance.function_kinds.emit(solver);
        let Type::Tuple(parts) = instance.ty else {
            panic!("expected the three instantiated functions");
        };
        let (Some(FunKind::Var(producer)), Some(FunKind::Var(consumer))) =
            (parts[0].fun_kind(), parts[2].fun_kind())
        else {
            panic!("expected instantiated function kinds");
        };
        super::super::constrain::lower_levels(solver, &parts[2], 1);
        assert_eq!(producer.level(solver), 2);
        assert_eq!(consumer.level(solver), 1);
        let expected = TypeKind::Enumerated(vec![Type::UIntRange(3)]);
        let sum = FunKind::Data(Some(Rc::new(vec![Witness::mint(expected.clone())])));
        producer.record(solver, sum, true);
        assert_eq!(consumer.resolved_in(solver), KindPin::Sum(1));
        assert_eq!(
            super::super::kind_range::fold(
                solver,
                consumer,
                0,
                &Subst::id(),
                |_, range, _| range.clone(),
                |_, _, _, _| panic!("the producer supplies one range"),
            ),
            Some(expected),
        );
    }

    #[rstest::rstest]
    #[case::source_supplies_the_same_kind_bounds(false, false, true)]
    #[case::bound_reads_the_argument_differently(true, false, false)]
    #[case::original_kind_is_observed(false, true, false)]
    fn an_alias_can_use_the_kinds_bounds_only_when_the_source_supplies_them(
        #[case] different_frame: bool,
        #[case] observed: bool,
        #[case] can_replace: bool,
    ) {
        use crate::ccl::ty::FunKind;

        let index = Name::fresh("index");
        let scope = Telescope::empty().extended(index.clone());
        let kind = |binders_of| {
            FunKindVar::quantified(1, scope.clone(), KindPin::Unpinned, Vec::new(), binders_of)
        };
        let original = kind(None);
        let source = kind(Some(Rc::clone(&original)));
        let upper = kind(None);
        let bind = |name, kind| TypeParameterBinding {
            parameter: TypeParam::declared(name).id,
            kind,
            witness_scopes: Vec::new(),
        };
        let bindings = vec![
            bind("Original", Rc::clone(&original)),
            bind("Source", Rc::clone(&source)),
        ];
        let provided = Name::fresh("at");
        let frame = |to: &Name| Subst::rename(&index, to);
        let same = frame(&provided);
        let stronger = if different_frame {
            frame(&Name::fresh("elsewhere"))
        } else {
            same.clone()
        };
        let bound = |owner, frame| FunctionKindBound {
            owner,
            other: FunKind::Var(Rc::clone(&upper)),
            lower: false,
            frame,
            reciprocal_at: None,
        };
        let kinds = FunctionKindScheme {
            parameters: vec![Rc::clone(&original), Rc::clone(&source), Rc::clone(&upper)],
            bindings,
            bounds: vec![bound(Rc::clone(&original), stronger), bound(source, same)],
            ..Default::default()
        };
        let observed = observed.then_some(original.uid).into_iter().collect();
        assert_eq!(
            kind_bounds_follow_from(&kinds, &kinds.bindings[0], &kinds.bindings[1], &observed),
            can_replace,
        );
    }

    #[test]
    fn reciprocal_kind_bounds_replay_in_original_order() {
        use crate::ccl::ty::FunKind;
        let scope = Telescope::empty();
        let kind = || FunKindVar::quantified(1, scope.clone(), KindPin::Unpinned, Vec::new(), None);
        let (a, b, c) = (kind(), kind(), kind());
        let bound =
            |owner: &Rc<FunKindVar>, other: &Rc<FunKindVar>, lower, frame| FunctionKindBound {
                owner: Rc::clone(owner),
                other: FunKind::Var(Rc::clone(other)),
                lower,
                frame,
                reciprocal_at: None,
            };
        let framed = Subst::rename(Name::fresh("index"), Name::fresh("other_index"));
        let original = vec![
            bound(&a, &b, false, Subst::id()),
            bound(&c, &b, true, Subst::id()),
            bound(&a, &c, false, framed.clone()),
            bound(&b, &a, true, Subst::id()),
            bound(&b, &c, false, Subst::id()),
            bound(&c, &a, true, framed),
        ];
        let mut kinds = FunctionKindScheme {
            parameters: vec![a, b, c],
            bounds: original.clone(),
            ..Default::default()
        };
        kinds.compact_reciprocal_bounds();
        assert_eq!(kinds.bounds.len(), 4);
        kinds.expand_reciprocal_bounds();
        assert_eq!(kinds.bounds, original);
    }

    #[rstest::rstest]
    #[case::identity(false)]
    #[case::typed_frame(true)]
    fn a_subtype_kind_bound_keeps_its_replay_position(#[case] framed: bool) {
        use crate::ccl::ty::FunKind;
        let scope = Telescope::empty();
        let kind = || FunKindVar::quantified(1, scope.clone(), KindPin::Unpinned, Vec::new(), None);
        let (a, b, c) = (kind(), kind(), kind());
        let (first, second) = (TypeParam::declared("A"), TypeParam::declared("B"));
        let bound = |owner: &Rc<FunKindVar>, other: &Rc<FunKindVar>, lower| FunctionKindBound {
            owner: Rc::clone(owner),
            other: FunKind::Var(Rc::clone(other)),
            lower,
            frame: Subst::id(),
            reciprocal_at: None,
        };
        let mut original = vec![
            bound(&a, &b, false),
            bound(&c, &b, true),
            bound(&b, &a, true),
            bound(&b, &c, false),
        ];
        let mut poly = PolyScheme::mono(Type::Base(BaseType::Int))
            .polymorphic
            .as_ref()
            .clone();
        let mut premise = SubtypeRequirement::new(
            Type::Param(Rc::clone(&first)),
            Type::Param(Rc::clone(&second)),
        );
        if framed {
            let index = Name::fresh("index");
            let frame = Subst::discharge(
                &index,
                crate::ccl::Expr::lit(crate::ccl::Lit::int(1)).with_ty(Type::UIntRange(3)),
            );
            original[2].frame = frame.clone();
            premise.context = Some(Box::new(SubtypeContext {
                lexical: Vec::new(),
                binders: Vec::new(),
                lower: frame,
                upper: Subst::id(),
                guard: None,
            }));
        }
        poly.subtypes.push(premise);
        let kinds = &mut poly.function_kinds;
        kinds.parameters = vec![Rc::clone(&a), Rc::clone(&b), c];
        kinds.bindings = [(first.id, a), (second.id, b)]
            .into_iter()
            .map(|(parameter, kind)| TypeParameterBinding {
                parameter,
                kind,
                witness_scopes: Vec::new(),
            })
            .collect();
        kinds.bounds = original.clone();
        poly.compact_kind_bounds();
        assert_eq!(poly.function_kinds.bounds.len(), 1 + usize::from(framed));
        assert_eq!(
            poly.function_kinds.subtype_bounds.len(),
            2 - usize::from(framed)
        );
        assert_eq!(
            poly.kind_bounds()
                .map(std::borrow::Cow::into_owned)
                .collect::<Vec<_>>(),
            original
        );

        let mut mapped = poly.map_types(|ty| match ty {
            Type::Param(p) if p.id == first.id => Type::Base(BaseType::Int),
            _ => ty.clone(),
        });
        assert!(mapped.function_kinds.subtype_bounds.is_empty());
        mapped.function_kinds.expand_reciprocal_bounds();
        assert_eq!(mapped.function_kinds.bounds, original);
    }

    #[test]
    fn kind_premise_identity_includes_typed_frames_and_witness_ranges() {
        use crate::ccl::expr::Duplicate;
        use crate::ccl::ty::{FunKind, KindPin, TypeKind, Witness, cmp_type_for_term};
        let k = FunKindVar::quantified(1, Telescope::empty(), KindPin::Unpinned, Vec::new(), None);
        let witness = Witness::mint(TypeKind::Enumerated(vec![Type::UIntRange(3)]));
        let x = Name::fresh("x");
        let expr = crate::ccl::Expr::var(Name::fresh("y"));
        let candidate = FunctionKindBound {
            owner: Rc::clone(&k),
            other: FunKind::Data(Some(Rc::new(vec![witness.clone()]))),
            lower: true,
            frame: Subst::discharge(&x, expr.clone_preserving_ids().with_ty(Type::UIntRange(3))),
            reciprocal_at: None,
        };
        let mut scheme =
            Rc::unwrap_or_clone(PolyScheme::poly(0, Type::Base(BaseType::UInt)).polymorphic);
        scheme.function_kinds.parameters.push(Rc::clone(&k));
        scheme.function_kinds.bounds.push(candidate.clone());
        let original = Type::Poly(Rc::new(scheme.clone()));
        scheme.function_kinds.bounds[0].frame =
            Subst::discharge(&x, expr.with_ty(Type::UIntRange(7)));
        let new_frame = Type::Poly(Rc::new(scheme.clone()));
        assert_ne!(original, new_frame);
        assert!(!cmp_type_for_term(&original, &new_frame).is_eq());
        scheme.function_kinds.bounds[0] = candidate;
        scheme.function_kinds.bounds[0].other = FunKind::Data(Some(Rc::new(vec![
            witness.map_types(|_| Type::UIntRange(7)),
        ])));
        let new_range = Type::Poly(Rc::new(scheme));
        assert_ne!(original, new_range);
        assert!(!cmp_type_for_term(&original, &new_range).is_eq());
    }

    use crate::ccl::capabilities::Effect;

    #[rstest::rstest]
    #[case::round_trip(false, false)]
    #[case::internal_bound(true, false)]
    #[case::scoped_place(false, true)]
    fn independent_callback_clauses_round_trip_with_their_shared_result(
        #[case] internal_bound: bool,
        #[case] scoped_place: bool,
    ) {
        use crate::ccl::capabilities::{
            Blame, Capabilities, Capability, CapabilityRef, Filter, Upper,
        };

        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let result = CapabilityVar::fresh(solver, 1, &scope);
        let int = Type::Base(BaseType::Int);
        let mut input_scope = scope.clone();
        if scoped_place {
            let place = Name::fresh("place");
            let history = Type::history_keyed(
                solver,
                Name::fresh("position"),
                int.clone(),
                int.clone(),
                crate::ccl::ty::HistoryKind::Overwrite,
            );
            solver.binder_domains.insert(place.clone(), history);
            input_scope = input_scope.extended(place);
        }
        let callbacks: Vec<_> = (0..2)
            .map(|_| {
                let accepted = CapabilityVar::fresh(solver, 1, &input_scope);
                accepted.set_open_input(solver, true);
                accepted.bound_above(
                    solver,
                    Upper {
                        allowed: Capabilities::none(),
                        of_causes: false,
                        of_requires: true,
                        forbidden: Default::default(),
                        blame: Blame::Signature(None),
                    },
                );
                let provided = CapabilityVar::fresh(solver, 1, &input_scope);
                provided.flows_from(
                    solver,
                    &accepted,
                    Filter {
                        of_causes: Some(true),
                        ..Default::default()
                    },
                );
                provided.define_direction(solver, false);
                result.flows_from(solver, &provided, Filter::default());
                Type::fun(int.clone(), int.clone())
                    .with_capabilities(Capabilities::split(accepted, provided))
            })
            .collect();
        if internal_bound {
            let checked = CapabilityVar::fresh(solver, 1, &scope);
            checked.flows_from(solver, &result, Filter::default());
            checked.bound_above(
                solver,
                Upper {
                    allowed: Capabilities::none(),
                    of_causes: true,
                    of_requires: false,
                    forbidden: Default::default(),
                    blame: Blame::Signature(None),
                },
            );
        }
        let body = Type::fun_binding(
            crate::ccl::FunBinder::Parameters(vec![None; callbacks.len()]),
            Type::Tuple(callbacks),
            int,
            crate::ccl::ty::FunKind::Compute,
        )
        .with_capabilities(Capabilities::var(result));
        let inferred = PolyScheme::poly(0, body).generalize(solver).polymorphic;
        if scoped_place {
            assert!(inferred.params.is_empty());
            assert!(!inferred.capability_scheme.is_empty());
            return;
        }
        if internal_bound {
            assert!(inferred.params.is_empty());
            assert!(inferred.capability_scheme.premises.iter().any(|p| matches!(
                p, CapabilityPremise::Within { upper, .. } if upper.of_causes
            )));
            return;
        }
        assert!(inferred.capability_scheme.is_empty());

        let written = crate::ccl::chl_print::chl_type(&Type::Poly(Rc::clone(&inferred)));
        assert_eq!(
            written,
            "forall (E <: Effect, E1 <: Effect) ((Int => Int causes E), \
             (Int => Int causes E1)) => Int causes E, E1"
        );
        let Type::Poly(parsed) = crate::ccl::lower::test_helpers::lower_type(&written) else {
            panic!("expected a polymorphic annotation");
        };
        assert_eq!(inferred.params.len(), 2);
        assert_eq!(parsed.params.len(), inferred.params.len());
        let renames: HashMap<_, _> = parsed
            .params
            .iter()
            .zip(&inferred.params)
            .map(|(parsed, inferred)| (parsed.param.id, Rc::clone(&inferred.param)))
            .collect();
        fn rebind(ty: &mut Type, renames: &HashMap<TypeParamId, Rc<TypeParam>>) {
            if let Type::Fun { capabilities, .. } = ty {
                let clause = capabilities.clause().unwrap();
                *capabilities =
                    Capabilities::from_clause(crate::ccl::capabilities::CapabilityClause {
                        set: clause.set.map_items(|item| match item {
                            CapabilityRef::Param(p) => {
                                Capability::Param(crate::ccl::capabilities::ClauseParam {
                                    param: Rc::clone(&renames[&p.param.id]),
                                    ..p.clone()
                                })
                            }
                            item => item.owned(),
                        }),
                        ..clause.clone()
                    });
            }
            ty.walk_children_mut(|child| rebind(child, renames));
        }
        let mut parsed = parsed.as_ref().clone();
        for p in &mut parsed.params {
            p.param = Rc::clone(&renames[&p.param.id]);
        }
        rebind(&mut parsed.body, &renames);
        assert_eq!(&parsed, inferred.as_ref());
    }

    #[rstest::rstest]
    #[case::collection(false, None)]
    #[case::compute(true, None)]
    #[case::effect(true, Some(Effect::AffectWorld))]
    fn inferred_type_round_trips_through_a_written_annotation(
        #[case] computes: bool,
        #[case] effect: Option<Effect>,
    ) {
        use crate::ccl::capabilities::{Capabilities, CapabilitySet};

        fn rebind(ty: &mut Type, from: TypeParamId, to: &Rc<TypeParam>) {
            match ty {
                Type::Param(p) if p.id == from => *p = Rc::clone(to),
                _ => ty.walk_children_mut(|child| rebind(child, from, to)),
            }
        }

        let solver = &mut Solver::new();
        let element = Type::Infer(InferVar::fresh(solver, 1));
        let function = if computes {
            Type::fun(element.clone(), element).with_capabilities(Capabilities::known(
                CapabilitySet {
                    causes: effect.into_iter().collect(),
                    ..Default::default()
                },
            ))
        } else {
            Type::full_map_of(solver, element.clone(), element)
        };
        let scheme = PolyScheme::poly(0, function).generalize(solver);
        let inferred = scheme.polymorphic;
        assert!(inferred.function_kinds.is_empty());
        let [original] = inferred.params.as_slice() else {
            panic!("the function has one type parameter");
        };

        let written = crate::ccl::chl_print::chl_type(&Type::Poly(Rc::clone(&inferred)));
        let Type::Poly(parsed) = crate::ccl::lower::test_helpers::lower_type(&written) else {
            panic!("the function prints as a polymorphic annotation");
        };
        let [parameter] = parsed.params.as_slice() else {
            panic!("the annotation declares one type parameter");
        };
        let mut parsed = parsed.map_types(|ty| {
            let mut ty = ty.clone();
            rebind(&mut ty, parameter.param.id, &original.param);
            ty
        });
        parsed.params[0].param = Rc::clone(&original.param);
        assert!(crate::ccl::ty::alpha_eq(&parsed.body, &inferred.body));
        parsed.body = inferred.body.clone();
        assert_eq!(&parsed, inferred.as_ref());
    }

    #[test]
    fn two_parameters_that_share_a_kind_keep_that_kind() {
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let kind = FunKindVar::fresh(solver, 1, &scope);
        let left = Type::Infer(InferVar::fresh_over(solver, 1, &scope, Rc::clone(&kind)));
        let right = Type::Infer(InferVar::fresh_over(solver, 1, &scope, kind));
        let scheme = PolyScheme::poly(0, Type::fun(left, right)).generalize(solver);
        let kinds = &scheme.polymorphic.function_kinds;
        let [declaration] = kinds.parameters.as_slice() else {
            panic!("the shared kind has one declaration");
        };
        assert_eq!(kinds.bindings.len(), 2);
        assert!(
            kinds
                .bindings
                .iter()
                .all(|b| Rc::ptr_eq(&b.kind, declaration))
        );
    }

    #[test]
    fn a_type_parameters_kind_is_a_fresh_declared_parameter() {
        use crate::ccl::ty::{FunKind, KindPin};
        let solver = &mut Solver::new();
        let original = InferVar::fresh(solver, 1);
        original.fun_kind().stamp_data(solver);
        let scheme = PolyScheme::poly(0, Type::Infer(Rc::clone(&original))).generalize(solver);
        let [formal] = scheme.polymorphic.function_kinds.parameters.as_slice() else {
            panic!("one kind parameter")
        };
        assert!(formal.home().is_none());
        assert_ne!(formal.uid, original.fun_kind().uid);
        assert_eq!(formal.quantified_pin(), KindPin::Data);
        let at_use = |solver: &mut Solver| {
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &Telescope::empty(),
                crate::ccl::provenance::NodeId::fresh().into(),
                &[],
                Default::default(),
            );
            instance.function_kinds.emit(solver);
            let Type::Infer(v) = instance.ty else {
                panic!("type parameter")
            };
            Rc::clone(v.fun_kind())
        };
        let a = at_use(solver);
        let b = at_use(solver);
        assert_ne!(a.uid, b.uid);
        assert_eq!(a.resolved_in(solver), KindPin::Data);
        a.record(solver, FunKind::Data(None), true);
        assert_eq!(a.resolved_in(solver), KindPin::Plain);
        assert_eq!(b.resolved_in(solver), KindPin::Data);
        assert_eq!(original.fun_kind().resolved_in(solver), KindPin::Data);
    }

    #[test]
    fn a_generalized_type_parameter_declares_its_witness_scope() {
        use crate::ccl::infer_var::WitnessScope;
        let solver = &mut Solver::new();
        let var = InferVar::fresh(solver, 1);
        let k = FunKindVar::fresh(solver, 1, &Telescope::empty());
        let original = k.binder_id_at(solver, 0);
        var.place_under(solver, WitnessScope::Kind(Rc::clone(&k)));
        let scheme = PolyScheme::poly(0, Type::Infer(var)).generalize(solver);
        let at_use = |solver: &mut Solver| {
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &Telescope::empty(),
                crate::ccl::provenance::NodeId::fresh().into(),
                &[],
                Default::default(),
            );
            let Type::Infer(v) = instance.ty else {
                panic!("parameter");
            };
            let [WitnessScope::Kind(scope)] = v.witness_scopes(solver) else {
                panic!("one witness scope");
            };
            let scope = Rc::clone(scope);
            let name = scope.binder_id_at(solver, 0);
            assert!(v.may_name_witness(solver, &name));
            assert!(!v.may_name_witness(solver, &original));
            name
        };
        assert_ne!(at_use(solver), at_use(solver));
    }

    #[rstest::rstest]
    #[case::input(false, false)]
    #[case::output(true, false)]
    #[case::independent_demand(false, true)]
    fn a_polar_parameter_can_use_a_capture_only_with_its_kind(
        #[case] output: bool,
        #[case] independent: bool,
    ) {
        use crate::ccl::FunKind;
        let solver = &mut Solver::new();
        let capture = Type::Infer(InferVar::fresh(solver, 0));
        let variable = InferVar::fresh(solver, 1);
        let local = Type::Infer(Rc::clone(&variable));
        let (domain, result) = if output {
            (capture.clone(), local)
        } else {
            (local, capture.clone())
        };
        constrain_subtype(solver, &domain, &result, &mut ConstrainCache::new()).unwrap();
        if independent {
            let other = FunKindVar::fresh(solver, 0, &Telescope::empty());
            variable
                .fun_kind()
                .record(solver, FunKind::Var(other), false);
        }
        let scheme = PolyScheme::poly(0, Type::fun(domain, result)).generalize(solver);
        let poly = scheme.polymorphic;
        if independent {
            assert!(!poly.function_kinds.bounds.is_empty(), "{poly:?}");
        } else {
            assert_eq!(poly.body, Type::fun(capture.clone(), capture));
            assert!(poly.params.is_empty());
            assert!(poly.function_kinds.is_empty());
            assert!(poly.subtypes.is_empty());
        }
    }

    #[rstest::rstest]
    #[case::relay(false)]
    #[case::independent_input(true)]
    fn a_capture_accounts_only_for_views_with_no_other_input(#[case] independent: bool) {
        use crate::ccl::FunKind;
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let capture = FunKindVar::fresh(solver, 0, &scope);
        let mut kinds = FunctionKindScheme::default();
        let [outer, inner] = std::array::from_fn(|_| {
            let original = FunKindVar::fresh(solver, 1, &scope);
            let view = FunKindVar::proxy(solver, 0, &original);
            original.record(solver, FunKind::Var(view.clone()), false);
            kinds.parameters.push(FunKindVar::quantified(
                1,
                scope.clone(),
                KindPin::Unpinned,
                vec![],
                Some(view.clone()),
            ));
            view
        });
        capture.record(solver, FunKind::Var(outer.clone()), true);
        outer.record(solver, FunKind::Var(inner.clone()), true);
        if independent {
            let other = FunKindVar::fresh(solver, 0, &scope);
            inner.record(solver, FunKind::Var(other), true);
        }
        let mut known = HashSet::from([capture.uid]);
        include_capture_views(solver, &kinds, &mut known);
        for view in [outer, inner] {
            assert_eq!(known.contains(&view.uid), !independent);
        }
    }

    #[test]
    fn a_scheme_shares_the_witness_scope_of_a_captured_proxy() {
        use crate::ccl::infer_var::WitnessScope;
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let owner = FunKindVar::fresh(solver, 1, &scope);
        let first = owner.binder_id_at(solver, 0);
        let proxy = FunKindVar::proxy(solver, 0, &owner);
        let captured = InferVar::fresh(solver, 0);
        captured.place_under(solver, WitnessScope::Kind(proxy));
        let local = InferVar::fresh(solver, 1);
        local.place_under(solver, WitnessScope::Kind(Rc::clone(&owner)));
        let body = Type::Tuple(vec![Type::Infer(local), Type::Infer(captured)]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        let second = owner.binder_id_at(solver, 1);

        let at_use = |solver: &mut Solver| {
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &scope,
                crate::ccl::provenance::NodeId::fresh().into(),
                &[],
                Default::default(),
            );
            let Type::Tuple(parts) = instance.ty else {
                panic!("a pair of types");
            };
            let Type::Infer(local) = &parts[0] else {
                panic!("an instantiated type parameter");
            };
            let [WitnessScope::Kind(kind)] = local.witness_scopes(solver) else {
                panic!("one witness scope");
            };
            let kind = Rc::clone(kind);
            assert_eq!(kind.binder_id_at(solver, 0), first);
            assert_eq!(kind.binder_id_at(solver, 1), second);
            kind
        };
        assert_ne!(at_use(solver).uid, at_use(solver).uid);
    }

    #[test]
    fn a_membership_becomes_a_premise_not_a_copied_bound() {
        let solver = &mut Solver::new();
        let var = InferVar::fresh(solver, 1);
        let kind = crate::ccl::ty::TypeKind::UIntRanges;
        var.bounds_mut(solver).type_kinds.push(kind.clone());
        let scheme = PolyScheme::poly(0, Type::Infer(var)).generalize(solver);
        assert_eq!(scheme.polymorphic.memberships.len(), 1);
        let instance = scheme.instantiate_with_params(
            solver,
            0,
            &Telescope::empty(),
            crate::ccl::provenance::NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        let [membership] = instance.memberships.as_slice() else {
            panic!("one membership")
        };
        let Type::Infer(v) = &instance.ty else {
            panic!("inference variable")
        };
        assert!(v.bounds(solver).type_kinds.is_empty());
        super::super::constrain::constrain_membership(
            solver,
            &membership.ty,
            &membership.kind,
            &mut ConstrainCache::new(),
            &super::super::constrain::SkipSmtScope,
        )
        .unwrap();
        assert_eq!(v.bounds(solver).type_kinds, [kind]);
    }

    #[test]
    fn a_scoped_subtype_premise_declares_one_scope_for_both_endpoints() {
        let solver = &mut Solver::new();
        let k = Name::fresh("index");
        let domain = Type::UIntRange(3);
        let scope = Telescope::empty().extended(k.clone());
        solver.binder_domains.insert(k.clone(), domain.clone());
        let v = Type::Infer(InferVar::fresh_in(solver, 1, &scope));
        let int = Type::Base(BaseType::Int);
        constrain_subtype(solver, &int, &v, &mut ConstrainCache::new()).unwrap();
        let family = Type::family(solver, vec![(k.clone(), domain.clone())], v.clone());
        let compact = PolyScheme::poly(0, family.clone()).generalize(solver);
        assert!(compact.polymorphic.params.is_empty());
        assert!(compact.polymorphic.subtypes.is_empty());
        let Type::Family { body, .. } = &compact.polymorphic.body else {
            panic!("the function of the index remains a family");
        };
        assert_eq!(**body, int);

        let repeated = Type::family(
            solver,
            vec![(k.clone(), domain.clone())],
            Type::Tuple(vec![v.clone(), v]),
        );
        let compact = PolyScheme::poly(0, repeated).generalize(solver);
        assert!(compact.polymorphic.params.is_empty());
        assert!(compact.polymorphic.subtypes.is_empty());
        let Type::Family { body, .. } = &compact.polymorphic.body else {
            panic!("the type family remains");
        };
        assert_eq!(**body, Type::Tuple(vec![int.clone(), int]));

        let scheme = PolyScheme::poly(0, Type::fun(family.clone(), family)).generalize(solver);
        assert!(scheme.polymorphic.params.is_empty());
        assert!(scheme.polymorphic.subtypes.is_empty());

        // A bounded range can widen. The family occurs in both positions,
        // so the pointwise premise has to retain its scope.
        let v = Type::Infer(InferVar::fresh_in(solver, 1, &scope));
        let range = Type::UIntRange(2);
        constrain_subtype(solver, &range, &v, &mut ConstrainCache::new()).unwrap();
        let family = Type::family(solver, vec![(k.clone(), domain.clone())], v);
        let scheme = PolyScheme::poly(0, Type::fun(family.clone(), family)).generalize(solver);
        let [param] = scheme.polymorphic.params.as_slice() else {
            panic!("one family parameter")
        };
        assert_eq!(
            param.kind.family_domains(),
            Some(std::slice::from_ref(&domain))
        );
        let [premise] = scheme.polymorphic.subtypes.as_slice() else {
            panic!("one premise")
        };
        let comparison = premise.context.as_ref().expect("pointwise relation");
        assert_eq!(comparison.binders, [(k, domain)]);
        assert!(comparison.lower.is_id() && comparison.upper.is_id());
        assert_eq!(premise.lower, range);
        assert!(matches!(premise.upper, Type::FamilyApp(_)));
    }

    #[test]
    fn subtype_premises_replay_distinct_witness_discharges() {
        use crate::ccl::infer::solver::constrain::{SkipSmtScope, constrain_subtype_premise};
        use crate::ccl::ty::{TypeKind, Witness};

        let solver = &mut Solver::new();
        let v = InferVar::fresh(solver, 1);
        let candidates = [Type::UIntRange(3), Type::UIntRange(7)];
        let witness = *Witness::mint(TypeKind::Enumerated(candidates.to_vec())).id();
        for candidate in &candidates {
            v.bounds_mut(solver).lower_mut().push(Bound {
                origin: None,
                self_subst: Subst::id(),
                ty: Type::WitnessRef(witness),
                ty_subst: Subst::discharge_witness(&witness, candidate),
                rendered: Default::default(),
            });
        }

        let scheme = PolyScheme::poly(0, Type::Infer(v)).generalize(solver);
        assert_eq!(scheme.polymorphic.subtypes.len(), 2);
        let instance = scheme.instantiate_with_params(
            solver,
            0,
            &Telescope::empty(),
            crate::ccl::provenance::NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        for premise in &instance.bounds {
            constrain_subtype_premise(solver, premise, &mut ConstrainCache::new(), &SkipSmtScope)
                .unwrap();
        }
        let Type::Infer(actual) = &instance.ty else {
            panic!("the caller gets an inference variable");
        };
        let bounds = actual.bounds(solver);
        for candidate in &candidates {
            assert!(bounds.lower().iter().any(|bound| &bound.ty == candidate));
        }
    }

    #[test]
    fn mutual_subtyping_identifies_observable_parameters() {
        let solver = &mut Solver::new();
        let a = InferVar::fresh(solver, 1);
        let b = InferVar::fresh(solver, 1);
        edge(solver, &a, &b);
        edge(solver, &b, &a);
        let ty = Type::fun(Type::Infer(a), Type::Infer(b));
        let scheme = PolyScheme::poly(0, ty).generalize(solver);
        assert_eq!(scheme.polymorphic.params.len(), 1);
        assert!(scheme.polymorphic.subtypes.is_empty());
        let Type::Fun {
            domain, codomain, ..
        } = &scheme.polymorphic.body
        else {
            panic!("function")
        };
        assert_eq!(domain, codomain);
    }

    #[test]
    fn mutual_subtyping_identifies_parameters_generalized_at_one_boundary() {
        let solver = &mut Solver::new();
        let inner = InferVar::fresh(solver, 2);
        let outer = InferVar::fresh(solver, 1);
        // Cross-level edges live on the deeper variable.
        let bounds = inner.bounds_mut(solver);
        bounds
            .lower_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&outer))));
        bounds
            .upper_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&outer))));
        let ty = Type::fun(
            Type::Infer(Rc::clone(&outer)),
            Type::Infer(Rc::clone(&inner)),
        );
        let reduction = Reduction::of(solver, 0, [&ty]);
        assert_eq!(reduction.representative(&inner).uid, outer.uid);
        assert!(Reduction::of(solver, 1, [&ty]).is_empty());

        let poly = PolyScheme::poly(0, ty).generalize(solver).polymorphic;
        assert_eq!(poly.params.len(), 1);
        assert!(poly.subtypes.is_empty());
        let Type::Fun {
            domain, codomain, ..
        } = &poly.body
        else {
            panic!("expected a function")
        };
        assert_eq!(domain, codomain);
    }

    #[test]
    fn equal_trait_premises_share_their_proof_reference() {
        use crate::ccl::expr::CallObligation;
        use crate::ccl::infer::solver::traits::{StdTrait, TraitObligation};
        use crate::ccl::{BinOpKind, CompareKind, Expr, Refinement};
        let solver = &mut Solver::new();
        let v = Type::Infer(InferVar::fresh(solver, 1));
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let trait_ = instances.std_trait(StdTrait::Equatable);
        let bool_ty = Type::Base(BaseType::Bool);
        let mut make = |name: &str| {
            let mut call = Expr::binop(
                Expr::var(Name::raw(name)).with_ty(v.clone()),
                BinOpKind::Compare(CompareKind::Equals),
                Expr::var(Name::raw("y")).with_ty(v.clone()),
            )
            .with_ty(bool_ty.clone());
            let node = call.node_id();
            let obligation = TraitObligation::new(
                &instances,
                trait_.clone(),
                Vec::new(),
                node,
                crate::ccl::infer_var::Origin::Node(node),
            );
            obligation.watch(solver, &v, 0);
            obligation.watch(solver, &v, 1);
            *call.node.call_obligation_mut().unwrap() = CallObligation::placed(obligation);
            Type::refined_one(bool_ty.clone(), Refinement::born(HeldTerm::new(call)))
        };
        let body = Type::Tuple(vec![make("a"), make("b")]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        assert_eq!(scheme.polymorphic.requires.len(), 1);
        let Type::Tuple(parts) = &scheme.polymorphic.body else {
            panic!("tuple")
        };
        for part in parts {
            let [refinement] = part.refinements() else {
                panic!("predicate")
            };
            assert!(matches!(
                refinement.predicate.node.call_obligation(),
                Some(CallObligation::Premise(0))
            ));
        }
    }

    #[rstest::rstest]
    #[case::both_directions(true)]
    #[case::one_direction(false)]
    fn equal_kind_views_share_a_declaration(#[case] reverse: bool) {
        use crate::ccl::ty::FunKind;

        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let owner = FunKindVar::fresh(solver, 1, &scope);
        owner.stamp_data(solver);
        let proxy = FunKindVar::proxy(solver, 1, &owner);
        owner.record_under(solver, FunKind::Var(Rc::clone(&proxy)), true, Subst::id());
        proxy.record_under(solver, FunKind::Var(Rc::clone(&owner)), false, Subst::id());
        if reverse {
            owner.record_under(solver, FunKind::Var(Rc::clone(&proxy)), false, Subst::id());
            proxy.record_under(solver, FunKind::Var(Rc::clone(&owner)), true, Subst::id());
        }
        let function = |kind| Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Var(kind),
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        let ty = Type::Tuple(vec![function(owner), function(proxy)]);
        let scheme = PolyScheme::poly(0, ty).generalize(solver).polymorphic;
        assert_eq!(
            scheme.function_kinds.parameters.len(),
            if reverse { 1 } else { 2 }
        );
    }

    #[rstest::rstest]
    #[case::shared_kind(true)]
    #[case::related_kinds(false)]
    fn an_internal_chain_is_eliminated_before_instantiation(#[case] shared_kind: bool) {
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let kind = FunKindVar::fresh(solver, 1, &scope);
        let vars: Vec<_> = (0..40)
            .map(|_| {
                if shared_kind {
                    InferVar::fresh_over(solver, 1, &scope, Rc::clone(&kind))
                } else {
                    InferVar::fresh(solver, 1)
                }
            })
            .collect();
        for pair in vars.windows(2) {
            edge(solver, &pair[0], &pair[1]);
        }
        let a = &vars[0];
        let b = vars.last().unwrap();
        let ty = Type::fun(Type::Infer(Rc::clone(a)), Type::Infer(Rc::clone(b)));
        let reduction = Reduction::of(solver, 0, [&ty]);
        assert_eq!(reduction.representatives.len(), vars.len() - 2);
        assert!(reduction.bounds.values().all(|b| b.lower().len() <= 1
            && b.upper().len() <= 1
            && b.incoming_variables().len() <= 1));
        let scheme = PolyScheme::poly(0, ty).generalize(solver);
        assert_eq!(scheme.polymorphic.params.len(), 1);
        assert!(scheme.polymorphic.subtypes.is_empty());
        assert!(scheme.polymorphic.function_kinds.is_empty());
        let at_use = |solver: &mut Solver| {
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &scope,
                crate::ccl::provenance::NodeId::fresh().into(),
                &[],
                Default::default(),
            );
            for relation in &instance.bounds {
                constrain_subtype(
                    solver,
                    &relation.lower,
                    &relation.upper,
                    &mut ConstrainCache::new(),
                )
                .unwrap();
            }
            instance.ty
        };
        let before = solver.infer_vars().len();
        let Type::Fun {
            domain, codomain, ..
        } = at_use(solver)
        else {
            panic!("function")
        };
        assert_eq!(solver.infer_vars().len() - before, 1);
        let int = Type::Base(BaseType::Int);
        let text = Type::Base(BaseType::String);
        let constrain = |solver: &mut Solver, lhs, rhs| {
            constrain_subtype(solver, lhs, rhs, &mut ConstrainCache::new())
        };
        constrain(solver, &int, &domain).unwrap();
        constrain(solver, &codomain, &int).unwrap();
        assert!(constrain(solver, &codomain, &text).is_err());
        let Type::Fun {
            domain, codomain, ..
        } = at_use(solver)
        else {
            panic!("another function")
        };
        constrain(solver, &text, &domain).unwrap();
        constrain(solver, &codomain, &text).unwrap();
    }

    #[test]
    fn observations_keep_variables_and_scoped_edges_keep_their_substitutions() {
        let solver = &mut Solver::new();
        let from = Name::fresh("from");
        let to = Name::fresh("to");
        let scope = Telescope::empty().extended(from.clone());
        let a = InferVar::fresh_in(solver, 1, &scope);
        let b = InferVar::fresh_in(solver, 1, &scope);
        let c = InferVar::fresh_in(solver, 1, &Telescope::empty().extended(to.clone()));
        edge(solver, &a, &b);
        let observed = Type::Tuple(
            [&a, &b, &c]
                .into_iter()
                .map(|v| Type::Infer(Rc::clone(v)))
                .collect(),
        );
        assert!(Reduction::of(solver, 0, [&observed]).is_empty());
        // The plain lower witnesses b. Its scoped upper is a relation on that
        // witness, not an observation of b outside its incident subtype bounds.
        let scoped = Bound::edge(
            solver,
            Subst::rename(&from, &to),
            Type::Infer(Rc::clone(&c)),
            Subst::id(),
        );
        b.bounds_mut(solver).upper_mut().push(scoped);
        let roots = Type::Tuple(vec![Type::Infer(Rc::clone(&a)), Type::Infer(Rc::clone(&c))]);
        let reduction = Reduction::of(solver, 0, [&roots]);
        assert_eq!(reduction.representative(&b).uid, a.uid);
        assert!(reduction.bounds(&a).unwrap().upper().iter().any(|b| {
            b.variable().is_some_and(|v| v.uid == c.uid) && b.self_subst.renamed(&from) == Some(&to)
        }));
    }
    #[rstest::rstest]
    #[case::settled(true)]
    #[case::open(false)]
    fn equality_sees_through_a_respelling_only_when_it_is_identity(#[case] plain: bool) {
        use crate::ccl::ty::FunKind;

        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let kind = FunKindVar::fresh(solver, 1, &scope);
        if plain {
            kind.record(solver, FunKind::Data(None), true);
        }
        let left = InferVar::fresh_in(solver, 1, &scope);
        let right = InferVar::fresh_in(solver, 1, &scope);
        left.bounds_mut(solver)
            .upper_mut()
            .push(Bound::suspended_on(&right, Subst::onto(&kind)));
        right
            .bounds_mut(solver)
            .upper_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&left))));
        let result = Reduction::of(
            solver,
            0,
            [
                Type::Infer(Rc::clone(&left)),
                Type::Infer(Rc::clone(&right)),
            ]
            .iter(),
        );
        assert_eq!(
            result.representative(&left).uid == result.representative(&right).uid,
            plain
        );
    }

    #[test]
    fn an_internal_variable_can_take_a_witness_in_an_outer_scope() {
        let solver = &mut Solver::new();
        let outer = Telescope::empty();
        let inner = outer.extended(Name::fresh("local"));
        let kind = FunKindVar::fresh(solver, 1, &outer);
        let a = InferVar::fresh_over(solver, 1, &outer, Rc::clone(&kind));
        let b = InferVar::fresh_over(solver, 1, &inner, Rc::clone(&kind));
        let c = InferVar::fresh_over(solver, 1, &outer, kind);
        let lower = Bound::conc(Type::Infer(Rc::clone(&a)));
        b.bounds_mut(solver).lower_mut().push(lower);
        let upper = Bound::conc(Type::Infer(Rc::clone(&c)));
        b.bounds_mut(solver).upper_mut().push(upper);
        let output = Bound::conc(Type::Infer(Rc::clone(&b)));
        c.bounds_mut(solver).lower_mut().push(output);
        let roots = Type::fun(Type::Infer(Rc::clone(&a)), Type::Infer(Rc::clone(&c)));
        let reduction = Reduction::of(solver, 0, [&roots]);
        assert_eq!(reduction.representative(&b).uid, a.uid);
        assert!(
            reduction
                .bounds(&c)
                .unwrap()
                .lower()
                .iter()
                .any(|bound| { bound.variable().is_some_and(|v| v.uid == a.uid) })
        );
    }

    #[test]
    fn a_family_index_type_can_observe_a_suspension() {
        use crate::ccl::{Expr, Lit};

        let solver = &mut Solver::new();
        let outside = Telescope::empty();
        let local = Name::fresh("local");
        let index = Name::fresh("index");
        let kind = FunKindVar::fresh(solver, 1, &outside);
        let source = InferVar::fresh_over(solver, 1, &outside, Rc::clone(&kind));
        let internal = InferVar::fresh_over(solver, 1, &outside.extended(local.clone()), kind);
        let family = InferVar::fresh_in(solver, 1, &outside.extended(index.clone()));
        edge(solver, &source, &internal);

        let int = Type::Base(BaseType::Int);
        let discharge = Subst::discharge(&local, Expr::lit(Lit::int(0)).with_ty(int.clone()));
        let suspended = discharge.apply_type_in(solver, &Type::Infer(Rc::clone(&internal)));
        assert_eq!(internal.suspensions(solver).len(), 1);

        let roots = Type::Tuple(vec![Type::Infer(source), Type::Infer(family)]);
        solver.binder_domains.insert(index.clone(), int);
        assert!(Reduction::of(solver, 0, [&roots]).contains(&internal));

        solver.binder_domains.insert(index, suspended);
        assert!(!Reduction::of(solver, 0, [&roots]).contains(&internal));
    }

    #[rstest::rstest]
    #[case::unused(false, false)]
    #[case::read_by_a_refinement(true, false)]
    #[case::read_by_an_index_domain(false, true)]
    fn a_transparent_let_indexes_a_family_only_when_read(
        #[case] read_by_refinement: bool,
        #[case] read_by_index: bool,
    ) {
        use crate::ccl::{Expr, Lit, Refinement};

        let solver = &mut Solver::new();
        let local = Name::fresh("local");
        let scope = Telescope::empty();
        let inside = scope.extended(local.clone());
        let family = InferVar::fresh_in(solver, 1, &inside);
        // At cutoff 1 only the family is captured. The result still carries the exit.
        let result = InferVar::fresh_in(solver, 2, &scope);
        let boolean = Type::Base(BaseType::Bool);
        solver.binder_domains.insert(local.clone(), boolean.clone());
        let initializer = Expr::var(Name::fresh("initialize"))
            .with_ty(Type::fun(boolean.clone(), boolean.clone()));
        let value = HeldTerm::new(
            Expr::apply(
                Expr::lit(Lit::Bool(true)).with_ty(boolean.clone()),
                initializer,
            )
            .with_ty(boolean.clone()),
        );
        let exit = Subst::let_exit(&local, value);
        assert!(exit.has_lets());
        let bound = Bound::with_subst(solver, Type::Infer(Rc::clone(&family)), exit);
        result.bounds_mut(solver).lower_mut().push(bound);
        let mut roots = vec![Type::Infer(family), Type::Infer(result)];
        let predicate = HeldTerm::new(Expr::var(local.clone()).with_ty(boolean.clone()));
        let refined = Type::refined_one(boolean, Refinement::born(predicate));
        if read_by_refinement {
            roots.push(refined.clone());
        }
        if read_by_index {
            let index = Name::fresh("index");
            solver.binder_domains.insert(index.clone(), refined);
            let through_index = InferVar::fresh_in(solver, 1, &inside.extended(index));
            roots.push(Type::Infer(through_index));
        }
        let scheme = PolyScheme::poly(0, Type::Tuple(roots));
        // When the same exit comes from outside the definition, it can be
        // omitted under the same condition. A captured variable in that
        // scope can still read the definition through a later bound.
        let instances = crate::ccl::lower::std_instances();
        let poly = &scheme.polymorphic;
        let retains_exit = |solver: &Solver, cutoff| {
            let inventory = Inventory::for_scheme(solver, cutoff, &inside, poly, &[], &instances);
            assert!(inventory.let_exits.contains(&local));
            let projected = inventory.project_indices(
                solver,
                cutoff,
                (&inside, &HashMap::new()),
                poly,
                &[],
                &instances,
            );
            !projected.omitted_indices.contains(&local)
        };
        assert_eq!(retains_exit(solver, 0), read_by_refinement || read_by_index);
        assert!(retains_exit(solver, 1));

        let scheme = scheme.generalize(solver);
        let indexed = scheme
            .polymorphic
            .params
            .iter()
            .any(|parameter| parameter.param.index_names().contains(&local));
        assert_eq!(indexed, read_by_refinement || read_by_index);
    }

    #[test]
    fn a_family_at_an_argument_can_witness_an_internal_variable() {
        use crate::ccl::{Expr, Lit};

        let solver = &mut Solver::new();
        let outside = Telescope::empty();
        let x = Name::fresh("x");
        let inside = outside.extended(x.clone());
        let kind = FunKindVar::fresh(solver, 1, &outside);
        let family = InferVar::fresh_over(solver, 1, &inside, kind.clone());
        let private = InferVar::fresh_over(solver, 1, &outside, kind.clone());
        let result = InferVar::fresh_over(solver, 1, &outside, kind);
        let int = Type::Base(BaseType::Int);
        solver.binder_domains.insert(x.clone(), int.clone());
        let argument = Subst::discharge(&x, Expr::lit(Lit::int(7)).with_ty(int.clone()));
        let lower = Bound::with_subst(solver, Type::Infer(family.clone()), argument.clone());
        private.bounds_mut(solver).lower_mut().push(lower);
        result
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Infer(private.clone())));
        let roots = Type::Tuple(vec![
            Type::pi_in(solver, x, int, Type::Infer(family.clone())),
            Type::Infer(result.clone()),
        ]);
        let reduction = Reduction::of(solver, 0, [&roots]);
        let witness = &reduction.representatives[&private.uid];
        assert_eq!(witness.variable.uid, family.uid);
        assert_eq!(witness.into, argument);
        let bounds = reduction.bounds(&result).unwrap();
        assert!(bounds.lower().iter().any(|bound| {
            bound.variable().is_some_and(|v| v.uid == family.uid) && bound.ty_subst == argument
        }));
        let poly = PolyScheme::poly(0, roots).generalize(solver).polymorphic;
        assert_eq!(poly.params.len(), 2);
        assert_eq!(poly.subtypes.len(), 1);
    }

    #[rstest::rstest]
    #[case::same_argument(7, true)]
    #[case::different_argument(8, false)]
    fn an_instantiated_bound_can_prove_an_internal_variables_witness(
        #[case] other_key: i64,
        #[case] eliminates: bool,
    ) {
        use crate::ccl::{Expr, Lit};

        let solver = &mut Solver::new();
        let key = Name::fresh("key");
        let outside = Telescope::empty();
        let inside = outside.extended(key.clone());
        let int = Type::Base(BaseType::Int);
        solver.binder_domains.insert(key.clone(), int.clone());
        let kind = FunKindVar::fresh(solver, 1, &outside);
        let family = InferVar::fresh_over(solver, 1, &inside, Rc::clone(&kind));
        let below = InferVar::fresh_over(solver, 1, &inside, Rc::clone(&kind));
        let witness = InferVar::fresh_over(solver, 1, &outside, Rc::clone(&kind));
        let relay = InferVar::fresh_over(solver, 1, &outside, Rc::clone(&kind));
        let output = InferVar::fresh_over(solver, 1, &outside, kind);
        let argument = |n| Subst::discharge(&key, Expr::lit(Lit::int(n)).with_ty(int.clone()));

        below
            .bounds_mut(solver)
            .upper_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&family))));
        let instance =
            Bound::with_subst(solver, Type::Infer(Rc::clone(&family)), argument(other_key));
        witness.bounds_mut(solver).lower_mut().push(instance);
        let lower = Bound::with_subst(solver, Type::Infer(Rc::clone(&below)), argument(7));
        relay
            .bounds_mut(solver)
            .lower_mut()
            .extend([lower, Bound::conc(Type::Infer(Rc::clone(&witness)))]);
        output
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&relay))));
        let functions = Type::Tuple(vec![Type::Infer(below), Type::Infer(family)]);
        let roots = Type::Tuple(vec![
            Type::pi_in(solver, key, int, functions),
            Type::Infer(Rc::clone(&witness)),
            Type::Infer(output),
        ]);
        let reduction = Reduction::of(solver, 0, [&roots]);
        assert_eq!(
            reduction.representative(&relay).uid == witness.uid,
            eliminates
        );
    }

    #[test]
    fn a_structural_bound_can_follow_a_variable_witness_through_a_key() {
        use crate::ccl::{Expr, Lit};

        let solver = &mut Solver::new();
        let key = Name::fresh("key");
        let outside = Telescope::empty();
        let inside = outside.extended(key.clone());
        let int = Type::Base(BaseType::Int);
        solver.binder_domains.insert(key.clone(), int.clone());
        let kind = FunKindVar::fresh(solver, 1, &outside);
        let family = InferVar::fresh_over(solver, 1, &inside, Rc::clone(&kind));
        let lookup = InferVar::fresh_over(solver, 1, &inside, Rc::clone(&kind));
        let witness = InferVar::fresh_over(solver, 1, &outside, Rc::clone(&kind));
        let relay = InferVar::fresh_over(solver, 1, &outside, Rc::clone(&kind));
        let output = InferVar::fresh_over(solver, 1, &outside, kind);

        family
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(int.clone()));
        lookup
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&family))));
        let at = Subst::discharge(&key, Expr::lit(Lit::int(7)).with_ty(int.clone()));
        let lookup_at_key = Bound::with_subst(solver, Type::Infer(Rc::clone(&lookup)), at.clone());
        witness.bounds_mut(solver).lower_mut().push(lookup_at_key);
        let family_at_key = Bound::with_subst(solver, Type::Infer(Rc::clone(&family)), at);
        relay.bounds_mut(solver).lower_mut().extend([
            family_at_key,
            Bound::conc(Type::Infer(Rc::clone(&witness))),
            Bound::conc(int.clone()),
        ]);
        output
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Infer(Rc::clone(&relay))));
        let roots = Type::Tuple(vec![
            Type::pi_in(
                solver,
                key,
                int,
                Type::Tuple(vec![Type::Infer(family), Type::Infer(lookup)]),
            ),
            Type::Infer(Rc::clone(&witness)),
            Type::Infer(output),
        ]);

        let reduction = Reduction::of(solver, 0, [&roots]);
        assert_eq!(reduction.representative(&relay).uid, witness.uid);

        relay
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Base(BaseType::String)));
        let reduction = Reduction::of(solver, 0, [&roots]);
        assert_ne!(reduction.representative(&relay).uid, witness.uid);
    }

    #[test]
    fn a_renamed_family_equality_keeps_the_other_subtype_premises() {
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let z = Name::fresh("z");
        let int = Type::Base(BaseType::Int);
        solver.binder_domains.insert(x.clone(), int.clone());
        solver.binder_domains.insert(y.clone(), int.clone());
        let family = InferVar::fresh_in(solver, 1, &Telescope::empty().extended(x.clone()));
        let rename = Subst::rename(&x, &y);
        let family_ty = Type::Infer(Rc::clone(&family));
        let view = rename.apply_type_in(solver, &family_ty);
        let Type::Infer(alias) = &view else {
            panic!("a renamed inference variable must record its bounds");
        };
        let result = InferVar::fresh(solver, 1);
        let result_ty = Type::Infer(Rc::clone(&result));
        alias
            .bounds_mut(solver)
            .upper_mut()
            .push(Bound::conc(result_ty.clone()));
        // Another reading of the alias is cached. It still uses the original family.
        let _ = Subst::rename(&y, &z).apply_type_in(solver, &view);
        assert!(!alias.suspensions(solver).is_empty());

        let ty = Type::Tuple(vec![
            Type::pi_in(solver, x, int.clone(), family_ty),
            Type::pi_in(solver, y.clone(), int, view.clone()),
            result_ty,
        ]);
        let reduction = Reduction::of(solver, 0, [&ty]);
        assert_eq!(reduction.representative(alias).uid, family.uid);
        let [upper] = reduction.bounds(&family).unwrap().upper().as_slice() else {
            panic!("the upper bound survives the equality");
        };
        assert_eq!(upper.variable().unwrap().uid, result.uid);
        assert_eq!(upper.self_subst, rename);

        let poly = PolyScheme::poly(0, ty).generalize(solver).polymorphic;
        assert_eq!(poly.params.len(), 2);
        assert_eq!(poly.subtypes.len(), 1);
        let Type::Tuple(types) = &poly.body else {
            panic!("expected the two functions and their common upper bound")
        };
        let Some(Type::FamilyApp(first)) = types[0].codomain() else {
            panic!("the first codomain applies the family");
        };
        let Some(Type::FamilyApp(second)) = types[1].codomain() else {
            panic!("the second codomain applies the family");
        };
        assert_eq!(first.param.id, second.param.id);
    }

    #[rstest::rstest]
    #[case(1)]
    #[case(2)]
    fn a_cycle_of_renamed_families_has_one_parameter_per_kind(#[case] kind_count: usize) {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let scope = Telescope::empty();
        let kinds: Vec<_> = (0..kind_count)
            .map(|_| FunKindVar::fresh(solver, 1, &scope))
            .collect();
        let indices = [Name::fresh("x"), Name::fresh("y"), Name::fresh("z")];
        let families = std::array::from_fn::<_, 3, _>(|i| {
            let name = &indices[i];
            solver.binder_domains.insert(name.clone(), int.clone());
            InferVar::fresh_over(
                solver,
                1,
                &scope.clone().extended(name.clone()),
                Rc::clone(&kinds[i % kind_count]),
            )
        });
        for (lower, upper) in [(0, 1), (1, 2), (2, 0)] {
            let bound = Bound::with_subst(
                solver,
                Type::Infer(families[lower].clone()),
                Subst::rename(&indices[lower], &indices[upper]),
            );
            families[upper].bounds_mut(solver).lower_mut().push(bound);
        }
        let roots = Type::Tuple(
            indices
                .into_iter()
                .zip(families)
                .map(|(name, family)| Type::pi_in(solver, name, int.clone(), Type::Infer(family)))
                .collect(),
        );
        let poly = PolyScheme::poly(0, roots).generalize(solver).polymorphic;
        let Type::Tuple(functions) = &poly.body else {
            panic!("expected three functions");
        };
        let parameters: Vec<_> = functions
            .iter()
            .map(|function| match function.codomain() {
                Some(Type::FamilyApp(family)) => family.param.id,
                _ => panic!("expected a family application"),
            })
            .collect();
        assert_eq!(parameters[0], parameters[2]);
        assert_eq!(parameters[0] == parameters[1], kind_count == 1);
        assert_eq!(poly.params.len(), kind_count);
        assert_eq!(poly.function_kinds.bindings.len(), kind_count);
        assert_eq!(poly.subtypes.len(), if kind_count == 1 { 0 } else { 2 });
    }

    #[rstest::rstest]
    #[case::scalar(Type::UIntRange(3), false)]
    #[case::scalar_with_kind(Type::UIntRange(3), true)]
    #[case::product_with_kind(Type::Tuple(vec![Type::Base(BaseType::Int), Type::Base(BaseType::Bool)]), true)]
    fn a_family_fixed_by_a_closed_type_keeps_only_independent_kind_constraints(
        #[case] target: Type,
        #[case] reads_kind: bool,
    ) {
        use crate::ccl::ty::FunKind;
        let solver = &mut Solver::new();
        let index = Name::fresh("index");
        let domain = Type::Base(BaseType::Int);
        solver.binder_domains.insert(index.clone(), domain.clone());
        let scope = Telescope::empty();
        let kind = FunKindVar::fresh(solver, 1, &scope);
        let family =
            InferVar::fresh_over(solver, 1, &scope.extended(index.clone()), Rc::clone(&kind));
        family
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(target.clone()));
        family
            .bounds_mut(solver)
            .upper_mut()
            .push(Bound::conc(target.clone()));
        let mut types = vec![Type::pi_in(
            solver,
            index,
            domain.clone(),
            Type::Infer(family),
        )];
        if reads_kind {
            types.push(Type::fun_binding(
                crate::ccl::FunBinder::None,
                domain.clone(),
                domain,
                FunKind::Var(kind),
            ));
        }
        let poly = PolyScheme::poly(0, Type::Tuple(types))
            .generalize(solver)
            .polymorphic;
        assert!(poly.params.is_empty());
        assert!(poly.subtypes.is_empty());
        let Type::Tuple(functions) = &poly.body else {
            panic!("expected the functions");
        };
        assert_eq!(functions[0].codomain(), Some(target));
        assert!(poly.function_kinds.bindings.is_empty());
        assert_eq!(
            poly.function_kinds.parameters.len(),
            usize::from(reads_kind)
        );
    }

    #[test]
    fn a_family_can_take_a_closed_type_under_an_unused_witness_scope() {
        use crate::ccl::infer_var::WitnessScope;
        use crate::ccl::ty::{FunKind, TypeKind, Witness};

        let solver = &mut Solver::new();
        let witness = Witness::mint(TypeKind::Enumerated(vec![Type::UIntRange(3)]));
        let family = InferVar::fresh(solver, 1);
        family.place_under(solver, WitnessScope::Binders(vec![*witness.id()]));
        let element = Type::Base(BaseType::Int);
        family
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(element.clone()));
        family
            .bounds_mut(solver)
            .upper_mut()
            .push(Bound::conc(element.clone()));
        let collection = |ty| {
            Type::fun_binding(
                crate::ccl::FunBinder::None,
                Type::WitnessRef(*witness.id()),
                ty,
                FunKind::Data(Some(vec![witness.clone()].into())),
            )
        };
        let poly = PolyScheme::poly(0, Type::Tuple(vec![collection(Type::Infer(family))]))
            .generalize(solver)
            .polymorphic;
        assert!(poly.params.is_empty());
        assert!(poly.subtypes.is_empty());
        assert_eq!(poly.body, Type::Tuple(vec![collection(element)]));
    }

    #[test]
    fn a_family_has_one_index_for_a_reentered_binder() {
        let solver = &mut Solver::new();
        let index = Name::fresh("index");
        let domain = Type::UIntRange(3);
        solver.binder_domains.insert(index.clone(), domain.clone());
        let telescope = Telescope::empty().extended(index.clone()).extended(index);
        let family = Type::Infer(InferVar::fresh_in(solver, 1, &telescope));
        let scheme = PolyScheme::poly(0, Type::Tuple(vec![family])).generalize(solver);
        let poly = &scheme.polymorphic;
        let [parameter] = &poly.params[..] else {
            panic!("expected one type family");
        };
        assert_eq!(
            parameter.kind.family_domains(),
            Some(std::slice::from_ref(&domain))
        );
        let Type::Tuple(parts) = &poly.body else {
            panic!("expected the tuple signature");
        };
        let [Type::FamilyApp(app)] = &parts[..] else {
            panic!("expected one family application");
        };
        assert_eq!(app.args.len(), 1);
        assert_eq!(app.param, parameter.param);
    }

    #[test]
    fn a_cycle_through_a_closed_type_eliminates_both_families() {
        let solver = &mut Solver::new();
        let index = Name::fresh("index");
        let domain = Type::Base(BaseType::Int);
        solver.binder_domains.insert(index.clone(), domain.clone());
        let scope = Telescope::empty().extended(index.clone());
        let first = InferVar::fresh_in(solver, 1, &scope);
        let second = InferVar::fresh_in(solver, 1, &scope);
        let target = Type::UIntRange(3);
        first
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(target.clone()));
        second
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(Type::Infer(first.clone())));
        second
            .bounds_mut(solver)
            .upper_mut()
            .push(Bound::conc(target.clone()));
        let body = Type::Tuple(vec![Type::pi_in(
            solver,
            index,
            domain,
            Type::Tuple(vec![Type::Infer(first), Type::Infer(second)]),
        )]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        let poly = &scheme.polymorphic;
        assert!(poly.params.is_empty());
        assert!(poly.subtypes.is_empty());
        assert!(poly.function_kinds.is_empty());
        let instance = scheme.instantiate_with_params(
            solver,
            0,
            &Telescope::empty(),
            crate::ccl::provenance::NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        let Type::Tuple(functions) = &instance.ty else {
            panic!("expected the enclosing tuple");
        };
        assert_eq!(
            functions[0].codomain(),
            Some(Type::Tuple(vec![target.clone(), target]))
        );
    }

    #[test]
    fn a_renamed_family_equality_checks_its_index_dependencies() {
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        solver
            .binder_domains
            .insert(x.clone(), Type::Base(BaseType::Int));
        solver
            .binder_domains
            .insert(y.clone(), Type::Base(BaseType::String));
        let family = Type::Infer(InferVar::fresh_in(
            solver,
            1,
            &Telescope::empty().extended(x.clone()),
        ));
        let view = Subst::rename(&x, &y).apply_type_in(solver, &family);
        assert!(Reduction::of(solver, 0, [&family, &view]).is_empty());

        solver.binder_domains.insert(x, view.clone());
        solver.binder_domains.insert(y, view.clone());
        assert!(Reduction::of(solver, 0, [&family, &view]).is_empty());
    }

    #[test]
    fn a_renamed_family_equality_reads_both_domain_bounds_throughout_the_scope() {
        use crate::ccl::{Expr, Lit};

        let solver = &mut Solver::new();
        let n = Name::fresh("n");
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let int = Type::Base(BaseType::Int);
        let scope = Telescope::empty().extended(n.clone());
        let domain = InferVar::fresh_in(solver, 1, &scope);
        let domain_ty = Type::Infer(Rc::clone(&domain));
        solver.binder_domains.insert(n.clone(), Type::UIntRange(7));
        solver.binder_domains.insert(x.clone(), int.clone());
        solver.binder_domains.insert(y.clone(), domain_ty.clone());

        let family = Type::Infer(InferVar::fresh_in(solver, 1, &scope.extended(x.clone())));
        let view = Subst::rename(&x, &y).apply_type_in(solver, &family);
        let Type::Infer(alias) = &view else {
            panic!("expected a renamed inference variable");
        };
        let roots = Type::Tuple(vec![
            Type::pi_in(solver, x, int.clone(), family),
            Type::pi_in(solver, y, domain_ty, view.clone()),
        ]);

        domain
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(int.clone()));
        assert!(!Reduction::of(solver, 0, [&roots]).contains(alias));

        let at_zero = Bound::edge(
            solver,
            Subst::discharge(&n, Expr::lit(Lit::int(0)).with_ty(Type::UIntRange(1))),
            int.clone(),
            Subst::id(),
        );
        domain.bounds_mut(solver).upper_mut().push(at_zero);
        assert!(!Reduction::of(solver, 0, [&roots]).contains(alias));

        let m = Name::fresh("m");
        solver.binder_domains.insert(m.clone(), Type::UIntRange(1));
        let renamed = Bound::edge(solver, Subst::rename(&n, &m), int.clone(), Subst::id());
        domain.bounds_mut(solver).upper_mut().push(renamed);
        assert!(!Reduction::of(solver, 0, [&roots]).contains(alias));

        domain.bounds_mut(solver).upper_mut().push(Bound::conc(int));
        assert!(Reduction::of(solver, 0, [&roots]).contains(alias));
        let poly = PolyScheme::poly(0, roots)
            .defined_in(&scope)
            .generalize(solver)
            .polymorphic;
        let Type::Tuple(functions) = &poly.body else {
            panic!("expected the two functions");
        };
        let (Some(Type::FamilyApp(first)), Some(Type::FamilyApp(second))) =
            (functions[0].codomain(), functions[1].codomain())
        else {
            panic!("expected family applications");
        };
        assert_eq!(first.param.id, second.param.id);
    }

    #[test]
    fn an_internal_variable_can_take_its_renamed_neighbor_as_witness() {
        let solver = &mut Solver::new();
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let sx = Telescope::empty().extended(x.clone());
        let sy = Telescope::empty().extended(y.clone());
        let a = InferVar::fresh_in(solver, 1, &sx);
        let b = InferVar::fresh_in(solver, 1, &sy);
        let c = InferVar::fresh_in(solver, 1, &sy);
        let forward = Subst::rename(&x, &y);
        let backward = Subst::rename(&y, &x);
        let lower = Bound::edge(
            solver,
            Subst::id(),
            Type::Infer(Rc::clone(&a)),
            forward.clone(),
        );
        b.bounds_mut(solver).lower_mut().push(lower);
        a.fun_kind().record_under(
            solver,
            crate::ccl::FunKind::Var(Rc::clone(b.fun_kind())),
            false,
            backward,
        );
        b.fun_kind().record_under(
            solver,
            crate::ccl::FunKind::Var(Rc::clone(a.fun_kind())),
            true,
            forward.clone(),
        );
        edge(solver, &b, &c);
        let roots = Type::Tuple(vec![Type::Infer(Rc::clone(&a)), Type::Infer(Rc::clone(&c))]);
        let reduction = Reduction::of(solver, 0, [&roots]);
        assert_eq!(reduction.representative(&b).uid, a.uid);
        assert_eq!(reduction.representatives[&b.uid].into, forward);
        assert!(reduction.bounds(&a).unwrap().upper().iter().any(|b| {
            b.variable().is_some_and(|v| v.uid == c.uid)
                && b.self_subst == forward
                && b.ty_subst.is_id()
        }));
        assert!(reduction.bounds(&c).unwrap().lower().iter().any(|b| {
            b.variable().is_some_and(|v| v.uid == a.uid)
                && b.ty_subst == forward
                && b.self_subst.is_id()
        }));
    }
    #[rstest::rstest]
    #[case::direct(true, false)]
    #[case::transitive(true, true)]
    #[case::incomparable(false, false)]
    fn only_an_extremal_bound_can_witness_an_internal_variable(
        #[case] comparable: bool,
        #[case] transitive: bool,
    ) {
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let kind = FunKindVar::fresh(solver, 1, &scope);
        let vars: Vec<_> = (0..5)
            .map(|_| InferVar::fresh_over(solver, 1, &scope, Rc::clone(&kind)))
            .collect();
        let [a, b, x, c, d] = vars.as_slice() else {
            unreachable!()
        };
        let middle = transitive.then(|| InferVar::fresh_over(solver, 1, &scope, kind));
        if let Some(middle) = &middle {
            edge(solver, a, middle);
            edge(solver, middle, b);
        } else if comparable {
            edge(solver, a, b);
        }
        edge(solver, a, x);
        edge(solver, b, x);
        edge(solver, x, c);
        edge(solver, x, d);
        let roots = Type::Tuple(
            [a, b, c, d]
                .into_iter()
                .chain(middle.iter())
                .map(|v| Type::Infer(Rc::clone(v)))
                .collect(),
        );
        let reduction = Reduction::of(solver, 0, [&roots]);
        if comparable {
            assert_eq!(reduction.representative(x).uid, b.uid);
        } else {
            assert!(!reduction.contains(x));
        }
    }
}
