//! Polymorphic schemes and freshening (instantiation).
//!
//! [`PolyScheme`] is the generalized-type representation; [`freshen_above`]
//! and its helpers mint a fresh copy of a scheme body (or a specialization
//! clone's whole subtree) at a use-site level, renaming quantified variables
//! uniformly across terms, types, refinement predicates, and the suspended
//! discharge payloads riding bound edges.

use super::transport::Side;
use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::held::{Held, HeldKey, HeldKind, HeldVisitor, HoldsSolverState};
use crate::ccl::infer::solver::var::{Recorded, SolverVar};
use std::collections::HashMap;
use std::rc::Rc;

use super::traits::{InstanceTable, TraitObligation};
#[cfg(debug_assertions)]
use crate::ccl::InferVarId;
#[cfg(any(debug_assertions, test))]
use crate::ccl::capabilities::CapabilityVarId;
#[cfg(test)]
use crate::ccl::capabilities::Repr;
use crate::ccl::capabilities::{
    Capabilities, Capability, CapabilityFlow, CapabilityPremise, CapabilityScheme, CapabilityVar,
    ExceptionInstance, Filter, OrderingIdentity, Raised, Requirement,
};
use crate::ccl::infer_var::Telescope;
use crate::ccl::provenance::NodeId;
use crate::ccl::subst::Subst;
use crate::ccl::ty::{FunKind, FunKindVar, HeldTerm, WitnessId};
use crate::ccl::ty::{
    FunctionKindBound, FunctionKindScheme, PolyType, SubtypeRequirement, TraitRequirement,
    TypeParameterBinding,
};
use crate::ccl::{Bound, Duplicate, InferVar, Level, Type, TypedExpr};

/// One specialization's source-node correspondence, shared with emission of its body.
#[derive(Clone)]
pub(in crate::ccl::infer) struct InstanceCopy {
    pub(in crate::ccl::infer) site: InstantiationSite,
    pub(in crate::ccl::infer) origins: Rc<HashMap<NodeId, NodeId>>,
}

/// The source of a node in a specialization, and the instantiations enclosing it.
#[derive(Clone)]
struct InstanceOrigin {
    source: NodeId,
    enclosing: ExceptionInstance,
}

/// The node where a use or operation is checked and where it stands among copies.
/// The source identifies its exceptions; diagnostics name the physical node.
#[derive(Clone)]
pub struct InstantiationSite {
    pub(in crate::ccl::infer) node: NodeId,
    origin: Option<InstanceOrigin>,
}

impl From<NodeId> for InstantiationSite {
    fn from(node: NodeId) -> Self {
        Self { node, origin: None }
    }
}

impl InstantiationSite {
    fn source(&self) -> NodeId {
        self.origin
            .as_ref()
            .map_or(self.node, |origin| origin.source)
    }

    fn enclosing(&self) -> Option<&ExceptionInstance> {
        self.origin.as_ref().map(|origin| &origin.enclosing)
    }

    fn instantiate(&self, instance: &ExceptionInstance) -> ExceptionInstance {
        instance.under(self.source(), self.enclosing())
    }

    /// The same operation under a use of its definition.
    pub(in crate::ccl::infer) fn copied_under(&self, use_site: &Self) -> Self {
        let enclosing = self.enclosing().cloned().unwrap_or_default();
        Self {
            node: self.node,
            origin: Some(InstanceOrigin {
                source: self.source(),
                enclosing: use_site.instantiate(&enclosing),
            }),
        }
    }

    /// The directly emitted exception, without a use step for the raise itself.
    pub(in crate::ccl::infer) fn raised(&self, ty: Type) -> Raised {
        Raised {
            site: self.source(),
            instance: self.enclosing().cloned().unwrap_or_default(),
            ty,
        }
    }

    /// An annotation's exception has its own site and takes the annotation's enclosing copies.
    pub(in crate::ccl::infer) fn stated_raise(&self, mut raised: Raised) -> Raised {
        if let Some(enclosing) = self.enclosing() {
            raised.instance = raised.instance.in_enclosing(enclosing);
        }
        raised
    }

    pub(in crate::ccl::infer) fn in_copies(node: NodeId, copies: &[InstanceCopy]) -> Self {
        for (i, copy) in copies.iter().enumerate().rev() {
            if let Some(source) = copy.origins.get(&node) {
                let mut site = Self::in_copies(*source, &copies[..i]).copied_under(&copy.site);
                site.node = node;
                return site;
            }
        }
        node.into()
    }
}

// ---------------------------------------------------------------------------
// Polymorphic schemes
// ---------------------------------------------------------------------------

/// A polymorphic type scheme.
///
/// `body` may contain [`Type::Infer`] vars whose `level` exceeds `level`.
/// Those are the *quantified* variables — at each use site they are
/// replaced with fresh variables via [`PolyScheme::instantiate`]. Vars
/// whose level is ≤ `level` leaked in from an outer scope and stay fixed.
///
/// # Usage
///
/// Two sources of schemes: (1) operator/projection signatures that are
/// inherently polymorphic (`Max : ∀α γ. (α ⤇ γ) ⇒ γ`,
/// `Proj(Index n) : ∀α. {n: α, …} → α`, etc.), built once in
/// `OperatorSchemes`; and (2) let-generalization — a multi-use function
/// binding is generalized into a `PolyScheme` at its binding level
/// (`infer::context::scoped_let`) and `instantiate`d per use. See
/// `design/type-inference.md` for the rationale.
#[derive(Debug, Clone)]
pub struct PolyScheme {
    /// Quantification cutoff: vars in `body` at level > `self.level`
    /// are universally quantified.
    pub level: Level,
    /// The type the scheme instantiates, with its stated premises.
    pub polymorphic: Rc<PolyType>,
    /// The lexical binders the definition captures, fixed when its scheme is formed.
    definition_scope: Telescope,
    /// A reported alias and its definition reduce under the same binders.
    pub(in crate::ccl::infer) reduction: Option<Rc<super::generalize::ReductionScope>>,
}

/// Read the definition's type in the scope of a single use. The cache maps its
/// parameters and binders to the same variables and names wherever a premise refers to them.
/// The type declares every solver handle above the cutoff. Transport rejects any such
/// handle without a replacement before it can copy recorded facts.
pub(in crate::ccl::infer) struct SchemeUse {
    pub(in crate::ccl::infer) poly: Rc<PolyType>,
    written_binders: Vec<Option<Vec<crate::ccl::Name>>>,
    cutoff: Level,
    at: FreshenLevel,
    cache: FreshenCache,
    renames: InstanceNames,
}

type ClauseParameters = HashMap<crate::ccl::ty::TypeParamId, Rc<CapabilityVar>>;

/// The parts of one use inspected before they are installed by solver unit tests.
#[cfg(test)]
pub struct Instance {
    pub ty: Type,
    pub bounds: Vec<SubtypeRequirement>,
    pub memberships: Vec<crate::ccl::ty::MembershipRequirement>,
    pub function_kinds: FunctionKindScheme,
    pub capability_scheme: CapabilityScheme,
    pub requires: Vec<TraitRequirement>,
    pub clause_parameters: ClauseParameters,
    pub channel_names: HashMap<crate::ccl::Name, crate::ccl::Name>,
}

impl PolyScheme {
    /// A monotype scheme: no quantified variables. Convenience for
    /// scalar operator types like `Bool → Bool`.
    pub fn mono(body: Type) -> Self {
        Self::poly(0, body)
    }

    /// Construct a polytype with the given quantification cutoff.
    pub fn poly(level: Level, body: Type) -> Self {
        Self::from_poly(
            level,
            PolyType {
                params: Vec::new(),
                requires: Vec::new(),
                subtypes: Vec::new(),
                result_barriers: Vec::new(),
                memberships: Vec::new(),
                function_kinds: Default::default(),
                capability_scheme: Default::default(),
                body,
            },
        )
    }

    pub(crate) fn from_poly(level: Level, polymorphic: PolyType) -> Self {
        Self {
            level,
            polymorphic: Rc::new(polymorphic),
            definition_scope: Telescope::empty(),
            reduction: None,
        }
    }

    #[cfg(test)]
    pub(crate) fn generalize(self, solver: &mut Solver) -> Self {
        self.generalize_in(
            solver,
            &HashMap::new(),
            &[],
            Vec::new(),
            &crate::ccl::lower::std_instances(),
        )
    }

    pub(in crate::ccl::infer) fn generalize_in(
        self,
        solver: &mut Solver,
        opaque: &HashMap<crate::ccl::Name, Type>,
        checks: &[TraitRequirement],
        pending: Vec<SubtypeRequirement>,
        instances: &InstanceTable,
    ) -> Self {
        let Self {
            level,
            polymorphic,
            definition_scope,
            ..
        } = self;
        let (poly, reduction) = crate::ccl::subst::with_conversion_memo(|| {
            super::generalize::generalize(
                solver,
                level,
                (&definition_scope, opaque),
                Rc::unwrap_or_clone(polymorphic),
                checks,
                pending,
                instances,
            )
        });
        Self {
            level,
            polymorphic: Rc::new(poly),
            definition_scope,
            reduction,
        }
    }

    pub(crate) fn defined_in(self, scope: &Telescope) -> Self {
        Self {
            definition_scope: scope.clone(),
            ..self
        }
    }

    /// This scheme stating `requires`, a polymorphic annotation's `requires` clause.
    pub fn with_requires(mut self, requires: Vec<Rc<TraitRequirement>>) -> Self {
        Rc::make_mut(&mut self.polymorphic).requires = requires;
        self
    }

    /// Read a monomorphic binding without allocating an instance of its solver state or
    /// renaming any of the binders its type reads.
    pub(crate) fn monomorphic_type(&self) -> Type {
        assert!(
            self.polymorphic.requires.is_empty()
                && self.polymorphic.subtypes.is_empty()
                && self.polymorphic.result_barriers.is_empty()
                && self.polymorphic.memberships.is_empty()
                && self.polymorphic.function_kinds.is_empty()
                && self.polymorphic.capability_scheme.is_empty(),
            "a monomorphic binding states no requirements"
        );
        self.polymorphic.body.clone()
    }

    /// Mint a fresh copy of `body` with quantified variables replaced
    /// by fresh variables at `current_level`.
    ///
    /// Called at every use site of the scheme to ensure each occurrence
    /// gets independent constraints (e.g. two uses of `Compare` can
    /// compare `Int`s and `String`s respectively without conflict).
    pub fn instantiate(&self, solver: &mut Solver, current_level: Level) -> Type {
        assert!(
            self.polymorphic.subtypes.is_empty()
                && self.polymorphic.result_barriers.is_empty()
                && self.polymorphic.requires.is_empty()
                && self.polymorphic.memberships.is_empty()
                && self.polymorphic.function_kinds.is_empty()
                && self.polymorphic.capability_scheme.is_empty(),
            "a constrained scheme instantiates through at_use"
        );
        #[cfg(debug_assertions)]
        let before = Minted::now();
        let mut cache = FreshenCache::new();
        let ty = freshen_above(
            solver,
            self.level,
            &self.polymorphic.body,
            FreshenLevel::At(current_level),
            &mut cache,
        );
        #[cfg(debug_assertions)]
        assert_copied_apart(
            solver,
            self.level,
            std::slice::from_ref(&ty),
            &cache,
            before,
        );
        ty
    }

    /// [`instantiate`](Self::instantiate) for a scheme that may quantify **type
    /// parameters** and state premises. The body, parameter bounds, and the
    /// premises use one copy of each parameter.
    ///
    /// The caller records each subtyping premise and an obligation for each trait
    /// requirement: both are checked at every use, at the use's types
    /// (`src/ccl/design/type-parameters.md`, "Instantiation"). A variable minted for
    /// a parameter stands in `telescope`, the use site's, since a parameter has no
    /// variable a copy could inherit a scope from. Every other variable stands there too,
    /// under the binders its original stood under inside the definition
    /// ([`FreshenScope::Instance`]).
    pub(in crate::ccl::infer) fn at_use(
        &self,
        solver: &mut Solver,
        current_level: Level,
        telescope: &Telescope,
        site: InstantiationSite,
        assumptions: &[Rc<TraitRequirement>],
        channel_names: HashMap<crate::ccl::Name, crate::ccl::Name>,
    ) -> SchemeUse {
        let mut cache = FreshenCache::new();
        cache.chan_doms = channel_names;
        cache.site = Some(site);
        cache.use_assumptions = assumptions.to_vec();
        cache.scope = FreshenScope::Instance {
            definition: self.definition_scope.clone(),
            site: telescope.clone(),
        };
        cache.plan_binders(solver, self.level, |walk| {
            walk.parameters
                .extend(self.polymorphic.params.iter().map(|p| p.param.id));
            self.polymorphic.walk_held(walk);
            walk.premise_binders(&self.polymorphic);
            for requirement in &self.polymorphic.requires {
                walk.trait_requirement(requirement);
            }
        });
        let kind_scheme = &self.polymorphic.function_kinds;
        // Explicit sum binders in premises and in the body take the same name
        // at this use, including in witness discharges and frame payloads.
        for k in kind_scheme.bounds.iter().map(|b| &b.other) {
            for w in k.witnesses() {
                cache.reserve_sum_witness(*w.id());
            }
        }
        for kind in &kind_scheme.parameters {
            cache.instantiate_kind_parameter(solver, current_level, kind);
        }
        // Declared effects use the same parameter variable at every referring
        // clause and associated constraint, independently of the local flow graph.
        for (index, declaration) in self.polymorphic.params.iter().enumerate() {
            cache
                .declarations
                .insert(declaration.param.id, (Rc::clone(&self.polymorphic), index));
            if let Some(of_causes) = ParameterValue::clause_direction(
                declaration
                    .bound()
                    .or_else(|| declaration.kind.family_bound()),
            ) {
                cache.instantiate_clause_parameter(
                    solver,
                    current_level,
                    &declaration.param,
                    of_causes,
                );
            }
        }
        let cap_scheme = &self.polymorphic.capability_scheme;
        // A rigid clause marker names the same variable that receives argument evidence.
        let named = cap_scheme
            .premises
            .iter()
            .filter_map(|p| {
                let CapabilityPremise::Contains { owner, value } = p else {
                    return None;
                };
                let Capability::Param(param) = &value.item else {
                    return None;
                };
                if !param.except.is_empty()
                    || param.catches.is_some()
                    || param.argument_transport(false).is_some()
                {
                    return None;
                }
                let (_, value) = cache.params.get(&param.param.id)?;
                Some((owner.uid, Rc::clone(value.capability()?)))
            })
            .collect::<HashMap<_, _>>();
        for var in &cap_scheme.parameters {
            let telescope = cache.copied_telescope(&var.telescope);
            let actual = named
                .get(&var.uid)
                .filter(|actual| actual.telescope.iter().eq(telescope.iter()))
                .cloned()
                .unwrap_or_else(|| CapabilityVar::fresh(solver, current_level, &telescope));
            assert!(var.is_quantified());
            cache.record_copy(var, actual);
        }
        for requirement in self.polymorphic.ordering_declarations() {
            let formal = requirement.ordering().expect("ordering declaration");
            let actual = requirement.instantiate_ordering_identity(solver);
            cache.ordering_instances.insert(formal.id, actual);
        }
        for binding in &kind_scheme.bindings {
            use crate::ccl::infer_var::WitnessScope;
            let kind = cache
                .copy_of(&binding.kind)
                .unwrap_or_else(|| Rc::clone(&binding.kind));
            let witness_scopes = binding
                .witness_scopes
                .iter()
                .map(|s| match s {
                    WitnessScope::Kind(k) => {
                        WitnessScope::Kind(cache.copy_of(k).unwrap_or_else(|| Rc::clone(k)))
                    }
                    WitnessScope::Binders(ws) => WitnessScope::Binders(
                        ws.iter()
                            .map(|w| cache.witnesses.get(w).copied().unwrap_or(*w))
                            .collect(),
                    ),
                })
                .collect();
            cache.type_bindings.insert(
                binding.parameter,
                TypeParameterBinding {
                    parameter: binding.parameter,
                    kind,
                    witness_scopes,
                },
            );
        }
        for (index, relation) in self.polymorphic.subtypes.iter().enumerate() {
            if let Some((parameter, _)) = relation.defined_parameter() {
                cache.projected_families.insert(parameter.id, index);
            }
        }
        for barrier in &self.polymorphic.result_barriers {
            let private = barrier
                .private
                .iter()
                .map(|name| cache.label_name(name))
                .collect();
            cache.result_barriers.insert(barrier.parameter, private);
        }
        SchemeUse {
            poly: Rc::clone(&self.polymorphic),
            written_binders: self
                .polymorphic
                .requires
                .iter()
                .map(|r| name_written_binders(r))
                .collect(),
            cutoff: self.level,
            at: FreshenLevel::At(current_level),
            cache,
            renames: InstanceNames::new(),
        }
    }

    #[cfg(test)]
    pub fn instantiate_with_params(
        &self,
        solver: &mut Solver,
        level: Level,
        telescope: &Telescope,
        site: InstantiationSite,
        assumptions: &[Rc<TraitRequirement>],
        channel_names: HashMap<crate::ccl::Name, crate::ccl::Name>,
    ) -> Instance {
        #[cfg(debug_assertions)]
        let before = Minted::now();
        let mut scheme_use =
            self.at_use(solver, level, telescope, site, assumptions, channel_names);
        let ty = scheme_use.body(solver);
        let requires = scheme_use.requirements(solver);
        scheme_use.declare_premise_lets(solver);
        let mut bounds: Vec<_> = (0..scheme_use.poly.subtypes.len())
            .map(|i| scheme_use.subtype(solver, i))
            .collect();
        let function_kinds = scheme_use.function_kinds(solver);
        let capability_scheme = scheme_use.capabilities(solver, None, |_| None);
        let memberships = scheme_use.memberships(solver);
        bounds.extend(scheme_use.parameter_bounds(solver));
        #[cfg(debug_assertions)]
        assert_copied_apart_from(
            solver,
            self.level,
            &scheme_use.cache,
            before,
            &mut |visit| {
                visit(&ty);
                for relation in &bounds {
                    relation.types().for_each(&mut *visit);
                }
                for r in &requires {
                    r.args.iter().for_each(&mut *visit);
                    r.assoc.iter().for_each(|(_, t)| visit(t));
                    r.binders.iter().for_each(|(_, t)| visit(t));
                }
            },
        );
        Instance {
            ty,
            bounds,
            memberships,
            function_kinds,
            capability_scheme,
            requires,
            clause_parameters: scheme_use.clause_parameters(),
            channel_names: scheme_use.cache.chan_doms,
        }
    }

    /// [`instantiate`](Self::instantiate), stamping the *use site's* telescope
    /// on every variable the instantiation mints. For an operator scheme the
    /// template's variables stand nowhere — they were built outside any
    /// program scope, so inheriting their (empty) telescopes would leave the
    /// instantiation's variables scope-free at a position that has scope, and
    /// a dependent refinement flowing into an operand variable would be an open
    /// record. A *let*-generalized scheme instantiates through
    /// [`at_use`](Self::at_use), whose variables keep the
    /// binders the definition's own stood under, entered after the use site's
    /// ([`FreshenScope::Instance`]).
    pub fn instantiate_in(
        &self,
        solver: &mut Solver,
        current_level: Level,
        telescope: &Telescope,
    ) -> Type {
        assert!(
            self.polymorphic.subtypes.is_empty()
                && self.polymorphic.result_barriers.is_empty()
                && self.polymorphic.requires.is_empty()
                && self.polymorphic.memberships.is_empty()
                && self.polymorphic.function_kinds.is_empty()
                && self.polymorphic.capability_scheme.is_empty(),
            "a constrained scheme instantiates through at_use"
        );
        #[cfg(debug_assertions)]
        let before = Minted::now();
        let mut cache = FreshenCache::new();
        cache.scope = FreshenScope::Template {
            site: telescope.clone(),
        };
        let ty = freshen_above(
            solver,
            self.level,
            &self.polymorphic.body,
            FreshenLevel::At(current_level),
            &mut cache,
        );
        #[cfg(debug_assertions)]
        assert_copied_apart(
            solver,
            self.level,
            std::slice::from_ref(&ty),
            &cache,
            before,
        );
        ty
    }
}

/// A function used as a value is checked over its domain. Its own formal parameters supply
/// the arguments to the same premises a direct call can discharge to actual values.
pub(in crate::ccl::infer) fn under_formal_arguments(
    requires: &mut [Rc<TraitRequirement>],
    body: &Type,
    solver: &mut Solver,
) {
    use crate::ccl::{Ids, subst};

    if !requires.iter().any(|r| r.reads_function_argument()) {
        return;
    }
    let Type::Fun { binder, domain, .. } = body.former() else {
        unreachable!("a requirement reading an argument has a function binder");
    };
    let binder = subst::named_binder(binder);
    let domain = (**domain).clone();
    let arguments = subst::binder_scope(solver, &binder, &domain, Ids::Fresh);
    for r in requires {
        if !r.reads_function_argument() {
            continue;
        }
        let mut opened =
            r.map_types(|ty| subst::open_at_binder_in(solver, &binder, &domain, ty, Ids::Fresh));
        opened.binders.splice(..0, arguments.iter().cloned());
        *r = Rc::new(opened);
    }
}

impl SchemeUse {
    pub(in crate::ccl::infer) fn under_formal_arguments(&mut self, solver: &mut Solver) {
        let poly = Rc::make_mut(&mut self.poly);
        under_formal_arguments(&mut poly.requires, &poly.body, solver);
        self.written_binders = self
            .poly
            .requires
            .iter()
            .map(|r| name_written_binders(r))
            .collect();
    }

    /// The telescope used to allocate a requirement's proof, before transporting its types.
    pub(in crate::ccl::infer) fn requirement_binders(&self, index: usize) -> Vec<crate::ccl::Name> {
        self.poly.requires[index]
            .binders
            .iter()
            .enumerate()
            .map(|(i, (formal, _))| {
                let name = self.written_binders[index]
                    .as_ref()
                    .map_or(formal, |names| &names[i]);
                self.cache.binders.get(name).unwrap_or(name).clone()
            })
            .collect()
    }

    /// Attach the call's proofs and retain the caller's handles before transporting the scheme.
    /// Applying a type family can already record its index terms on an edge.
    pub(in crate::ccl::infer) fn prepare_call(
        &mut self,
        solver: &Solver,
        proofs: &[Option<Rc<TraitObligation>>],
        argument: Option<&crate::ccl::Expr>,
    ) {
        assert_eq!(proofs.len(), self.poly.requires.len());
        let mut retained: Vec<_> = proofs.iter().flatten().map(HeldKind::held_key).collect();
        if let Some(argument) = argument
            && self
                .poly
                .requires
                .iter()
                .any(|r| r.reads_function_argument())
        {
            // A premise can select any part of the argument. Its type
            // labels belong to the caller too, including binders inside
            // a callback type. Stop at handles, whose records stay put.
            let mut caller = BinderInventory::new(solver, self.cutoff);
            argument.walk_held(&mut caller);
            retained.extend(caller.pending.iter().map(Held::key));
            self.cache.instance_binders.extend(caller.names);
        }
        if !retained.is_empty() {
            self.cache.held_levels.retain(retained);
        }
        if proofs.iter().all(Option::is_none) {
            return;
        }
        let mut rebind = super::generalize::bind_premises_to(|index| {
            Rc::clone(
                proofs[index]
                    .as_ref()
                    .expect("a call premise has a trait proof"),
            )
        });
        Rc::make_mut(&mut self.poly).rewrite_held(&mut rebind);
        for (source, _) in self.cache.declarations.values_mut() {
            *source = Rc::clone(&self.poly);
        }
    }

    fn read_type(&self, solver: &mut Solver, ty: &mut Type) {
        self.renames.apply(solver, ty, &self.cache.binders);
    }

    pub(in crate::ccl::infer) fn body(&mut self, solver: &mut Solver) -> Type {
        let mut ty = freshen_above(
            solver,
            self.cutoff,
            &self.poly.body,
            self.at,
            &mut self.cache,
        );
        self.read_type(solver, &mut ty);
        ty
    }

    /// A key comparison reads the type of the formal key, even after
    /// substitution replaces the key term with a narrower argument.
    pub(in crate::ccl::infer) fn requirement_lookups(&mut self, solver: &mut Solver) -> Vec<Type> {
        self.poly
            .requires
            .iter()
            .filter(|r| r.reads_function_argument())
            .flat_map(|r| r.args.iter().flat_map(Type::lookups))
            .map(|app| {
                let mut ty = freshen_above(
                    solver,
                    self.cutoff,
                    &Type::FamilyApp(app.clone()),
                    self.at,
                    &mut self.cache,
                );
                self.renames.apply(solver, &mut ty, &self.cache.binders);
                ty
            })
            .collect()
    }

    #[cfg(test)]
    pub(in crate::ccl::infer) fn requirements(
        &mut self,
        solver: &mut Solver,
    ) -> Vec<TraitRequirement> {
        self.requirements_at(solver, None)
    }

    pub(in crate::ccl::infer) fn requirements_at(
        &mut self,
        solver: &mut Solver,
        argument: Option<&crate::ccl::Expr>,
    ) -> Vec<TraitRequirement> {
        self.poly
            .requires
            .iter()
            .zip(&self.written_binders)
            .map(|(r, written)| {
                let instantiated;
                let requirement = if r.reads_function_argument() {
                    let Type::Fun { binder, .. } = self.poly.body.former() else {
                        unreachable!("a requirement reading an argument has a function binder");
                    };
                    let argument = argument.expect("the call supplies the requirement's argument");
                    instantiated = r.map_types(|ty| {
                        crate::ccl::subst::discharge_at_binder_in(solver, binder, argument, ty)
                    });
                    &instantiated
                } else {
                    r
                };
                freshen_trait_requirement(
                    solver,
                    self.cutoff,
                    requirement,
                    self.at,
                    &mut self.cache,
                    &self.renames,
                    written.as_deref(),
                )
            })
            .collect()
    }

    /// Give each copied lexical name its definition before replaying any premise.
    pub(in crate::ccl::infer) fn declare_premise_lets(&mut self, solver: &mut Solver) {
        use super::transport::transport_held_term;

        let mut seen = std::collections::HashSet::new();
        let definitions = self
            .poly
            .subtypes
            .iter()
            .filter_map(|relation| relation.context.as_ref())
            .flat_map(|context| &context.lexical)
            .filter(|(name, _)| seen.insert(name))
            .collect::<Vec<_>>();
        if definitions.is_empty() {
            return;
        }
        let renames = &self.renames;
        Copying::with(
            solver,
            self.cutoff,
            self.at,
            &mut self.cache,
            |solver, copying| {
                for (name, term) in definitions {
                    let name = copying.cache.label_name(name);
                    let mut definition =
                        transport_held_term(solver, term, "infer.transport_premise_let", copying);
                    renames.apply_to_held(solver, &mut definition, &copying.cache.binders);
                    solver.declare_type_let(name, definition);
                }
            },
        );
    }

    pub(in crate::ccl::infer) fn subtype(
        &mut self,
        solver: &mut Solver,
        index: usize,
    ) -> SubtypeRequirement {
        let r = &self.poly.subtypes[index];
        let mut relation = Copying::with(
            solver,
            self.cutoff,
            self.at,
            &mut self.cache,
            |solver, copying| copying.subtype_requirement(solver, r),
        );
        self.read_relation(solver, &mut relation);
        if let (Some(source), Some(instance)) = (&r.context, &mut relation.context) {
            instance
                .lexical
                .extend(source.lexical.iter().map(|(name, _)| {
                    let name = self.cache.label_name(name);
                    let definition = Rc::clone(solver.lexical_definitions[&name].held());
                    (name, definition)
                }));
        }
        relation
    }

    fn read_relation(&self, solver: &mut Solver, relation: &mut SubtypeRequirement) {
        if self.cache.binders.is_empty() {
            return;
        }
        relation.map_types_in_place(|ty| self.read_type(solver, ty));
    }

    pub(in crate::ccl::infer) fn function_kinds(
        &mut self,
        solver: &mut Solver,
    ) -> FunctionKindScheme {
        // Proof identities are already attached and the body has declared its own binders.
        // Supply the remaining domains before any kind relation uses their names.
        for (name, domain) in &self.poly.function_kinds.term_binders {
            let name = self.cache.label_name(name);
            if !solver.binder_domains.contains_key(&name) {
                let mut domain =
                    freshen_above(solver, self.cutoff, domain, self.at, &mut self.cache);
                self.read_type(solver, &mut domain);
                solver.binder_domains.entry(name).or_insert(domain);
            }
        }
        FunctionKindScheme {
            parameters: Vec::new(),
            term_binders: Vec::new(),
            bindings: Vec::new(),
            subtype_bounds: Vec::new(),
            bounds: self
                .poly
                .kind_bounds()
                .map(|b| {
                    let owner =
                        freshen_handle(solver, self.cutoff, &b.owner, self.at, &mut self.cache);
                    let other =
                        freshen_fun_kind(solver, &b.other, self.cutoff, self.at, &mut self.cache);
                    let frame = freshen_subst_payloads(
                        solver,
                        self.cutoff,
                        &b.frame,
                        self.at,
                        &mut self.cache,
                    );
                    let other = instance_kind(solver, other, &self.cache.binders);
                    FunctionKindBound {
                        owner,
                        other,
                        lower: b.lower,
                        frame,
                        reciprocal_at: b.reciprocal_at,
                    }
                })
                .collect(),
        }
    }

    pub(in crate::ccl::infer) fn capabilities(
        &mut self,
        solver: &mut Solver,
        argument: Option<&crate::ccl::Expr>,
        enclosing: impl Fn(crate::ccl::ty::TypeParamId) -> Option<Rc<CapabilityVar>>,
    ) -> CapabilityScheme {
        let mut scheme = instantiate_capability_scheme(
            solver,
            self.cutoff,
            &self.poly,
            argument,
            self.at,
            &mut self.cache,
        );
        for declaration in &self.poly.params {
            if let Some((_, value)) = self.cache.params.get(&declaration.param.id) {
                scheme
                    .premises
                    .extend(value.clause_bounds(declaration, |id| {
                        self.cache
                            .params
                            .get(&id)
                            .and_then(|(_, value)| value.capability().cloned())
                            .or_else(|| enclosing(id))
                    }));
            }
        }
        scheme
    }

    pub(in crate::ccl::infer) fn memberships(
        &mut self,
        solver: &mut Solver,
    ) -> Vec<crate::ccl::ty::MembershipRequirement> {
        self.poly
            .memberships
            .iter()
            .map(|r| {
                let mut r = r
                    .map_types(|t| freshen_above(solver, self.cutoff, t, self.at, &mut self.cache));
                if !self.cache.binders.is_empty() {
                    for ty in r.types_mut() {
                        self.renames.apply(solver, ty, &self.cache.binders);
                    }
                    for (name, _) in &mut r.binders {
                        if let Some(actual) = self.cache.binders.get(name) {
                            *name = actual.clone();
                        }
                    }
                }
                r
            })
            .collect()
    }

    pub(in crate::ccl::infer) fn parameter_bounds(
        &mut self,
        solver: &mut Solver,
    ) -> Vec<SubtypeRequirement> {
        let mut pending: Vec<_> = self
            .poly
            .params
            .iter()
            .filter(|p| {
                p.bound().or_else(|| p.kind.family_bound()).is_some()
                    || !p.lower.is_empty()
                    || !p.upper.is_empty()
            })
            .collect();
        pending.sort_by_key(|p| (p.param.arity != 0, p.param.id));
        let mut bounds = Vec::new();
        loop {
            let ready: Vec<_> = pending
                .extract_if(.., |p| {
                    matches!(
                        self.cache.params.get(&p.param.id),
                        Some((_, ParameterValue::Inferred(_)))
                    )
                })
                .collect();
            if ready.is_empty() {
                return bounds;
            }
            for parameter in ready {
                let value = self.cache.params[&parameter.param.id].1.clone();
                let stated = ParameterBounds::mapped(
                    parameter.bound().or_else(|| parameter.kind.family_bound()),
                    &parameter.lower,
                    &parameter.upper,
                    |ty| freshen_above(solver, self.cutoff, ty, self.at, &mut self.cache),
                );
                for mut relation in value.bound_edges(stated, parameter.bound_at) {
                    self.read_relation(solver, &mut relation);
                    bounds.push(relation);
                }
            }
        }
    }

    pub(in crate::ccl::infer) fn clause_parameters(&self) -> ClauseParameters {
        self.cache
            .params
            .iter()
            .filter_map(|(&id, (_, value))| Some((id, Rc::clone(value.capability()?))))
            .collect()
    }

    pub(in crate::ccl::infer) fn channel_names(
        &self,
    ) -> &HashMap<crate::ccl::Name, crate::ccl::Name> {
        &self.cache.chan_doms
    }
}

/// The first variable and funkind variable ids an instantiation could mint: whatever has a smaller
/// id stood before it, and whatever has a larger one the instantiation made.
#[cfg(debug_assertions)]
#[derive(Clone, Copy)]
pub(crate) struct Minted {
    var: InferVarId,
    funkind: crate::ccl::ty::FunKindVarId,
    capability: CapabilityVarId,
}

#[cfg(debug_assertions)]
impl Minted {
    pub(crate) fn now() -> Self {
        Minted {
            var: crate::ccl::infer_var::next_infer_var_id(),
            funkind: crate::ccl::ty::next_fun_kind_var_id(),
            capability: crate::ccl::capabilities::next_capability_var_id(),
        }
    }
}

/// Panic where an instantiation shares with its scheme something above the cutoff `lim`: a
/// variable, a funkind variable or a capability variable that stood before the instantiation (`before`), stands above
/// `lim`, and is reached from the instance, through its structure or a copy's bounds and funkind
/// edges. What stands at or below `lim` is an enclosing scope's and is shared by design; above it,
/// each use owns its own copy, and one shared with the scheme carries whatever a later use
/// records into every other (`src/ccl/design/type-inference.md`, "Funkind variables are copied by
/// level").
#[cfg(debug_assertions)]
fn assert_copied_apart(
    solver: &mut Solver,
    lim: Level,
    roots: &[Type],
    cache: &FreshenCache,
    before: Minted,
) {
    assert_copied_apart_from(solver, lim, cache, before, &mut |visit| {
        roots.iter().for_each(visit)
    });
}

/// A walk handing each root type of a copy to the visitor it is given.
#[cfg(debug_assertions)]
pub(crate) type Roots<'a> = dyn FnMut(&mut dyn FnMut(&Type)) + 'a;

/// [`assert_copied_apart`] over the roots `roots` hands its visitor: a specialization's are its
/// clone's type slots, walked in place.
#[cfg(debug_assertions)]
pub(crate) fn assert_copied_apart_from(
    solver: &mut Solver,
    lim: Level,
    cache: &FreshenCache,
    before: Minted,
    roots: &mut Roots<'_>,
) {
    struct Audit<'s> {
        solver: &'s mut Solver,
        lim: Level,
        before: Minted,
        vars: std::collections::HashSet<InferVarId>,
        kinds: std::collections::HashSet<crate::ccl::ty::FunKindVarId>,
        terms: std::collections::HashSet<crate::ccl::PredicateId>,
        /// The copies the cache holds, which a specialization may have taken from its use's
        /// instantiation before `before` (`UseCapabilities::copies`).
        capability_copies: std::collections::HashSet<CapabilityVarId>,
        /// The binders the freshening renamed: a copy names their renames, never them.
        renamed: std::collections::HashSet<WitnessId>,
    }
    impl Audit<'_> {
        /// A substitution a copy's bound or funkind edge carries: the kinds its eliminations name
        /// are audited as the copy's own, and it names no binder the freshening renamed.
        fn subst(&mut self, subst: &Subst) {
            for k in subst.eliminated_kinds() {
                self.kind(&FunKind::Var(Rc::clone(k)));
            }
            for w in subst.witness_names() {
                assert!(
                    !self.renamed.contains(&w),
                    "an instantiation's bound names the binder {w:?}, which it renamed"
                );
            }
        }
        fn kind(&mut self, kind: &FunKind) {
            if let FunKind::Var(k) = kind {
                let level = k.level(self.solver);
                assert!(
                    k.uid >= self.before.funkind || level <= self.lim,
                    "an instantiation shares a funkind variable above the cutoff {} with its scheme: {k:?}",
                    self.lim
                );
                if level <= self.lim || !self.kinds.insert(k.uid) {
                    return;
                }
                let edges = k.lower_edges(self.solver);
                let upper = k.upper_edges(self.solver);
                for (edge, subst) in edges.into_iter().chain(upper) {
                    self.kind(&edge);
                    self.subst(&subst);
                }
            }
            for witness in kind.witnesses() {
                for ty in witness.types() {
                    self.ty(ty);
                }
            }
        }
        fn term(&mut self, term: &Rc<HeldTerm>) {
            if !self.terms.insert(Rc::as_ptr(term)) {
                return;
            }
            self.expr(term);
        }
        fn expr(&mut self, expr: &TypedExpr) {
            expr.walk_type_slots(|ty| self.ty(ty));
            expr.walk_children(|child| self.expr(child));
        }
        fn ty(&mut self, ty: &Type) {
            if let Type::Infer(v) = ty {
                let level = v.level(self.solver);
                assert!(
                    v.uid >= self.before.var || level <= self.lim,
                    "an instantiation shares a variable above the cutoff {} with its scheme: {v:?}",
                    self.lim
                );
                if level <= self.lim || !self.vars.insert(v.uid) {
                    return;
                }
                self.kind(&FunKind::Var(Rc::clone(v.fun_kind())));
                let bounds = v.bounds(self.solver);
                let tys: Vec<Bound> = bounds
                    .lower()
                    .iter()
                    .chain(bounds.upper().iter())
                    .cloned()
                    .collect();
                let incoming = bounds.incoming_variables().to_vec();
                for var in incoming {
                    self.ty(&Type::Infer(var));
                }
                for bound in &tys {
                    self.ty(&bound.ty);
                    self.subst(&bound.ty_subst);
                    self.subst(&bound.self_subst);
                }
            }
            if let Type::Fun {
                fun_kind,
                capabilities,
                ..
            } = ty
            {
                self.kind(fun_kind);
                if let Some((a, d)) = capabilities.variable_positions() {
                    for c in [a, d] {
                        assert!(
                            c.uid >= self.before.capability
                                || c.level(self.solver) <= self.lim
                                || self.capability_copies.contains(&c.uid),
                            "an instantiation shares a capability variable above the cutoff {} with its scheme: {c:?}",
                            self.lim
                        );
                    }
                }
            }
            for r in ty.own_refinements() {
                self.term(&r.predicate);
            }
            ty.held_terms().for_each(|term| self.term(term));
            ty.walk_children(|child| self.ty(child));
        }
    }
    let mut audit = Audit {
        solver,
        lim,
        before,
        vars: Default::default(),
        kinds: Default::default(),
        terms: Default::default(),
        capability_copies: cache
            .copies::<Rc<CapabilityVar>>()
            .map(|(_, c)| c.uid)
            .collect(),
        renamed: cache.witnesses.keys().copied().collect(),
    };
    roots(&mut |root| audit.ty(root));
    for (_, copy) in cache.copies::<Rc<InferVar>>() {
        audit.ty(&Type::Infer(copy));
    }
    for (_, copy) in cache.copies::<Rc<FunKindVar>>() {
        audit.kind(&FunKind::Var(copy));
    }
}

/// The binder identities a graph copy will name, discovered before any copy is installed.
/// The walk enters recorded facts only for handles above the cutoff.
struct BinderInventory<'a> {
    solver: &'a Solver,
    lim: Level,
    pending: Vec<Held>,
    pending_bounds: Vec<Type>,
    handles: std::collections::HashSet<HeldKey>,
    telescope_entries: crate::ccl::infer_var::TelescopeEntries,
    terms: HashMap<*const HeldTerm, Level>,
    stack: Vec<Level>,
    ordering_views:
        std::collections::HashSet<*const crate::ccl::capabilities::OrderableIfRequiredBy>,
    parameters: std::collections::HashSet<crate::ccl::ty::TypeParamId>,
    names: std::collections::BTreeSet<crate::ccl::Name>,
    sum_names: std::collections::BTreeSet<WitnessId>,
}

impl BinderInventory<'_> {
    fn premise_binders(&mut self, poly: &PolyType) {
        self.names.extend(
            poly.params
                .iter()
                .flat_map(|p| p.param.index_names())
                .cloned(),
        );
        self.names.extend(
            poly.function_kinds
                .term_binders
                .iter()
                .map(|(name, _)| name.clone()),
        );
        for context in poly.subtypes.iter().filter_map(|r| r.context.as_ref()) {
            self.names
                .extend(context.binders.iter().map(|(name, _)| name.clone()));
        }
        for barrier in &poly.result_barriers {
            self.names.extend(barrier.private.iter().cloned());
        }
    }

    fn include(&mut self, level: Level) {
        if let Some(parent) = self.stack.last_mut() {
            *parent = (*parent).max(level);
        }
    }

    fn finish_position(&mut self) -> Level {
        let level = self
            .stack
            .pop()
            .expect("an inventoried position was entered");
        self.include(level);
        level
    }
}

impl HeldVisitor for BinderInventory<'_> {
    fn held(&mut self, held: Held) {
        self.include(super::levels::handle_level(
            self.solver,
            &held,
            super::levels::Purpose::Copy,
        ));
        self.pending.push(held);
    }
    fn type_node(&mut self, ty: &Type) {
        self.stack
            .push(super::levels::node_level(ty, super::levels::Purpose::Copy));
        let param = match ty {
            Type::Param(p) => Some(p),
            Type::FamilyApp(app) => Some(&app.param),
            _ => None,
        };
        if let Some(param) = param {
            self.parameter(param);
        }
    }
    fn leave_type(&mut self, ty: &Type) {
        // A below-cutoff type is kept by transport. In particular, its internal binder labels
        // may belong to a captured type, not to this definition.
        if self.finish_position() <= self.lim {
            return;
        }
        match ty {
            Type::Fun {
                binder, fun_kind, ..
            } => {
                self.names.extend(binder.names().cloned());
                self.sum_names
                    .extend(fun_kind.witnesses().iter().map(|w| *w.id()));
            }
            Type::DepTuple(components) => self
                .names
                .extend(components.iter().filter_map(|(n, _)| n.clone())),
            Type::Family { binders, .. } => self
                .names
                .extend(binders.iter().filter_map(|(n, _)| n.clone())),
            Type::Let(l) => {
                self.substitution(&Subst::let_exit(l.name.clone(), Rc::clone(&l.definition)));
            }
            Type::Poly(poly) => {
                // Copying::poly also visits declared parameters that do not occur in the body.
                for p in &poly.params {
                    self.parameter(&p.param);
                }
                self.premise_binders(poly);
                for r in &poly.requires {
                    self.trait_requirement(r);
                }
            }
            _ => {}
        }
    }
    fn effect(&mut self, effect: &crate::ccl::capabilities::Effect) {
        self.include(super::levels::effect_level(
            effect,
            super::levels::Purpose::Copy,
        ));
        self.names.extend(effect.variable().cloned());
    }
    fn trait_requirement(&mut self, requirement: &TraitRequirement) {
        self.names.extend(requirement.terms.iter().cloned());
        self.names
            .extend(requirement.binders.iter().map(|(name, _)| name.clone()));
    }
    fn key_binder(&mut self, name: &crate::ccl::Name) {
        self.names.insert(name.clone());
    }
    fn substitution(&mut self, subst: &Subst) {
        subst.visit_mentioned_names(|name| {
            self.names.insert(name);
        });
    }
    fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
        if let Some(level) = self.terms.get(&Rc::as_ptr(term)).copied() {
            self.include(level);
            false
        } else {
            self.stack.push(0);
            true
        }
    }
    fn leave_term(&mut self, term: &Rc<HeldTerm>) {
        let level = self.finish_position();
        self.terms.insert(Rc::as_ptr(term), level);
    }
    fn enter_ordering(&mut self, r: &Requirement) -> bool {
        self.ordering_views
            .insert(Rc::as_ptr(r.ordering().expect("an ordering requirement")))
    }
}

impl<'a> BinderInventory<'a> {
    fn new(solver: &'a Solver, lim: Level) -> Self {
        Self {
            solver,
            lim,
            pending: Vec::new(),
            pending_bounds: Vec::new(),
            handles: Default::default(),
            telescope_entries: Default::default(),
            terms: Default::default(),
            stack: Vec::new(),
            ordering_views: Default::default(),
            parameters: Default::default(),
            names: Default::default(),
            sum_names: Default::default(),
        }
    }

    fn telescope(&mut self, telescope: &Telescope) {
        self.telescope_entries.visit(telescope, |name| {
            self.names.insert(name.clone());
        });
    }

    fn parameter(&mut self, param: &crate::ccl::ty::TypeParam) {
        if param.opened_at.is_some_and(|level| level > self.lim) && self.parameters.insert(param.id)
        {
            self.pending_bounds
                .extend(param.index_domains().iter().cloned());
            self.pending_bounds.extend(param.bound.iter().cloned());
            self.pending_bounds.extend(
                param
                    .lower
                    .iter()
                    .chain(&param.upper)
                    .map(|(ty, _)| ty.clone()),
            );
        }
    }

    fn of(solver: &'a Solver, lim: Level, roots: impl FnOnce(&mut Self)) -> Self {
        let mut inventory = Self::new(solver, lim);
        roots(&mut inventory);
        inventory.finish();
        inventory
    }

    fn finish(&mut self) {
        loop {
            debug_assert!(self.stack.is_empty());
            if let Some(bound) = self.pending_bounds.pop() {
                bound.walk_held(self);
                continue;
            }
            let Some(handle) = self.pending.pop() else {
                break;
            };
            if !self.handles.insert(handle.key()) {
                continue;
            }
            let copied = handle
                .level(self.solver)
                .is_none_or(|level| level > self.lim);
            match &handle {
                Held::Infer(v) if copied => self.telescope(&v.telescope),
                // A copied kind edge may name the binders of a retained neighbor in its frame.
                Held::FunKind(k) => self.telescope(&k.telescope),
                Held::Capability(c) if copied => self.telescope(&c.telescope),
                _ => {}
            }
            if copied {
                handle.walk_copy_records(self.solver, self);
            }
        }
    }
}

/// The definition's scope and the intervening binders a specialization enters.
#[derive(Clone)]
pub(crate) struct SpecializationScope {
    pub(crate) definition: Telescope,
    pub(crate) entered: Vec<crate::ccl::Name>,
}

impl SpecializationScope {
    pub(crate) fn telescope(&self) -> Telescope {
        self.definition.entered(self.entered.iter().cloned())
    }
}

/// The definition a copy reads and the scope its copy stands in.
#[derive(Clone, Default)]
pub(crate) enum FreshenScope {
    /// A copy that keeps its binders and scopes.
    #[default]
    Preserve,
    /// An operator template: all its binders belong to the template.
    Template { site: Telescope },
    /// An instance of a let definition, placed at the use.
    Instance {
        definition: Telescope,
        site: Telescope,
    },
    /// A specialization clone, placed at the definition with the binders its use entered.
    Specialization {
        scope: SpecializationScope,
        own_params: Rc<[crate::ccl::ty::TypeParamId]>,
    },
}

impl FreshenScope {
    fn definition(&self) -> Option<&Telescope> {
        match self {
            Self::Instance { definition, .. } => Some(definition),
            Self::Specialization { scope, .. } => Some(&scope.definition),
            Self::Preserve | Self::Template { .. } => None,
        }
    }

    /// A parameter has no original variable's telescope to inherit.
    fn parameter_telescope(&self) -> Telescope {
        match self {
            Self::Instance { site, .. } => site.clone(),
            Self::Specialization { scope, .. } => scope.telescope(),
            Self::Preserve | Self::Template { .. } => Telescope::empty(),
        }
    }

    fn own_params(&self) -> Option<Rc<[crate::ccl::ty::TypeParamId]>> {
        match self {
            Self::Specialization { own_params, .. } => Some(Rc::clone(own_params)),
            _ => None,
        }
    }
}

/// A parameter's replacement. An inferred family is a variable standing under its index
/// binders; the ordinary inferred type is the zero-binder case. A parameter that remains
/// abstract is represented by its rigid type parameter.
#[derive(Clone)]
pub(crate) enum ParameterValue {
    Rigid(Rc<crate::ccl::ty::TypeParam>),
    Inferred(Type),
    /// A parameter of the capability lattice. A rigid one also holds its opened identity.
    Clause {
        parameter: Option<Rc<crate::ccl::ty::TypeParam>>,
        variable: Rc<CapabilityVar>,
    },
}

impl ParameterValue {
    /// The direction of a parameter bounded by one of the clause kinds.
    pub(crate) fn clause_direction(bound: Option<&Type>) -> Option<bool> {
        match bound {
            Some(Type::Family { body, .. }) => Self::clause_direction(Some(body)),
            Some(Type::Nominal(decl, _)) if *decl == crate::ccl::nominal::effect() => Some(true),
            Some(Type::Nominal(decl, _)) if *decl == crate::ccl::nominal::context() => Some(false),
            _ => None,
        }
    }

    /// Open a rigid parameter at its own lattice. A clause variable holds the rigid capability
    /// and its declared exclusions, as a rigid type parameter holds its declared bounds.
    pub(crate) fn opened(
        solver: &mut Solver,
        param: Rc<crate::ccl::ty::TypeParam>,
        telescope: &Telescope,
    ) -> Self {
        let Some(of_causes) = Self::clause_direction(param.bound.as_ref()) else {
            return Self::Rigid(param);
        };
        Self::clause(solver, &param, of_causes, param.level(), telescope, true)
    }

    fn clause(
        solver: &mut Solver,
        param: &Rc<crate::ccl::ty::TypeParam>,
        of_causes: bool,
        level: Level,
        telescope: &Telescope,
        rigid: bool,
    ) -> Self {
        use crate::ccl::capabilities::{ClauseParam, LocatedCapability};
        let scope = telescope.entered(param.index_names().iter().cloned());
        let variable = CapabilityVar::fresh(solver, level, &scope);
        variable.set_open_input(solver, of_causes);
        let clause = ClauseParam::whole(Rc::clone(param), of_causes);
        if rigid {
            variable.record(
                solver,
                LocatedCapability {
                    item: Capability::Param(clause.clone()),
                    at: None,
                },
            );
        }
        clause.bound_variable(solver, &variable);
        Self::Clause {
            parameter: rigid.then(|| Rc::clone(param)),
            variable,
        }
    }

    pub(crate) fn capability(&self) -> Option<&Rc<CapabilityVar>> {
        match self {
            Self::Clause { variable, .. } => Some(variable),
            _ => None,
        }
    }

    pub(crate) fn clause_bounds(
        &self,
        declaration: &crate::ccl::ty::PolyParam,
        lookup: impl Fn(crate::ccl::ty::TypeParamId) -> Option<Rc<CapabilityVar>>,
    ) -> Vec<CapabilityPremise> {
        use crate::ccl::capabilities::{Blame, Upper};
        let Some(variable) = self.capability() else {
            return Vec::new();
        };
        let of_causes = Self::clause_direction(
            declaration
                .bound()
                .or_else(|| declaration.kind.family_bound()),
        )
        .expect("a clause declaration");
        let within = |owner, allowed, at: Option<_>| CapabilityPremise::Within {
            owner,
            upper: Upper {
                allowed: Capabilities::var(allowed),
                of_requires: !of_causes,
                of_causes,
                forbidden: Default::default(),
                blame: at.map_or(Blame::Signature(None), Blame::Bound),
            },
        };
        let bound = |(ty, at): &(Type, _)| {
            let Type::Param(other) = ty else {
                unreachable!("a clause subset bound names another clause parameter");
            };
            (
                lookup(other.id).expect("the earlier clause parameter is in scope"),
                *at,
            )
        };
        declaration
            .lower
            .iter()
            .map(bound)
            .map(|(lower, at)| within(lower, Rc::clone(variable), at))
            .chain(
                declaration
                    .upper
                    .iter()
                    .map(bound)
                    .map(|(upper, at)| within(Rc::clone(variable), upper, at)),
            )
            .collect()
    }

    pub(crate) fn rigid_parameter(&self) -> Option<&Rc<crate::ccl::ty::TypeParam>> {
        match self {
            Self::Rigid(param)
            | Self::Clause {
                parameter: Some(param),
                ..
            } => Some(param),
            _ => None,
        }
    }

    /// An ordinary parameter at an opened type, with no index binders.
    pub(crate) fn of_type(ty: Type) -> Self {
        match ty {
            Type::Param(param) => Self::Rigid(param),
            body => Self::Inferred(body),
        }
    }

    /// Read a parameter at its arguments. Inference suspends a family variable on the
    /// substitution from its own binders to these terms.
    pub(crate) fn apply(&self, solver: &mut Solver, args: Vec<Rc<HeldTerm>>) -> Type {
        match self {
            Self::Rigid(param) => {
                debug_assert_eq!(
                    param.arity,
                    args.len(),
                    "a parameter is applied to all its indices"
                );
                if args.is_empty() {
                    Type::Param(Rc::clone(param))
                } else {
                    Type::FamilyApp(crate::ccl::ty::FamilyApp::new(Rc::clone(param), args))
                }
            }
            Self::Inferred(family @ Type::Family { binders, .. }) => {
                let names: Vec<_> = binders
                    .iter()
                    .map(|(name, _)| name.clone().expect("an inferred family names each index"))
                    .collect();
                let body = crate::ccl::subst::family_at_names(solver, family, &names);
                let indices = names.iter().zip(binders.iter().map(|(_, ty)| ty));
                crate::ccl::subst::family_instance(solver, indices, args.iter())
                    .apply_type_in(solver, &body)
            }
            Self::Inferred(ty) => {
                assert!(args.is_empty(), "an ordinary parameter takes no arguments");
                ty.clone()
            }
            Self::Clause { .. } => unreachable!("a clause parameter is not a type family"),
        }
    }

    /// Bounds on the value of a parameter, at its index binders (none for an ordinary
    /// parameter). The caller has already instantiated the types the declaration states.
    pub(crate) fn bound_edges(
        &self,
        bounds: ParameterBounds,
        bound_at: Option<chl_parser::ast::Span>,
    ) -> Vec<SubtypeRequirement> {
        let ty = match self {
            Self::Inferred(ty) => ty,
            _ => unreachable!("a rigid parameter carries its declared bounds"),
        };
        let written = |lower, upper, at: Option<chl_parser::ast::Span>| {
            SubtypeRequirement::new(lower, upper)
                .at((None, at.map(crate::ccl::infer_var::Origin::Written)))
        };
        let mut edges = Vec::new();
        for (lower, at) in bounds.lower {
            edges.push(written(lower, ty.clone(), at));
        }
        for (upper, at) in bounds
            .upper
            .into_iter()
            .chain(bounds.bound.map(|ty| (ty, bound_at)))
        {
            edges.push(written(ty.clone(), upper, at));
        }
        edges
    }

    /// A zero-argument parameter's type. A family's body is not a type outside its binders.
    pub(crate) fn ordinary_type(&self) -> Option<Type> {
        match self {
            Self::Rigid(param)
            | Self::Clause {
                parameter: Some(param),
                ..
            } if param.arity == 0 => Some(Type::Param(Rc::clone(param))),
            Self::Inferred(ty) if !matches!(ty, Type::Family { .. }) => Some(ty.clone()),
            _ => None,
        }
    }
}

/// The types a parameter's kind and clause state, already read at the other parameters.
pub(crate) struct ParameterBounds {
    pub(crate) bound: Option<Type>,
    pub(crate) lower: Vec<(Type, Option<chl_parser::ast::Span>)>,
    pub(crate) upper: Vec<(Type, Option<chl_parser::ast::Span>)>,
}

impl ParameterBounds {
    pub(crate) fn mapped(
        bound: Option<&Type>,
        lower: &[(Type, Option<chl_parser::ast::Span>)],
        upper: &[(Type, Option<chl_parser::ast::Span>)],
        mut f: impl FnMut(&Type) -> Type,
    ) -> Self {
        let mut edges = |types: &[(Type, Option<chl_parser::ast::Span>)]| {
            types.iter().map(|(ty, at)| (f(ty), *at)).collect()
        };
        let lower = edges(lower);
        let upper = edges(upper);
        let bound = bound.map(f);
        Self {
            bound,
            lower,
            upper,
        }
    }
}

/// Cache for [`freshen_above`]: each original quantified variable maps to its
/// single fresh replacement so multiple occurrences share the same fresh var,
/// and each quantified channel-domain name ([`Type::ChanDom`]) maps to its
/// single fresh or re-emission-supplied name.
#[derive(Default)]
pub struct FreshenCache {
    /// Inference variables this freshening minted. Other variables keep their witness scopes.
    allocations: super::state::InferenceAllocations,
    /// The definition's binders and the copy's placement.
    scope: FreshenScope,
    /// Each solver handle this freshening copied, by the original's key, with its copy: an
    /// inference, barrier, kind or capability variable, an ordering requirement, a trait
    /// obligation ([`HeldKey`]). Every kind is copied once per freshening and the same copy is
    /// read wherever the original is, so two uses of one generalized definition are
    /// constrained apart: a kind forced to `Data` at one use stays open at another, and a
    /// `String` use of `λ 𝑥 → 𝑥 + 1` does not narrow the `Int` use's obligation. A copy is
    /// recorded before the original's state is copied into it, so a cycle reaches the copy.
    copies: HashMap<HeldKey, CopyEntry>,
    /// Original quantified channel-domain name → its instance name. Re-emission supplies
    /// the names of result channels already minted by the use that it specializes.
    chan_doms: HashMap<crate::ccl::Name, crate::ccl::Name>,
    /// A witness binder's name in this copy.
    ///
    /// A kind variable's binders are quantified with it: they are the scope its edges
    /// rename into (`src/ccl/design/type-inference.md`, "A consumer's binders are a scope,
    /// not a name"), and the references naming them live in the bounds this freshening
    /// copies. Carrying a reference across without the rename leaves the copy's bounds
    /// spelling the definition's binder. Written sums use the same correspondence for
    /// their binders, ranges and the parts of the function that read them.
    witnesses: HashMap<WitnessId, WitnessId>,
    witness_revision: u64,
    /// Original type parameter → what this copy stands it at
    /// (`src/ccl/design/type-parameters.md`, "Instantiation" and "Specialization").
    ///
    /// Instantiation maps each parameter above the cutoff to a fresh variable at the
    /// use's level, which the use then bounds. A specialization clone maps the
    /// specialized binding's own parameters, the ones at the cutoff's next level, to
    /// fresh variables its pin ties to the use's types; a parameter deeper than that
    /// belongs to a definition nested in the clone, which stays generic, so it is
    /// re-minted as a new parameter.
    params: HashMap<crate::ccl::ty::TypeParamId, (Rc<crate::ccl::ty::TypeParam>, ParameterValue)>,
    declarations: HashMap<crate::ccl::ty::TypeParamId, (Rc<PolyType>, usize)>,
    projected_families: HashMap<crate::ccl::ty::TypeParamId, usize>,
    type_bindings: HashMap<crate::ccl::ty::TypeParamId, TypeParameterBinding>,
    result_barriers: HashMap<crate::ccl::ty::TypeParamId, Rc<[crate::ccl::Name]>>,
    /// Obligation copies reset because their assumptions named the specialized definition's
    /// own type parameters. They resolve once the pin delivers the use's types.
    pub reset_obligations: Vec<Rc<TraitObligation>>,
    /// The use an instantiation or a specialization clone is made for, where each copy of an
    /// ordering requirement is reported (`docs/chl-spec.md`, "Conditional ordering
    /// requirements"). `None` for a copy no use makes.
    site: Option<InstantiationSite>,
    /// The assumptions in scope at that use: each copy of a trait obligation or an ordering
    /// requirement made for the use is answered under them too, its instantiation's and its
    /// specialization's alike.
    use_assumptions: Vec<Rc<TraitRequirement>>,
    /// An operator scheme's Pi binder → the name this instantiation gives it.
    binders: crate::ccl::scope::Renames,
    rename_work: Option<crate::ccl::scope::RenameWork>,
    /// Binders already at the use, either in its arguments or minted by this copy.
    instance_binders: std::collections::HashSet<crate::ccl::Name>,
    /// Ordering operand construction must register its proof before the facts it reaches are
    /// installed. Nested operands share the pending installation plan.
    ordering_instances: HashMap<u32, Rc<OrderingIdentity>>,
    assembling_orderings: Vec<HeldKey>,
    deferred_records: CopyPlan,
    deferred_installation: std::collections::VecDeque<Rc<InferVar>>,
    installing: bool,
    binder_plan: Option<crate::ccl::names::NameMintMark>,
    /// The source inventory includes the parameters of nested definitions
    /// as well as the outer scheme's explicit declarations.
    source_parameters: std::collections::HashSet<crate::ccl::ty::TypeParamId>,
    copied_telescopes: crate::ccl::infer_var::CopiedTelescopes,
    policy: Option<CopyPolicy>,
    held_copies: HeldCopies,
    held_levels: super::levels::HeldLevels,
    capability_unions: crate::ccl::capabilities::CopiedCapabilityUnions,
}

enum CopyEntry {
    Minting,
    Minted(Held),
    Installing(Held),
    Installed(Held),
}
impl CopyEntry {
    fn held(&self) -> Option<&Held> {
        match self {
            Self::Minting => None,
            Self::Minted(held) | Self::Installing(held) | Self::Installed(held) => Some(held),
        }
    }
}

impl FreshenCache {
    pub fn new() -> Self {
        Self::default()
    }

    pub(crate) fn for_specialization(
        scope: SpecializationScope,
        own_params: Rc<[crate::ccl::ty::TypeParamId]>,
        site: InstantiationSite,
    ) -> Self {
        Self {
            scope: FreshenScope::Specialization { scope, own_params },
            site: Some(site),
            ..Self::new()
        }
    }

    fn use_at(&self) -> Option<NodeId> {
        self.site.as_ref().map(|site| site.node)
    }

    fn instantiated_raise(&self, raised: &Raised, ty: Type) -> Raised {
        match &self.site {
            Some(site) => Raised {
                site: raised.site,
                instance: site.instantiate(&raised.instance),
                ty,
            },
            None => raised.instantiated(ty, None),
        }
    }

    /// The fresh replacement re-emission binds in the source declaration. Clause positions
    /// have not been emitted yet: allocate their parameter rather than copying a recorded
    /// capability graph, which is what graph freshening does for those positions.
    pub(crate) fn specialization_parameter(
        &mut self,
        solver: &mut Solver,
        cutoff: Level,
        target: FreshenLevel,
        param: &Rc<crate::ccl::ty::TypeParam>,
    ) -> ParameterValue {
        Copying::with(solver, cutoff, target, self, |solver, copying| {
            if let Some(value) = copying.cache.params.get(&param.id) {
                return value.1.clone();
            }
            if let Some(of_causes) = ParameterValue::clause_direction(param.bound.as_ref()) {
                copying.cache.instantiate_clause_parameter(
                    solver,
                    target.level_of(param.level()),
                    param,
                    of_causes,
                )
            } else {
                copying.parameter(solver, param)
            }
        })
    }

    fn instantiate_clause_parameter(
        &mut self,
        solver: &mut Solver,
        level: Level,
        param: &Rc<crate::ccl::ty::TypeParam>,
        of_causes: bool,
    ) -> ParameterValue {
        let value = ParameterValue::clause(
            solver,
            param,
            of_causes,
            level,
            &self.scope.parameter_telescope(),
            false,
        );
        let previous = self
            .params
            .insert(param.id, (Rc::clone(param), value.clone()));
        debug_assert!(previous.is_none());
        value
    }

    #[cfg(test)]
    fn parameter_copy(&self, param: crate::ccl::ty::TypeParamId) -> Option<Type> {
        self.params
            .get(&param)
            .and_then(|(_, value)| value.ordinary_type())
    }

    fn enter(&mut self, policy: CopyPolicy) {
        assert_eq!(
            *self.policy.get_or_insert(policy),
            policy,
            "one freshening cache has one solver, cutoff and level placement"
        );
    }

    fn plan_binders(
        &mut self,
        solver: &Solver,
        lim: Level,
        roots: impl FnOnce(&mut BinderInventory<'_>),
    ) {
        if self.scope.definition().is_none() {
            return;
        }
        let inventory = BinderInventory::of(solver, lim, roots);
        assert!(
            self.binder_plan.is_none(),
            "one definition copy has one immutable binder plan"
        );
        let mark = crate::ccl::names::NameMintMark::now();
        self.instance_renames(inventory.names);
        if matches!(self.scope, FreshenScope::Instance { .. }) {
            self.source_parameters = inventory.parameters;
            for w in inventory.sum_names {
                self.reserve_sum_witness(w);
            }
        }
        self.binder_plan = Some(mark);
    }

    fn definition_renames(&self) -> Option<&crate::ccl::scope::Renames> {
        (self.binder_plan.is_some() && !self.binders.is_empty()).then_some(&self.binders)
    }

    /// The telescope of a copied variable, under the names its instance binds.
    pub(crate) fn copied_telescope(&mut self, original: &Telescope) -> Telescope {
        if self.binder_plan.is_none() {
            return self.remap_telescope(original);
        }
        if let Some(copy) = self.copied_telescopes.get(original) {
            return copy;
        }
        let copy = self.remap_telescope(original);
        self.copied_telescopes.record(original, &copy);
        copy
    }

    fn remap_telescope(&mut self, original: &Telescope) -> Telescope {
        match self.scope.clone() {
            FreshenScope::Preserve => original.clone(),
            FreshenScope::Template { site } => {
                let mut template: Vec<_> = original.iter().cloned().collect();
                template.reverse();
                template
                    .into_iter()
                    .fold(site, |t, n| t.extended(self.binder_name(&n)))
            }
            FreshenScope::Instance { definition, site } => {
                site.entered_from_as(original, |n| self.definition_name(&definition, n))
            }
            FreshenScope::Specialization { scope, .. } => {
                let mut entries: Vec<_> = original
                    .iter()
                    .map(|n| self.definition_name(&scope.definition, n))
                    .collect();
                entries.reverse();
                entries
                    .into_iter()
                    .fold(Telescope::empty(), |t, n| t.extended(n))
                    .entered(scope.entered)
            }
        }
    }

    fn instantiate_kind_parameter(
        &mut self,
        solver: &mut Solver,
        level: Level,
        formal: &Rc<FunKindVar>,
    ) -> Rc<FunKindVar> {
        if let Some(copy) = self.copy_of(formal) {
            return copy;
        }
        if !formal.is_quantified() {
            return Rc::clone(formal);
        }
        let owner = formal
            .binders_of()
            .map(|k| self.instantiate_kind_parameter(solver, level, k));
        let telescope = self.copied_telescope(&formal.telescope);
        let copy = formal.instantiate_quantified(solver, level, telescope, owner);
        self.record_copy(formal, Rc::clone(&copy));
        for (i, name) in formal.named_binder_ids(solver).into_iter().enumerate() {
            self.record_witness(name, copy.binder_id_at(solver, i));
        }
        copy
    }

    fn reserve_sum_witness(&mut self, from: WitnessId) {
        if !self.witnesses.contains_key(&from) {
            self.record_witness(
                from,
                WitnessId(crate::ccl::infer_var::fresh_witness_binder_id()),
            );
        }
    }

    fn record_witness(&mut self, from: WitnessId, to: WitnessId) {
        if self.witnesses.insert(from, to) != Some(to) {
            self.witness_revision += 1;
        }
    }

    fn definition_name(
        &mut self,
        definition: &Telescope,
        name: &crate::ccl::Name,
    ) -> crate::ccl::Name {
        if is_definition_binder(definition, name) {
            self.binder_name(name)
        } else {
            name.clone()
        }
    }

    /// This freshening's copy of `original`, if it has made one.
    pub fn copy_of<K: HeldKind + Clone>(&self, original: &K) -> Option<K> {
        self.copies
            .get(&original.held_key())
            .and_then(CopyEntry::held)
            .and_then(K::from_held)
            .cloned()
    }

    /// Record `copy` as this freshening's copy of `original`.
    fn record_copy<K: HeldKind>(&mut self, original: &K, copy: K) {
        let previous = self
            .copies
            .insert(original.held_key(), CopyEntry::Installed(copy.into_held()));
        assert!(
            previous.is_none(),
            "{:?} was copied twice by one freshening: a copy is registered before anything is \
             freshened from its original, so a cycle back to the original finds it",
            original.held_key(),
        );
    }

    /// Each copy of one kind of handle, by its original's key.
    pub fn copies<K: HeldKind + Clone>(&self) -> impl Iterator<Item = (HeldKey, K)> + '_ {
        self.copies
            .iter()
            .filter_map(|(key, entry)| K::from_held(entry.held()?).map(|k| (*key, k.clone())))
    }

    /// The name a copied function, dependent-tuple or family binder `n` takes in this copy. An
    /// operator scheme's template binds every binder it names, so each is named afresh. A
    /// definition's copy names afresh only the definition's own binders
    /// ([`is_definition_binder`]), as it does in telescopes and substitutions: a label naming a
    /// binder bound outside the definition stays the one variables and substitutions read.
    fn label_name(&mut self, n: &crate::ccl::Name) -> crate::ccl::Name {
        if matches!(&self.scope, FreshenScope::Template { .. }) {
            return self.binder_name(n);
        }
        let definition = self.scope.definition().cloned();
        definition.map_or_else(|| n.clone(), |site| self.definition_name(&site, n))
    }

    /// The renames this instance owes `names`: each of the definition's binders among them, to
    /// the name this instance gives it ([`is_definition_binder`]). Empty for a freshening that
    /// keeps its definition's names.
    fn instance_renames(
        &mut self,
        names: impl IntoIterator<Item = crate::ccl::Name>,
    ) -> crate::ccl::scope::Renames {
        let Some(site) = self.scope.definition().cloned() else {
            return crate::ccl::scope::Renames::new();
        };
        let owed: Vec<crate::ccl::Name> = names
            .into_iter()
            .filter(|n| is_definition_binder(&site, n) && !self.names_instance_binder(n))
            .collect();
        owed.into_iter()
            .filter_map(|n| {
                let to = self.binder_name(&n);
                (n != to).then_some((n, to))
            })
            .collect()
    }

    /// Substituting a call's argument in a premise can introduce names
    /// from the caller. Like the binders minted by this copy, they already
    /// stand in the instance's scope.
    fn names_instance_binder(&self, n: &crate::ccl::Name) -> bool {
        self.instance_binders.contains(n)
            || matches!(&self.scope, FreshenScope::Instance { site, .. } if site.contains(n))
    }

    /// `item` with each of the copied definition's own binders it names under this copy's name
    /// for it ([`Self::instance_renames`]).
    fn renamed_capability(&mut self, item: &Capability) -> Capability {
        let names = item.mentioned_names();
        let renames = self.instance_renames(names);
        if renames.is_empty() {
            return item.clone();
        }
        item.renamed(&|n| renames.get(n).cloned().unwrap_or_else(|| n.clone()))
    }

    /// `key` with the copied definition's own binder it names under this copy's name for it
    /// ([`Self::instance_renames`]).
    fn renamed_key(
        &mut self,
        key: &crate::ccl::place::EvaluatedKey,
    ) -> crate::ccl::place::EvaluatedKey {
        use crate::ccl::place::EvaluatedKey;
        match key {
            EvaluatedKey::Value(name) => {
                let renames = self.instance_renames([name.clone()]);
                EvaluatedKey::Value(renames.get(name).cloned().unwrap_or_else(|| name.clone()))
            }
            other => other.clone(),
        }
    }

    /// A definition copy names only the binders registered by its source inventory. Opening a
    /// body can introduce names not in that inventory; those names already stand in the copy.
    /// A template (which has no definition inventory) assigns names at first use.
    fn binder_name(&mut self, n: &crate::ccl::Name) -> crate::ccl::Name {
        if n.is_clause_index() || self.names_instance_binder(n) {
            return n.clone();
        }
        if let Some(to) = self.binders.get(n) {
            return to.clone();
        }
        if let Some(mark) = self.binder_plan {
            assert!(
                mark.minted_after(n),
                "the source binder {n:?} was absent from the definition's copy inventory"
            );
            return n.clone();
        }
        let to = crate::ccl::Name::fresh_like(n);
        self.instance_binders.insert(to.clone());
        self.binders.insert(n.clone(), to.clone());
        to
    }
}

/// A unique name in a definition's state is either captured from its enclosing scope or
/// introduced by the definition (including bindings in a type it constructs). The bound
/// scope invariant excludes other free lexical names. Element and de Bruijn references
/// do not identify bindings; raw names are not re-minted.
fn is_definition_binder(site: &Telescope, n: &crate::ccl::Name) -> bool {
    matches!(
        n,
        crate::ccl::Name::Unique { .. } | crate::ccl::Name::Synthetic { .. }
    ) && !site.contains(n)
}

/// The level [`freshen_above`] assigns to each fresh variable it mints.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FreshenLevel {
    /// Mint every fresh variable at this one level. Use-site instantiation
    /// wants the copy to live at the *use's* level so it integrates with that
    /// site's constraints.
    At(Level),
    /// Mint each fresh variable at its *original* variable's level, preserving
    /// the relative level structure. Per-type specialization
    /// (`infer::solve::specialize_use`) wants this: a definition may
    /// contain nested generalized `let`s whose deeper levels must survive, or
    /// the inner generalization stops being recognized.
    Preserve,
}

impl FreshenLevel {
    /// The level a fresh copy of something at `original` is minted at.
    pub fn level_of(self, original: Level) -> Level {
        match self {
            FreshenLevel::At(level) => level,
            FreshenLevel::Preserve => original,
        }
    }
}

/// Freshen a function's kind at instantiation. A variable at or below `lim` belongs to the
/// enclosing scope and is shared. A variable above `lim` is copied through
/// [`copy_var`]. Concrete kinds keep their form, with a sum's candidate
/// types freshened through the same cache.
fn freshen_fun_kind(
    solver: &mut Solver,
    fun_kind: &FunKind,
    lim: Level,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> FunKind {
    Copying::with(solver, lim, target, cache, |solver, copying| {
        super::transport::transport_fun_kind(solver, fun_kind, Side::Both, copying)
    })
}

/// `r` as this freshening copies it ([`super::transport::transport_requirement`]).
fn freshen_requirement(
    solver: &mut Solver,
    lim: Level,
    r: &Requirement,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Requirement {
    Copying::with(solver, lim, target, cache, |solver, copying| {
        super::transport::transport_requirement(solver, r, copying)
    })
}

/// Written binders need identities before any of the premise's types can read them.
fn name_written_binders(r: &TraitRequirement) -> Option<Vec<crate::ccl::Name>> {
    r.binders.iter().any(|(name, _)| name.is_raw()).then(|| {
        r.binders
            .iter()
            .map(|(name, _)| {
                if name.is_raw() {
                    crate::ccl::Name::fresh_like(name)
                } else {
                    name.clone()
                }
            })
            .collect()
    })
}

/// Copy a trait premise with the lexical binders its instantiated types read.
fn freshen_trait_requirement(
    solver: &mut Solver,
    lim: Level,
    r: &TraitRequirement,
    target: FreshenLevel,
    cache: &mut FreshenCache,
    renames: &InstanceNames,
    written_binders: Option<&[crate::ccl::Name]>,
) -> TraitRequirement {
    let named;
    let r = if let Some(names) = written_binders {
        // Family applications in the premise create solver variables under the
        // argument's binders. Give written binders a scope before transporting them.
        let _g = cache.use_at().map(|node_id| {
            crate::ccl::provenance::enter(
                node_id,
                "infer.quantified_requirement",
                crate::ccl::provenance::Nature::Machinery,
            )
        });
        named = r.with_binders_named(solver, names);
        &named
    } else {
        r
    };
    let mut r = r.map_types(|ty| {
        let mut ty = freshen_above(solver, lim, ty, target, cache);
        renames.apply(solver, &mut ty, &cache.binders);
        ty
    });
    for name in r
        .terms
        .iter_mut()
        .chain(r.binders.iter_mut().map(|(name, _)| name))
    {
        if let Some(actual) = cache.binders.get(name) {
            *name = actual.clone();
        }
    }
    if let Some(output) = &mut r.output_refinement {
        for operand in &mut output.operands {
            renames.rename_held(operand, &cache.binders);
        }
    }
    for (name, domain) in &r.binders {
        solver
            .binder_domains
            .entry(name.clone())
            .or_insert_with(|| domain.clone());
    }
    r
}

/// A new copy of `r`, an ordering requirement, over its positions, source and capabilities
/// as this freshening copies them ([`freshen_held`]).
fn copy_ordering(
    solver: &mut Solver,
    lim: Level,
    r: &Requirement,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Requirement {
    let order = r
        .ordering()
        .expect("an ordering handle holds an ordering requirement");
    let iter = order
        .iter
        .as_ref()
        .map(|t| freshen_above(solver, lim, t, target, cache));
    let positions = freshen_above(solver, lim, &order.positions, target, cache);
    let capabilities = Copying::with(solver, lim, target, cache, |solver, copying| {
        super::transport::transport_capabilities(solver, &order.capabilities, Side::Both, copying)
    });
    let names = InstanceNames::new();
    let assumptions = order
        .assumptions(solver)
        .iter()
        .map(|r| {
            Rc::new(freshen_trait_requirement(
                solver,
                lim,
                r,
                target,
                cache,
                &names,
                name_written_binders(r).as_deref(),
            ))
        })
        .collect();
    let (node, source) = cache
        .use_at()
        .map_or((order.node, order.source), |at| (at, at));
    let copy = Requirement::orderable_if_required_by(
        solver,
        positions,
        capabilities,
        node,
        source,
        iter,
        assumptions,
    );
    let copy = match cache.use_at() {
        Some(_) => copy.at_use(),
        None => copy,
    };
    // What the original's run has decided of it, the copy holds too.
    if let Some(decision) = order.decision(solver) {
        copy.ordering()
            .expect("a copy of an ordering requirement is one")
            .decide(solver, decision);
    }
    // Instantiation copies are checked after emission (`InferCtx::check_loop_orders`).
    // Specialization copies are made after that check and decided when settling.
    if cache.use_at().is_some() {
        if !matches!(cache.scope, FreshenScope::Specialization { .. }) {
            copy.record(solver);
        }
        copy.ordering()
            .expect("a copy of an ordering requirement is one")
            .assume_more(solver, cache.use_assumptions.iter().cloned());
    }
    cache.record_copy(r, copy.clone());
    copy
}

/// Instantiate the operands of a proof reference. Its identity was
/// allocated from the declaration before any payload was transported.
fn instantiate_ordering_view(
    solver: &mut Solver,
    lim: Level,
    r: &Requirement,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Requirement {
    let order = r.ordering().expect("ordering view");
    let identity = Rc::clone(
        cache
            .ordering_instances
            .get(&order.id)
            .expect("a quantified ordering has a declared proof identity"),
    );
    let positions = freshen_above(solver, lim, &order.positions, target, cache);
    let iter = order
        .iter
        .as_ref()
        .map(|t| freshen_above(solver, lim, t, target, cache));
    let capabilities = Copying::with(solver, lim, target, cache, |solver, copying| {
        super::transport::transport_capabilities(solver, &order.capabilities, Side::Both, copying)
    });
    let capabilities =
        instantiate_effect_read(solver, lim, target, cache, Some(order), capabilities);
    let names = InstanceNames::new();
    let assumptions = order
        .assumptions
        .iter()
        .map(|r| {
            Rc::new(freshen_trait_requirement(
                solver,
                lim,
                r,
                target,
                cache,
                &names,
                name_written_binders(r).as_deref(),
            ))
        })
        .collect();
    let at = cache.use_at().expect("a scheme proof belongs to a use");
    r.instantiated_ordering_view(&identity, at, positions, capabilities, iter, assumptions)
}

/// Restore the provided set of an effect expression after substituting its
/// parameters. It has no accepting port: a read cannot supply argument evidence.
fn instantiate_effect_read(
    solver: &mut Solver,
    lim: Level,
    target: FreshenLevel,
    cache: &mut FreshenCache,
    order: Option<&crate::ccl::capabilities::OrderableIfRequiredBy>,
    capabilities: Capabilities,
) -> Capabilities {
    let Some(set) = capabilities.known_set() else {
        return capabilities;
    };
    if set.params.is_empty() {
        return capabilities;
    }
    let definition = cache.scope.definition().cloned().unwrap_or_default();
    let mut telescope = cache.copied_telescope(&definition);
    if let Some(order) = order {
        telescope = order.effect_scope(&telescope);
    }
    let mut closed = Vec::new();
    set.for_each_key_name(|name| {
        if name.pi_bound_index().is_some() {
            closed.push(name.clone());
        }
    });
    let telescope = telescope.entered(closed);
    instantiate_read(
        solver,
        target.level_of(lim + 1),
        &telescope,
        cache,
        set.items().filter(Capability::of_causes),
    )
}

/// A read has one provided set, with the same sources as the function
/// clauses that name these parameters.
fn instantiate_read(
    solver: &mut Solver,
    level: Level,
    telescope: &Telescope,
    cache: &FreshenCache,
    items: impl Iterator<Item = Capability>,
) -> Capabilities {
    let provided = CapabilityVar::fresh(solver, level, telescope);
    for item in items {
        if let Capability::Param(param) = item {
            let source = cache.params[&param.param.id]
                .1
                .capability()
                .expect("a capability read names a declared clause parameter");
            param.link_to(solver, source, &provided);
        } else {
            provided.record(
                solver,
                crate::ccl::capabilities::LocatedCapability { item, at: None },
            );
        }
    }
    provided.define_direction(solver, false);
    provided.define_direction(solver, true);
    Capabilities::var(provided)
}

fn instantiate_capability_scheme(
    solver: &mut Solver,
    lim: Level,
    poly: &PolyType,
    argument: Option<&crate::ccl::Expr>,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> CapabilityScheme {
    use crate::ccl::capabilities::LocatedCapability;
    let mut out = CapabilityScheme::default();
    for p in &poly.capability_scheme.premises {
        let instance = match p {
            CapabilityPremise::Catchable { input, catch } => {
                let input = if let Some(var) = input.provided_var() {
                    Capabilities::var(freshen_handle(solver, lim, var, target, cache))
                } else {
                    let input = match argument {
                        Some(arg) => input.at_argument(arg),
                        None => input.clone(),
                    };
                    instantiate_effect_read(solver, lim, target, cache, None, input)
                };
                CapabilityPremise::Catchable {
                    input,
                    catch: freshen_catch(solver, lim, catch, target, cache),
                }
            }
            CapabilityPremise::Contains { owner, value } => {
                let owner = freshen_handle(solver, lim, owner, target, cache);
                let item = freshen_capability_item(solver, lim, value.item.clone(), target, cache);
                if let Capability::Param(param) = &item
                    && let Some((_, value)) = cache.params.get(&param.param.id)
                    && let Some(source) = value.capability()
                {
                    if owner.uid == source.uid
                        && param.except.is_empty()
                        && param.catches.is_none()
                        && param.argument_transport(false).is_none()
                    {
                        continue;
                    }
                    param.read_flows(solver, source, &owner, |_, flow| {
                        out.premises.push(CapabilityPremise::Flows(flow));
                    });
                    continue;
                } else {
                    CapabilityPremise::Contains {
                        owner,
                        value: LocatedCapability { item, at: value.at },
                    }
                }
            }
            CapabilityPremise::Within { owner, upper } => CapabilityPremise::Within {
                owner: freshen_handle(solver, lim, owner, target, cache),
                upper: freshen_upper(solver, lim, upper, target, cache),
            },
            CapabilityPremise::Flows(flow) => {
                CapabilityPremise::Flows(freshen_capability_flow(solver, lim, flow, target, cache))
            }
            CapabilityPremise::OpenInput(owner) => {
                CapabilityPremise::OpenInput(freshen_handle(solver, lim, owner, target, cache))
            }
            CapabilityPremise::Defined { owner, of_causes } => CapabilityPremise::Defined {
                owner: freshen_handle(solver, lim, owner, target, cache),
                of_causes: *of_causes,
            },
            CapabilityPremise::InputProxy { source, proxy } => CapabilityPremise::InputProxy {
                source: freshen_handle(solver, lim, source, target, cache),
                proxy: freshen_handle(solver, lim, proxy, target, cache),
            },
            CapabilityPremise::TraitEffect {
                owner,
                premise,
                assoc,
            } => CapabilityPremise::TraitEffect {
                owner: freshen_handle(solver, lim, owner, target, cache),
                premise: *premise,
                assoc: *assoc,
            },
        };
        out.premises.push(instance);
    }
    for r in poly.ordering_declarations() {
        let r = instantiate_ordering_view(solver, lim, r, target, cache);
        r.ordering()
            .unwrap()
            .assume_more(solver, cache.use_assumptions.iter().cloned());
        out.orderings.push(r);
    }
    out.map_types(|t| instance_type(solver, t, &cache.binders))
}

fn freshen_upper(
    solver: &mut Solver,
    lim: Level,
    upper: &crate::ccl::capabilities::Upper,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> crate::ccl::capabilities::Upper {
    use crate::ccl::capabilities::{Blame, CapabilitySource};
    let mut upper = upper.clone();
    if let Blame::NestedTransaction { used_at, .. } = &mut upper.blame {
        *used_at = None;
    }
    upper.allowed = if let Some(set) = upper.allowed.known_set() {
        let mut set =
            set.map_items(|item| freshen_capability_item(solver, lim, item.owned(), target, cache));
        let sources = std::mem::take(&mut set.vars);
        for source in sources.values() {
            let var = freshen_handle(solver, lim, &source.var, target, cache);
            CapabilitySource::insert(&mut set.vars, &var, source.at_position);
        }
        Capabilities::known(set)
    } else {
        Copying::with(solver, lim, target, cache, |solver, copying| {
            super::transport::transport_capabilities(solver, &upper.allowed, Side::Both, copying)
        })
    };
    upper.forbidden = upper
        .forbidden
        .into_iter()
        .map(|effect| {
            let Capability::Causes(effect) =
                freshen_capability_item(solver, lim, Capability::Causes(effect), target, cache)
            else {
                unreachable!("an effect stays an effect")
            };
            effect
        })
        .collect();
    upper
}

fn freshen_catch(
    solver: &mut Solver,
    lim: Level,
    catch: &crate::ccl::capabilities::Catch,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Rc<crate::ccl::capabilities::Catch> {
    let clauses = catch
        .clauses()
        .iter()
        .map(|t| freshen_above(solver, lim, t, target, cache))
        .collect();
    Rc::new(catch.instantiated(clauses))
}

/// `filter`, an edge of a copied capability variable's, as the copy's edge: it waits on the
/// copy's kind, catches at the copy's types, and states or takes away the copy's capabilities.
fn freshen_filter(
    solver: &mut Solver,
    lim: Level,
    mut filter: Filter,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Filter {
    if let Some(kind) = &filter.when_data {
        filter.when_data = Some(freshen_handle(solver, lim, kind, target, cache));
    }
    if let Some(catch) = &filter.catches {
        filter.catches = Some(freshen_catch(solver, lim, catch, target, cache));
    }
    filter.stated = filter
        .stated
        .into_iter()
        .map(|item| freshen_capability_item(solver, lim, item, target, cache))
        .collect();
    filter.except = filter
        .except
        .into_iter()
        .map(|item| freshen_capability_item(solver, lim, item, target, cache))
        .collect();
    filter.discharges = filter
        .discharges
        .into_iter()
        .map(|r| {
            let r = freshen_requirement(solver, lim, &r, target, cache);
            let Capability::Requires(r) = cache.renamed_capability(&Capability::Requires(r)) else {
                unreachable!("a discharged requirement stays a requirement")
            };
            r
        })
        .collect();
    if let Some(keys) = &filter.keys {
        filter.keys = Some(Rc::new(keys.renamed(|key| cache.renamed_key(key))));
    }
    filter
}

/// A stored capability at the names and types of its instance, including its exclusions.
fn freshen_capability_item(
    solver: &mut Solver,
    lim: Level,
    item: Capability,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Capability {
    use crate::ccl::capabilities::Effect;
    match item {
        Capability::Requires(r) => {
            let copy = freshen_requirement(solver, lim, &r, target, cache);
            cache.renamed_capability(&Capability::Requires(copy))
        }
        Capability::Causes(Effect::Raise(raised)) => {
            let ty = freshen_above(solver, lim, &raised.ty, target, cache);
            Capability::Causes(Effect::Raise(cache.instantiated_raise(&raised, ty)))
        }
        Capability::Every(mut top) => {
            top.except = top
                .except
                .into_iter()
                .map(|item| freshen_capability_item(solver, lim, item, target, cache))
                .collect();
            Capability::Every(top)
        }
        Capability::Param(mut param) => {
            for argument in param.arguments.iter_mut().flatten() {
                *argument = cache.renamed_key(argument);
            }
            param.map_catch_types(|ty| freshen_above(solver, lim, ty, target, cache));
            param.except = param
                .except
                .into_iter()
                .map(|item| freshen_capability_item(solver, lim, item, target, cache))
                .collect();
            Capability::Param(param)
        }
        item => cache.renamed_capability(&item),
    }
}

/// A copy of a capability variable carries its own capabilities, its edges and its bounds.
/// `chain` freshened step by step: each variable it leaves, and each edge's filter.
fn freshen_capability_flow(
    solver: &mut Solver,
    lim: Level,
    flow: &CapabilityFlow,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> CapabilityFlow {
    CapabilityFlow {
        source: freshen_handle(solver, lim, &flow.source, target, cache),
        target: freshen_handle(solver, lim, &flow.target, target, cache),
        filter: freshen_filter(solver, lim, flow.filter.clone(), target, cache),
    }
}

fn freshen_chain(
    solver: &mut Solver,
    lim: Level,
    chain: &crate::ccl::capabilities::Chain,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> crate::ccl::capabilities::Chain {
    let mut steps = Vec::new();
    for (source, filter, key_scope) in crate::ccl::capabilities::chain_steps(chain) {
        let source = freshen_handle(solver, lim, &source, target, cache);
        let filter = freshen_filter(solver, lim, filter, target, cache);
        steps.push((source, filter, cache.copied_telescope(&key_scope)));
    }
    crate::ccl::capabilities::chain_of(steps)
}

fn freshen_guard(
    solver: &mut Solver,
    lim: Level,
    guard: &crate::ccl::capabilities::Guard,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> crate::ccl::capabilities::Guard {
    guard.with_steps(freshen_chain(solver, lim, guard.steps(), target, cache))
}

impl Copied for Capabilities {
    fn copy_fixed(
        _solver: &mut Solver,
        _lim: Level,
        _original: &Rc<CapabilityVar>,
        _telescope: &Telescope,
        _target: FreshenLevel,
        _cache: &mut FreshenCache,
        _plan: &mut CopyPlan,
    ) -> Self::Fixed {
        Default::default()
    }

    fn copy_recorded(
        solver: &mut Solver,
        lim: Level,
        original: &Rc<CapabilityVar>,
        copy: &Rc<CapabilityVar>,
        target: FreshenLevel,
        cache: &mut FreshenCache,
    ) {
        let open = original.open_input(solver);
        copy.set_open_input(solver, open);

        for capability in original.own(solver) {
            if let Some(capability) = copied_capability(solver, lim, capability, target, cache) {
                copy.record(solver, capability);
            }
        }
        // A copy carries the actual upper relation, including its allowed
        // variable; the bound is not opened at a use.
        for upper in original.uppers(solver) {
            let upper = freshen_upper(solver, lim, &upper, target, cache);
            copy.bound_above(solver, upper);
        }
        // **The copy carries what the original stores, freshened**, as a type variable's copy
        // carries its bounds: each edge to the copy of the variable at its other end, or to that
        // variable where it stays, and what was pushed into the original. Edges between copies
        // carry their recorded delivery. An edge to an enclosing target is related at both ends.
        //
        // Only a variable at the original's level or deeper pushes into it, so whatever was
        // pushed came from variables this freshening copies too: each pushed capability is
        // freshened as its variable's copy freshens it as its own, and what that copy would push
        // is what arrives. A copy is not a written hole ([`CapabilityVar::mark_hole`]), so no hole
        // reaching the original reaches the copy.
        let incoming: Vec<_> = original
            .incoming_chains(solver)
            .into_iter()
            .map(|(source, chain)| {
                (
                    freshen_handle(solver, lim, &source, target, cache),
                    freshen_chain(solver, lim, &chain, target, cache),
                )
            })
            .collect();
        let mut shared_targets = Vec::new();
        let out = original
            .out_edges(solver)
            .into_iter()
            .map(|(sink, chain)| {
                let target_sink = freshen_handle(solver, lim, &sink, target, cache);
                if Rc::ptr_eq(&sink, &target_sink) {
                    shared_targets.push(sink);
                }
                let chain = freshen_chain(solver, lim, &chain, target, cache);
                (target_sink, chain)
            })
            .collect();
        let mut pushed = Vec::new();
        for entry in original.pushed(solver) {
            use crate::ccl::capabilities::Pushed;
            let entry = match entry {
                Pushed::Item(capability, guard) => {
                    let Some(capability) =
                        copied_capability(solver, lim, capability, target, cache)
                    else {
                        continue;
                    };
                    Pushed::Item(
                        capability,
                        freshen_guard(solver, lim, &guard, target, cache),
                    )
                }
                Pushed::Open(v, guard) => Pushed::Open(
                    freshen_handle(solver, lim, &v, target, cache),
                    guard.map(|g| freshen_guard(solver, lim, &g, target, cache)),
                ),
                Pushed::Hole(..) => continue,
            };
            pushed.push(entry);
        }
        let pushed_from: Vec<_> = original
            .pushed_from(solver)
            .into_iter()
            .map(|source| freshen_handle(solver, lim, &source, target, cache))
            .collect();
        // What the original carries for the deeper variables reading it, copied with it, is the
        // copy's, at the copy's types ([`CapabilityVar::carried`], [`CapabilityVar::agreed`]).
        // The relations already made are bounds of the types copied with them.
        let carried: Vec<_> = original
            .carried(solver)
            .into_iter()
            .map(|upper| freshen_upper(solver, lim, &upper, target, cache))
            .collect();
        let agreed: Vec<_> = original
            .agreed(solver)
            .into_iter()
            .map(|capability| {
                copied_capability(solver, lim, capability, target, cache)
                    .expect("a requirement over types is copied as it is")
            })
            .collect();
        copy.carry_copied(solver, incoming, out, pushed_from, pushed, carried, agreed);
        // A shared target does not get a copy that can register the other end.
        // It already received the definition's capabilities along the original edge.
        for sink in shared_targets {
            sink.note_copied_predecessor(solver, copy);
        }
        for flow in original.generating_flows(solver) {
            let flow = freshen_capability_flow(solver, lim, &flow, target, cache);
            copy.remember_generator(solver, Rc::new(flow));
        }
        for catch in original.catch_bounds(solver) {
            let catch = freshen_catch(solver, lim, &catch, target, cache);
            copy.require_catchable(solver, catch);
        }
        let (requires, causes) = original.defined_directions(solver);
        if requires {
            copy.define_direction(solver, false);
        }
        if causes {
            copy.define_direction(solver, true);
        }
        for (obligation, assoc) in original.trait_effects(solver) {
            let obligation = freshen_obligation(solver, lim, &obligation, target, cache);
            copy.bind_trait_effect(solver, &obligation, assoc);
        }
        // A copied input proxy follows the copied declaration. An enclosing proxy is shared
        // by the uses and must not be changed by a copy's declaration.
        for proxy in original.input_proxies(solver) {
            if proxy.level(solver) > lim {
                let proxy = freshen_handle(solver, lim, &proxy, target, cache);
                copy.link_input_proxy(solver, &proxy);
            }
        }
    }
}

/// What a copy holds for `capability`, recorded on a variable this freshening copies: `None` for a
/// parameter's rigid stand-in, which the use's arguments replace.
fn copied_capability(
    solver: &mut Solver,
    lim: Level,
    capability: crate::ccl::capabilities::LocatedCapability,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Option<crate::ccl::capabilities::LocatedCapability> {
    // A rigid clause parameter stands for what the definition accepts. The
    // instance's variable receives the capabilities its own arguments supply.
    if matches!(capability.item, Capability::Param(_)) {
        return None;
    }
    Some(crate::ccl::capabilities::LocatedCapability {
        item: freshen_capability_item(solver, lim, capability.item, target, cache),
        ..capability
    })
}

/// A sort of solver variable a freshening copies ([`copy_var`]).
trait Copied: Recorded {
    /// Fixed dependencies have identities before this variable is minted.
    fn copy_fixed(
        solver: &mut Solver,
        lim: Level,
        original: &Rc<SolverVar<Self>>,
        telescope: &Telescope,
        target: FreshenLevel,
        cache: &mut FreshenCache,
        plan: &mut CopyPlan,
    ) -> Self::Fixed;

    /// Facts needed to name this copy before any of its edges are installed.
    fn prepare_identity(
        _solver: &mut Solver,
        _lim: Level,
        _original: &Rc<SolverVar<Self>>,
        _copy: &Rc<SolverVar<Self>>,
        _target: FreshenLevel,
        _cache: &mut FreshenCache,
        _plan: &mut CopyPlan,
    ) {
    }

    /// Carry what the run recorded on `original` to `copy`, which is registered in `cache`.
    fn copy_recorded(
        solver: &mut Solver,
        lim: Level,
        original: &Rc<SolverVar<Self>>,
        copy: &Rc<SolverVar<Self>>,
        target: FreshenLevel,
        cache: &mut FreshenCache,
    );
}

/// Allocated copies whose recorded facts have not been installed. Fixed dependencies precede
/// their owners. Every identity in the plan is already registered when installation begins.
#[derive(Default)]
pub(crate) struct CopyPlan(Vec<Held>);

impl CopyPlan {
    fn mint<V: Copied>(
        &mut self,
        solver: &mut Solver,
        lim: Level,
        original: &Rc<SolverVar<V>>,
        target: FreshenLevel,
        cache: &mut FreshenCache,
    ) -> Rc<SolverVar<V>>
    where
        Rc<SolverVar<V>>: HeldKind,
    {
        if let Some(existing) = cache.copy_of(original) {
            return existing;
        }
        if original.level(solver) <= lim {
            return Rc::clone(original);
        }
        let key = original.held_key();
        assert!(
            cache.copies.insert(key, CopyEntry::Minting).is_none(),
            "a fixed-field dependency cannot cycle before registration"
        );
        let level = target.level_of(original.level(solver));
        let telescope = cache.copied_telescope(&original.telescope);
        let fixed = V::copy_fixed(solver, lim, original, &telescope, target, cache, self);
        let copy = SolverVar::mint(solver, level, telescope, fixed, V::State::default());
        let previous = cache
            .copies
            .insert(key, CopyEntry::Minted(Rc::clone(&copy).into_held()));
        assert!(matches!(previous, Some(CopyEntry::Minting)));
        V::prepare_identity(solver, lim, original, &copy, target, cache, self);
        self.0.push(Rc::clone(original).into_held());
        copy
    }

    fn install(
        self,
        solver: &mut Solver,
        lim: Level,
        target: FreshenLevel,
        cache: &mut FreshenCache,
    ) {
        if !cache.assembling_orderings.is_empty() {
            cache.deferred_records.0.extend(self.0);
            return;
        }
        super::constrain::with_deferred_kind_delivery(solver, |solver| {
            let outermost = !cache.installing;
            cache.installing = true;
            for original in self.0 {
                match original {
                    Held::Infer(v) => cache.deferred_installation.push_back(v),
                    Held::FunKind(k) => install_variable(solver, lim, &k, target, cache),
                    Held::Capability(c) => install_variable(solver, lim, &c, target, cache),
                    Held::Obligation(o) => {
                        let copy = cache
                            .copy_of(&o)
                            .expect("a planned obligation is registered");
                        install_obligation(solver, lim, &o, &copy, target, cache);
                    }
                    Held::Ordering(_) => {
                        unreachable!("an ordering proof is registered with its operands")
                    }
                }
            }
            if outermost {
                while let Some(v) = cache.deferred_installation.pop_front() {
                    install_variable(solver, lim, &v, target, cache);
                }
                cache.installing = false;
            }
        });
    }
}

fn install_variable<V: Copied>(
    solver: &mut Solver,
    lim: Level,
    original: &Rc<SolverVar<V>>,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) where
    Rc<SolverVar<V>>: HeldKind,
{
    let copy = cache
        .copy_of(original)
        .expect("a planned variable is registered");
    let key = original.held_key();
    let previous = cache
        .copies
        .insert(key, CopyEntry::Installing(Rc::clone(&copy).into_held()));
    assert!(
        matches!(previous, Some(CopyEntry::Minted(_))),
        "a solver-variable copy installs its recorded state exactly once"
    );
    V::copy_recorded(solver, lim, original, &copy, target, cache);
    let previous = cache
        .copies
        .insert(key, CopyEntry::Installed(copy.into_held()));
    assert!(matches!(previous, Some(CopyEntry::Installing(_))));
}

/// Allocate the variable and its fixed dependencies before installing any recorded facts.
fn copy_var<V: Copied>(
    solver: &mut Solver,
    lim: Level,
    original: &Rc<SolverVar<V>>,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Rc<SolverVar<V>>
where
    Rc<SolverVar<V>>: HeldKind,
{
    let mut plan = CopyPlan::default();
    let copy = plan.mint(solver, lim, original, target, cache);
    plan.install(solver, lim, target, cache);
    copy
}

/// Freshening's one rule for a solver handle (`src/ccl/design/type-inference.md`, "Copying
/// solver state"): the copy this freshening already made; the handle itself where it stands at or
/// below the cutoff, an enclosing scope's; and otherwise a new copy carrying what is recorded on
/// the original, which records itself before copying that state, so a cycle reaches it.
fn freshen_held(
    solver: &mut Solver,
    lim: Level,
    held: &Held,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Held {
    if cache.held_levels.retains(held) {
        return held.clone();
    }
    if let Some(copy) = cache.copies.get(&held.key()).and_then(CopyEntry::held) {
        return copy.clone();
    }
    if !held_above(solver, lim, held) {
        return held.clone();
    }
    assert!(
        !matches!(cache.scope, FreshenScope::Instance { .. }),
        "a polymorphic type contains unabstracted solver state: {:?}",
        held.key()
    );
    // A copy freshens the variables at the other end of what it carries, each copied the same
    // way, so a chain of edges is a chain of frames: grow on demand as the other deep walks do.
    stacker::maybe_grow(512 * 1024, 1024 * 1024, || {
        copy_held(solver, lim, held, target, cache)
    })
}

/// [`freshen_held`] for a handle this freshening copies and has not copied yet.
fn copy_held(
    solver: &mut Solver,
    lim: Level,
    held: &Held,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Held {
    match held {
        Held::Infer(v) => Held::Infer(copy_var(solver, lim, v, target, cache)),
        Held::FunKind(k) => Held::FunKind(copy_var(solver, lim, k, target, cache)),
        Held::Capability(c) => Held::Capability(copy_var(solver, lim, c, target, cache)),
        Held::Ordering(r) => {
            assert!(
                !cache.assembling_orderings.contains(&held.key()),
                "ordering operand structure is acyclic"
            );
            cache.assembling_orderings.push(held.key());
            let copy = copy_ordering(solver, lim, r, target, cache);
            assert_eq!(cache.assembling_orderings.pop(), Some(held.key()));
            if cache.assembling_orderings.is_empty() {
                std::mem::take(&mut cache.deferred_records).install(solver, lim, target, cache);
            }
            Held::Ordering(copy)
        }
        Held::Obligation(o) => Held::Obligation(copy_obligation(solver, lim, o, target, cache)),
    }
}

/// [`freshen_held`] for a handle of a known kind.
fn freshen_handle<K: HeldKind + Clone>(
    solver: &mut Solver,
    lim: Level,
    handle: &K,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> K {
    let held = freshen_held(solver, lim, &handle.clone().into_held(), target, cache);
    K::from_held(&held)
        .expect("a handle freshens to a handle of its kind")
        .clone()
}

/// Keep the enclosing scope's variables and method calls. An ordering proof or trait instance
/// has no level and is copied wherever freshening reaches it. A funkind variable lowering
/// minted stands at level 0, so a copy keeps it.
fn held_above(solver: &Solver, lim: Level, held: &Held) -> bool {
    held.level(solver).is_none_or(|level| level > lim)
}

/// A copy of a funkind variable carries its construction stamp, its binders renamed and every
/// edge, and records the original it copies.
impl Copied for FunKind {
    fn copy_fixed(
        solver: &mut Solver,
        lim: Level,
        original: &Rc<FunKindVar>,
        _telescope: &Telescope,
        target: FreshenLevel,
        cache: &mut FreshenCache,
        plan: &mut CopyPlan,
    ) -> crate::ccl::ty::FunKindVarFixed {
        // An annotation's funkind hole is normalized away before inference, so no funkind
        // variable a freshening copies is one.
        debug_assert!(
            !original.is_hole(),
            "a run's funkind variable is never a hole"
        );
        let fixed = original.fixed.clone();
        // A proxy's copy binds the binders of its binders owner's copy, or of the binders owner
        // itself where the freshening leaves it in place: the copied function type it stands in
        // names those binders.
        match original.binders_of() {
            Some(owner) => fixed.binding_binders_of(plan.mint(solver, lim, owner, target, cache)),
            None => fixed,
        }
    }

    fn prepare_identity(
        solver: &mut Solver,
        _lim: Level,
        original: &Rc<FunKindVar>,
        copy: &Rc<FunKindVar>,
        _target: FreshenLevel,
        cache: &mut FreshenCache,
        _plan: &mut CopyPlan,
    ) {
        let pin = original
            .range_free_pin(solver)
            .unwrap_or_else(|| original.stamped(solver));
        copy.stamp_kind(solver, pin);
        // **The binders come across renamed, before the edges.** A position the original has
        // named is named in the bounds being copied, and the copy binds its own name there, so
        // the rename has to be in the cache when those bounds are freshened. Every binder the
        // original has named, arity known or not: a name is minted ahead of the arity
        // ([`FunKindVar::binder_id_at`]).
        let _ = original.binder_ids(solver);
        for (i, from) in original.named_binder_ids(solver).into_iter().enumerate() {
            cache.record_witness(from, copy.binder_id_at(solver, i));
        }
    }

    fn copy_recorded(
        solver: &mut Solver,
        lim: Level,
        original: &Rc<FunKindVar>,
        copy: &Rc<FunKindVar>,
        target: FreshenLevel,
        cache: &mut FreshenCache,
    ) {
        // Each field of the original, and what the copy makes of it.
        let crate::ccl::ty::FunKindVarFields {
            // The copy's own.
            uid: (),
            // Not a hole, and stamped as the original was at construction (`copy_fixed`).
            hole: (),
            minted: (),
            // The copy of the binders owner, or the binders owner itself where it stays
            // (`copy_fixed`).
            binders_of: (),
            quantified_binders: (),
            // Minted by this solver.
            home: (),
            // The target's level for the original's.
            level: (),
            // The stamp, the binders and every edge, below.
            bounds: (),
        } = original.fields(solver);
        // **Everything the definition recorded comes across; the variable does not.** A pin the
        // definition site acquires later must not reach this instantiation, which a fresh `uid`
        // with copied state gives and a shared variable would not.
        //
        if original.stamped(solver) == crate::ccl::ty::KindPin::Data {
            copy.stamp_data(solver);
        }
        // Each edge's substitution comes across freshened, as a copied bound's does.
        for (lower, edges) in [
            (true, original.lower_edges(solver)),
            (false, original.upper_edges(solver)),
        ] {
            for (k, edge) in edges {
                let neighbor = freshen_fun_kind(solver, &k, lim, target, cache);
                let kept_neighbor = match (&k, &neighbor) {
                    (FunKind::Var(original), FunKind::Var(kept)) if Rc::ptr_eq(original, kept) => {
                        Some(Rc::clone(kept))
                    }
                    _ => None,
                };
                // The edge takes the neighbor's frame into `original`'s. A copied neighbor's frame
                // is renamed as `original`'s is, so the whole edge is; one left in place keeps its
                // names, so only what the edge maps into the copy's frame is renamed, and each of
                // the definition's binders the neighbor stands under is read under the copy's name
                // for it.
                let edge = match &kept_neighbor {
                    None => freshen_subst_payloads(solver, lim, &edge, target, cache),
                    Some(kept) => {
                        let edge = freshen_subst_payload_terms(solver, lim, &edge, target, cache);
                        let renames = cache.instance_renames(
                            edge.mentioned_names()
                                .into_iter()
                                .chain(kept.telescope.iter().cloned()),
                        );
                        let mut edge = edge.rename_images(&renames, crate::ccl::Ids::Fresh);
                        for n in kept.telescope.iter() {
                            if let Some(to) = renames.get(n)
                                && !edge.binders().any(|b| b == n)
                            {
                                edge = edge.extended_rename(n.clone(), to.clone());
                            }
                        }
                        edge
                    }
                };

                let neighbor = if let Some(renames) = cache.definition_renames() {
                    let _f = crate::ccl::provenance::copy_frame("infer.instance_binders");
                    instance_kind(solver, neighbor, renames)
                } else {
                    neighbor
                };
                copy.record_under(solver, neighbor, lower, edge);
            }
        }
        // **And recorded on the copy**, not only in this walk's cache. The cache rewrites the
        // references this instantiation carries and is then gone; a reference written in the
        // original's binder that arrives later has nothing to relate it to, since the copy's
        // relations are freshened and reach the original nowhere. Recorded as a copy rather than
        // as bounds: what the two share is which binder each position is, not what the kind
        // resolves to, and the decoupling above is the whole point of the fresh variable.
        copy.copied_from(solver, original);
    }
}

/// A cache belongs to one freshening in one solver. The copy map would be invalid under a
/// different cutoff or placement even without held-term memoization.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CopyPolicy {
    solver: super::state::SolverId,
    lim: Level,
    target: FreshenLevel,
}

/// Correspondences a formerly copied held term may have read before they were complete.
#[derive(Clone, Copy, PartialEq, Eq)]
struct HeldCopyContext {
    witnesses: u64,
    binders: usize,
    levels: u64,
}

struct HeldCopy {
    // Keep the source allocation alive while its address keys this entry.
    _source: Rc<HeldTerm>,
    result: Rc<HeldTerm>,
}

#[derive(Default)]
struct HeldCopies {
    context: Option<HeldCopyContext>,
    // A retained neighbor's edge keeps its substitution names; other positions rename them.
    entries: HashMap<(*const HeldTerm, bool), HeldCopy>,
}

impl HeldCopies {
    fn at(&mut self, context: HeldCopyContext) -> &mut HashMap<(*const HeldTerm, bool), HeldCopy> {
        if self.context != Some(context) {
            self.entries.clear();
            self.context = Some(context);
        }
        &mut self.entries
    }
}

/// The copy freshening makes: each solver handle above `lim` copied with what is recorded on it
/// ([`freshen_held`]), the binders its definition binds renamed for the instance, and every type
/// this freshening reaches walked by the one structural walk extrusion uses too
/// ([`super::transport`]). Freshening copies structure, not constraints, so it reads no side.
pub(crate) struct Copying<'a> {
    lim: Level,
    target: FreshenLevel,
    cache: &'a mut FreshenCache,
    /// Whether a substitution's binders and terms take the instance's names: not where the edge
    /// it rides keeps a neighbour that stays ([`freshen_subst_payload_terms`]).
    rename_names: bool,
}

impl<'a> Copying<'a> {
    fn with<R>(
        solver: &mut Solver,
        lim: Level,
        target: FreshenLevel,
        cache: &'a mut FreshenCache,
        f: impl FnOnce(&mut Solver, &mut Self) -> R,
    ) -> R {
        cache.enter(CopyPolicy {
            solver: solver.id(),
            lim,
            target,
        });
        let allocations = cache.allocations.clone();
        let mut copying = Copying {
            lim,
            target,
            cache,
            rename_names: true,
        };
        crate::ccl::subst::with_conversion_memo(|| {
            solver.with_inference_allocations(allocations, |solver| f(solver, &mut copying))
        })
    }
    fn subtype_requirement(
        &mut self,
        solver: &mut Solver,
        relation: &SubtypeRequirement,
    ) -> SubtypeRequirement {
        use super::transport::{transport, transport_subst};
        let mut out = SubtypeRequirement::new(
            transport(solver, &relation.lower, Side::Both, self),
            transport(solver, &relation.upper, Side::Both, self),
        )
        .at(relation.origins);
        if let Some(context) = &relation.context {
            out.context = Some(Box::new(crate::ccl::ty::SubtypeContext {
                lexical: Vec::new(),
                binders: context
                    .binders
                    .iter()
                    .map(|(name, ty)| {
                        (
                            self.cache.label_name(name),
                            transport(solver, ty, Side::Both, self),
                        )
                    })
                    .collect(),
                guard: context
                    .guard
                    .as_ref()
                    .map(|ty| transport(solver, ty, Side::Both, self)),
                lower: transport_subst(solver, &context.lower, self),
                upper: transport_subst(solver, &context.upper, self),
            }));
        }
        out
    }

    fn parameter(
        &mut self,
        solver: &mut Solver,
        param: &Rc<crate::ccl::ty::TypeParam>,
    ) -> ParameterValue {
        if let Some((_, value)) = self.cache.params.get(&param.id) {
            return value.clone();
        }
        // Substituting the caller's argument can introduce parameters at
        // or above the scheme's level. Only copy those from the source
        // definition. A caller's parameter keeps its identity.
        if matches!(&self.cache.scope, FreshenScope::Instance { .. })
            && self.cache.binder_plan.is_some()
            && !self.cache.source_parameters.contains(&param.id)
        {
            return ParameterValue::Rigid(Rc::clone(param));
        }
        let (lim, target) = (self.lim, self.target);
        let value = if matches!(target, FreshenLevel::At(_)) || param.level() == lim + 1 {
            let kind_binding = self.cache.type_bindings.get(&param.id).cloned();
            // A scheme's transformations rewrite its declaration's index types.
            let declaration = self.cache.declarations.get(&param.id).cloned();
            let domains = match &declaration {
                Some((poly, index)) => poly.params[*index]
                    .kind
                    .family_domains()
                    .unwrap_or_default(),
                None => param.index_domains(),
            };
            let named = declaration.as_ref().map_or_else(
                || param.index_names(),
                |(poly, position)| poly.params[*position].param.index_names(),
            );
            let definition = self.cache.projected_families.get(&param.id).map(|&i| {
                &declaration
                    .as_ref()
                    .expect("a projected family is declared")
                    .0
                    .subtypes[i]
            });
            let mut binders: Vec<_> = domains
                .iter()
                .enumerate()
                .map(|(i, domain)| {
                    (
                        match (definition, named.get(i)) {
                            (Some(definition), _) => {
                                let (_, indices) = definition.defined_parameter().unwrap();
                                let crate::ccl::TypedExprNode::Var(name) = &indices[i].term.node
                                else {
                                    unreachable!("the equation defines the family at its indices");
                                };
                                self.cache.label_name(name)
                            }
                            (None, Some(name)) => self.cache.label_name(name),
                            (None, None) => crate::ccl::Name::fresh(format!(
                                "__{}_k",
                                param.spelling.to_lowercase()
                            )),
                        },
                        super::transport::transport(solver, domain, Side::Both, self),
                    )
                })
                .collect();
            if !binders.is_empty() {
                let names = InstanceNames::new();
                for (_, ty) in &mut binders {
                    names.apply(solver, ty, &self.cache.binders);
                }
            }
            for (name, ty) in &binders {
                solver.binder_domains.insert(name.clone(), ty.clone());
            }
            if let Some(relation) = definition {
                let context = relation.context.as_ref().expect("a scoped definition");
                let anchor = super::transport::transport(solver, &relation.upper, Side::Both, self);
                let frame = super::transport::transport_subst(solver, &context.upper, self);
                let mut body = frame.apply_type_in(solver, &anchor);
                // Transport can share a closed type whose held term still reads a formal index.
                // Rename that read before closing the family over the copied binders.
                InstanceNames::new().apply(solver, &mut body, &self.cache.binders);
                let value = ParameterValue::Inferred(if binders.is_empty() {
                    body
                } else {
                    Type::family(solver, binders, body)
                });
                self.cache
                    .params
                    .insert(param.id, (Rc::clone(param), value.clone()));
                return value;
            }
            let telescope = self
                .cache
                .scope
                .parameter_telescope()
                .entered(binders.iter().map(|(name, _)| name.clone()));
            let level = target.level_of(param.level());
            let private = self.cache.result_barriers.get(&param.id).cloned();
            let var = match (kind_binding, private) {
                (Some(binding), private) => {
                    let var = match private {
                        Some(names) => {
                            InferVar::barrier_over(solver, level, &telescope, binding.kind, names)
                        }
                        None => InferVar::fresh_over(solver, level, &telescope, binding.kind),
                    };
                    for scope in binding.witness_scopes {
                        var.place_under(solver, scope);
                    }
                    var
                }
                (None, Some(names)) => InferVar::barrier(solver, level, &telescope, names),
                (None, None) => InferVar::fresh_in(solver, level, &telescope),
            };
            if binders.is_empty() {
                var.mark_stands_for(
                    solver,
                    crate::ccl::infer_var::StandsFor::Param(param.spelling.clone()),
                );
            }
            let body = Type::Infer(var);
            ParameterValue::Inferred(if binders.is_empty() {
                body
            } else {
                Type::family(solver, binders, body)
            })
        } else {
            let bound = param
                .bound
                .as_ref()
                .map(|b| super::transport::transport(solver, b, Side::Both, self));
            let mut stated = |edges: &[(Type, Option<chl_parser::ast::Span>)]| {
                edges
                    .iter()
                    .map(|(ty, at)| {
                        (
                            super::transport::transport(solver, ty, Side::Both, self),
                            *at,
                        )
                    })
                    .collect()
            };
            let lower = stated(&param.lower);
            let upper = stated(&param.upper);
            let domains = param
                .index_domains()
                .iter()
                .map(|domain| super::transport::transport(solver, domain, Side::Both, self))
                .collect();
            let mut copy = crate::ccl::ty::TypeParam::opened_family(
                param.spelling.clone(),
                target.level_of(param.level()),
                bound,
                param.bound_at,
                domains,
            )
            .with_index_names(
                param
                    .index_names()
                    .iter()
                    .map(|name| self.cache.label_name(name)),
            );
            crate::ccl::ty::TypeParam::set_stated(&mut copy, lower, upper);
            if !copy.lower.is_empty() || !copy.upper.is_empty() {
                solver.stated_params.push(Rc::clone(&copy));
            }
            ParameterValue::Rigid(copy)
        };
        self.cache
            .params
            .insert(param.id, (Rc::clone(param), value.clone()));
        value
    }

    fn held_context(&self, solver: &Solver) -> HeldCopyContext {
        HeldCopyContext {
            witnesses: self.cache.witness_revision,
            binders: self.cache.binders.len(),
            levels: solver.level_revision(),
        }
    }
}

impl super::transport::Transport for Copying<'_> {
    // A witness reference may name a binder this copy renamed even though the reference holds
    // no solver variable.
    fn level_summary<'a>(
        &mut self,
        solver: &Solver,
        ty: &'a Type,
    ) -> super::levels::LevelSummary<'a> {
        super::levels::LevelSummary::with_held_levels(
            solver,
            ty,
            super::levels::Purpose::Copy,
            &mut self.cache.held_levels,
        )
    }

    fn reaches(&mut self, ty: &Type, level: Level) -> bool {
        matches!(ty, Type::WitnessRef(_)) || level > self.lim
    }

    fn held_term(
        &mut self,
        solver: &mut Solver,
        term: &Rc<HeldTerm>,
        label: crate::ccl::provenance::RewriteLabel,
    ) -> Rc<HeldTerm> {
        let key = (Rc::as_ptr(term), self.rename_names);
        let context = self.held_context(solver);
        if let Some(copied) = self.cache.held_copies.at(context).get(&key) {
            return Rc::clone(&copied.result);
        }
        let result = super::transport::copy_held_term(solver, term, label, self);
        // A lookup before a correspondence was discovered is not an answer under the
        // expanded map. Only an unchanged context can be reused.
        if context == self.held_context(solver) {
            self.cache.held_copies.at(context).insert(
                key,
                HeldCopy {
                    _source: Rc::clone(term),
                    result: Rc::clone(&result),
                },
            );
        }
        result
    }

    fn var(&mut self, solver: &mut Solver, v: &Rc<InferVar>, _side: Side) -> Type {
        Type::Infer(freshen_handle(solver, self.lim, v, self.target, self.cache))
    }

    fn kind(&mut self, solver: &mut Solver, k: &Rc<FunKindVar>, _side: Side) -> Rc<FunKindVar> {
        freshen_handle(solver, self.lim, k, self.target, self.cache)
    }

    fn capability_var(
        &mut self,
        solver: &mut Solver,
        v: &Rc<CapabilityVar>,
        _side: Side,
    ) -> Rc<CapabilityVar> {
        freshen_handle(solver, self.lim, v, self.target, self.cache)
    }

    fn expression_capabilities(
        &mut self,
        solver: &mut Solver,
        copied: Capabilities,
    ) -> Capabilities {
        let Some(definition) = self.cache.scope.definition() else {
            return copied;
        };
        if copied.copies_only_variables() {
            return copied;
        }
        let definition = definition.clone();
        copied.map_leaves(&mut |leaf| {
            let Some(set) = leaf.known_set() else {
                return leaf.clone();
            };
            // Only materialized reads of this scheme's declared parameters
            // need linking. A captured or still native set keeps its sources.
            if set.params.is_empty()
                || !set.vars.is_empty()
                || !set
                    .params
                    .iter()
                    .all(|p| self.cache.params.contains_key(&p.param.id))
            {
                return leaf.clone();
            }
            let mut keys = Vec::new();
            set.for_each_key_name(|name| keys.push(name.clone()));
            let scope = self.cache.copied_telescope(&definition.entered(keys));
            let items = set
                .items()
                .map(|item| self.cache.renamed_capability(&item))
                .collect::<Vec<_>>();
            instantiate_read(
                solver,
                self.target.level_of(self.lim + 1),
                &scope,
                self.cache,
                items.into_iter(),
            )
        })
    }

    fn capability_union(
        &mut self,
        solver: &mut Solver,
        value: &Capabilities,
        side: Side,
        summary: Option<&super::levels::LevelSummary<'_>>,
    ) -> Capabilities {
        use super::transport::transport_capability_union;
        if !value.copies_only_variables() {
            return transport_capability_union(solver, value, side, self, summary);
        }
        // The cutoff and each variable's copy are fixed throughout this freshening.
        // With no catches or written facts, the union has no other correspondence to read.
        if let Some(copy) = self.cache.capability_unions.get(value) {
            return copy;
        }
        let copy = transport_capability_union(solver, value, side, self, summary);
        self.cache.capability_unions.record(value, &copy);
        copy
    }

    // An ordering requirement is copied with its proof state, as a copied variable's is
    // ([`freshen_held`]).
    fn ordering(&mut self, solver: &mut Solver, r: &Requirement) -> Requirement {
        if r.ordering().is_some_and(|o| o.quantified)
            && matches!(self.cache.scope, FreshenScope::Instance { .. })
        {
            return instantiate_ordering_view(solver, self.lim, r, self.target, self.cache);
        }
        freshen_handle(solver, self.lim, r, self.target, self.cache)
    }

    // A use raises the exception at its own instance of the definition's types, and as an
    // exception of its own: two uses are two exceptions.
    fn raised(&mut self, raised: &Raised, ty: Type) -> Raised {
        self.cache.instantiated_raise(raised, ty)
    }

    // An operator scheme's binder names are the template's, like its witnesses, so each
    // instantiation names its own: two `box`es binding one name would put one binder at two
    // scopes. Cache-consistent, so the functions a scheme names alike stay alike. A specialization
    // clone names each of them afresh too, standing where the definition stood
    // ([`FreshenScope::Template`]); a definition's instantiation renames only the
    // definition's own ([`FreshenCache::label_name`]). `uncurry`'s scheme names its components as
    // a function names its binder, and the variables under them follow
    // ([`FreshenCache::binders`]).
    fn label(&mut self, name: &crate::ccl::Name) -> crate::ccl::Name {
        self.cache.label_name(name)
    }

    // Scopes, ranges and references use the same correspondence.
    fn witness(&mut self, w: &WitnessId) -> WitnessId {
        self.cache.witnesses.get(w).copied().unwrap_or(*w)
    }

    fn bind_witness(&mut self, w: &WitnessId) {
        self.cache.reserve_sum_witness(*w);
    }

    // A channel domain minted inside the generalized definition (level > lim) is quantified
    // exactly like a variable: each instantiation is its own channel. A rigid name cannot be
    // identified through bounds the way a fresh var can, so instantiation renames it here,
    // cache-consistently ([`FreshenCache::chan_doms`]). Re-emission passes the existing
    // instance's names for its result channels. A free channel (level ≤ lim, a
    // captured outer defer) keeps its name: every instantiation's contributions union into the
    // one shared channel.
    fn chan_dom(&mut self, _solver: &mut Solver, ty: &Type) -> Type {
        let Type::ChanDom(name, lvl) = ty else {
            unreachable!("a channel domain")
        };
        let (lim, target, cache) = (self.lim, self.target, &mut *self.cache);
        if lvl.0 <= lim {
            return ty.clone();
        }
        let fresh = cache
            .chan_doms
            .entry(name.clone())
            .or_insert_with(|| crate::ccl::Name::fresh_like(name))
            .clone();
        Type::ChanDom(fresh, crate::ccl::ChanLevel(target.level_of(lvl.0)))
    }

    fn param(&mut self, solver: &mut Solver, ty: &Type) -> Type {
        let Type::Param(param) = ty else {
            unreachable!("a type parameter")
        };
        self.parameter(solver, param)
            .ordinary_type()
            .expect("an unapplied family is not an ordinary type")
    }

    fn family_app(&mut self, solver: &mut Solver, ty: &Type) -> Type {
        let mut ty = std::borrow::Cow::Borrowed(ty);
        let FreshenCache {
            binder_plan,
            binders,
            rename_work,
            ..
        } = &mut *self.cache;
        if binder_plan.is_some() && !binders.is_empty() {
            // A family application records its arguments in the instance's scope.
            rename_work
                .get_or_insert_with(|| crate::ccl::scope::RenameWork::new(crate::ccl::Ids::Fresh))
                .rename_type(ty.to_mut(), binders);
        }
        let Type::FamilyApp(app) = &*ty else {
            unreachable!("a family application")
        };
        let args = super::transport::transport_family_args(solver, app, self);
        if app.lookup_arguments().is_some() {
            return Type::FamilyApp(crate::ccl::ty::FamilyApp::new(Rc::clone(&app.param), args));
        }
        self.parameter(solver, &app.param).apply(solver, args)
    }

    // A `Poly` in a type slot is a definition's annotation, which `emit_let` opened in place,
    // copied with the term it annotates: in a specialization clone, or in a substitution payload
    // riding a copied bound. A parameter deeper than the cutoff is re-minted, as its occurrences
    // in the copied body are, through the same cache. One that freshens to a variable, the
    // specialized binding's own or an instantiated one in a payload, keeps its name in the
    // `Poly`, whose types are what freshening made of it; nothing opens or instantiates that copy.
    fn poly(
        &mut self,
        solver: &mut Solver,
        ty: &Type,
        summary: &super::levels::LevelSummary<'_>,
    ) -> Type {
        let Type::Poly(poly) = ty else {
            unreachable!("a polymorphic type")
        };
        let mut out = poly
            .map_types(|t| super::transport::transport_at(solver, t, Side::Both, self, summary));
        for p in &mut out.params {
            if p.param.opened_at.is_some_and(|level| level > self.lim)
                && let ParameterValue::Rigid(param) = self.parameter(solver, &p.param)
            {
                p.param = param;
            }
        }
        Type::Poly(Rc::new(out))
    }

    // Each binder renamed as a function's is, and the body freshened opened, so an application of
    // a family parameter in it discharges that parameter's binders to the terms by name.
    fn family(
        &mut self,
        solver: &mut Solver,
        ty: &Type,
        _side: Side,
        summary: &super::levels::LevelSummary<'_>,
    ) -> Type {
        let Type::Family { binders, body } = ty else {
            unreachable!("a family")
        };
        let renamed: Vec<crate::ccl::Name> = binders
            .iter()
            .map(|(n, _)| match n {
                Some(n) => self.cache.label_name(n),
                None => crate::ccl::Name::fresh("__family_k"),
            })
            .collect();
        let mut prefix = crate::ccl::scope::Renames::new();
        let names = InstanceNames::new();
        let fresh_binders: Vec<_> = renamed
            .iter()
            .zip(binders)
            .map(|(name, (old, domain))| {
                let mut domain =
                    super::transport::transport_at(solver, domain, Side::Both, self, summary);
                names.apply(solver, &mut domain, &prefix);
                if let Some(old) = old
                    && old != name
                {
                    prefix.insert(old.clone(), name.clone());
                }
                solver
                    .binder_domains
                    .entry(name.clone())
                    .or_insert_with(|| domain.clone());
                (name.clone(), domain)
            })
            .collect();
        let opened = crate::ccl::subst::open_family_body(
            solver,
            binders,
            body,
            |j| crate::ccl::subst::Mapping::Rename(renamed[j].clone()),
            crate::ccl::Ids::Fresh,
        );
        let fresh_body = super::transport::transport(solver, &opened, Side::Both, self);
        Type::family(solver, fresh_binders, fresh_body)
    }

    // An applied family becomes a suspension. Its arguments must name the tuple's binders
    // before it becomes part of the name-spelled solver graph.
    fn dependent_tuple(
        &mut self,
        solver: &mut Solver,
        ty: &Type,
        side: Side,
        _summary: &super::levels::LevelSummary<'_>,
    ) -> Option<Type> {
        let Type::DepTuple(components) = ty else {
            unreachable!("transport visits this hook only for a dependent tuple");
        };
        if !components
            .iter()
            .enumerate()
            .any(|(i, (_, ty))| i != 0 && crate::ccl::subst::references_binder_within(ty, i as u32))
        {
            return None;
        }
        let names: Vec<_> = components
            .iter()
            .map(|(name, _)| match name {
                Some(name) => self.label(name),
                None => crate::ccl::Name::fresh("__component"),
            })
            .collect();
        let opened = crate::ccl::subst::open_tuple_components(
            solver,
            components,
            |index, _| crate::ccl::subst::Mapping::Rename(names[index].clone()),
            crate::ccl::Ids::Fresh,
        );
        let mut freshened: Vec<_> = names
            .into_iter()
            .zip(opened)
            .map(|(name, ty)| {
                let ty = super::transport::transport(solver, &ty, side, self);
                solver
                    .binder_domains
                    .entry(name.clone())
                    .or_insert_with(|| ty.clone());
                (Some(name), ty)
            })
            .collect();
        crate::ccl::subst::close_tuple_components(solver, &mut freshened, crate::ccl::Ids::Fresh);
        Some(Type::DepTuple(freshened))
    }

    // A family application can sit in a term's type, including the type of a
    // collection whose keys the codomain projects. Give every reference to
    // the parameter its name before a suspension can retain the argument.

    fn codomain(
        &mut self,
        solver: &mut Solver,
        binder: &crate::ccl::FunBinder,
        domain: &Type,
        c: &Type,
        side: Side,
        summary: &super::levels::LevelSummary<'_>,
    ) -> Type {
        if binder.is_none() || !crate::ccl::subst::references_enclosing_function(c) {
            return super::transport::transport_at(solver, c, side, self, summary);
        }
        let b = crate::ccl::subst::named_binder(binder);
        let opened =
            crate::ccl::subst::open_at_binder_in(solver, &b, domain, c, crate::ccl::Ids::Fresh);
        let freshened = super::transport::transport(solver, &opened, side, self);
        crate::ccl::subst::close_at_binder(solver, &b, &freshened, crate::ccl::Ids::Fresh)
    }

    fn function(&mut self, solver: &mut Solver, out: Type) -> Type {
        if let Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            ..
        } = &out
        {
            // The copied parts stand under the copy's witnesses.
            let owned = |v: &InferVar| self.cache.allocations.contains(v);
            InferVar::place_parts_under_where(solver, domain, fun_kind, &owned);
            InferVar::place_parts_under_where(solver, codomain, fun_kind, &owned);

            // A later generalization can use a copied parameter as a family's index.
            if binder
                .names()
                .any(|name| !solver.binder_domains.contains_key(name))
            {
                let binder = crate::ccl::subst::named_binder(binder);
                for (name, ty) in
                    crate::ccl::subst::binder_scope(solver, &binder, domain, crate::ccl::Ids::Fresh)
                {
                    solver.binder_domains.entry(name).or_insert(ty);
                }
            }
        }
        out
    }

    // The obligation of the call a term makes: the use's copy of it, as its types hold the use's
    // copies of their variables.
    fn call_obligation(
        &mut self,
        solver: &mut Solver,
        slot: &mut crate::ccl::expr::CallObligation,
    ) {
        use crate::ccl::expr::CallObligation;
        if let Some(o) = slot.get() {
            *slot = CallObligation::placed(freshen_obligation(
                solver,
                self.lim,
                o,
                self.target,
                self.cache,
            ));
        }
    }

    fn rename_subst(&mut self, subst: Subst) -> Subst {
        if !self.rename_names {
            return subst;
        }
        let renames = self.cache.instance_renames(subst.mentioned_names());
        if renames.is_empty() {
            subst
        } else {
            let work = self
                .cache
                .rename_work
                .get_or_insert_with(|| crate::ccl::scope::RenameWork::new(crate::ccl::Ids::Fresh));
            subst.renaming_names_with(&renames, work)
        }
    }
}

/// Copy `ty` with every variable introduced above `lim` replaced by a fresh one
/// at `target`, reusing `cache` so a variable reached twice freshens once.
///
/// A type wholly at or below `lim` is returned unchanged.
pub fn freshen_above(
    solver: &mut Solver,
    lim: Level,
    ty: &Type,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Type {
    Copying::with(solver, lim, target, cache, |solver, copying| {
        super::transport::transport(solver, ty, Side::Both, copying)
    })
}

/// Rename a kind edge's concrete candidates as the instance reads them, before the edge is
/// recorded. A variable neighbor is read through the frame of the edge itself.
fn instance_kind(
    solver: &mut Solver,
    kind: FunKind,
    renames: &crate::ccl::scope::Renames,
) -> FunKind {
    match kind {
        FunKind::Data(Some(ws)) => FunKind::Data(Some(Rc::new(
            ws.iter()
                .map(|w| w.map_types(|t| instance_type(solver, t, renames)))
                .collect(),
        ))),
        other => other,
    }
}

type BoundRecords = (
    Vec<Bound>,
    Vec<Bound>,
    Vec<crate::ccl::ty::TypeKind>,
    Vec<crate::ccl::infer_var::GuardedBound>,
);

fn instance_bound_records(
    solver: &mut Solver,
    (lows, ups, kinds, guarded): BoundRecords,
    renames: &crate::ccl::scope::Renames,
) -> BoundRecords {
    (
        lows.into_iter()
            .map(|b| instance_bound(solver, b, renames))
            .collect(),
        ups.into_iter()
            .map(|b| instance_bound(solver, b, renames))
            .collect(),
        kinds
            .into_iter()
            .map(|k| k.map_children(|ty| instance_type(solver, ty, renames)))
            .collect(),
        guarded
            .into_iter()
            .map(|g| crate::ccl::infer_var::GuardedBound {
                guard: instance_type(solver, &g.guard, renames),
                bound: instance_bound(solver, g.bound, renames),
            })
            .collect(),
    )
}

fn instance_obligation(
    solver: &mut Solver,
    obligation: &TraitObligation,
    renames: &crate::ccl::scope::Renames,
) {
    obligation.map_assumption_rows(|r| instance_requirement(solver, r, renames));
    obligation.map_held_apps(|app| {
        match instance_type(solver, &Type::FamilyApp(app.clone()), renames) {
            Type::FamilyApp(renamed) => renamed,
            other => unreachable!("renaming a family application keeps it one: {other}"),
        }
    });
    let assoc = obligation
        .assoc_types()
        .iter()
        .map(|ty| instance_type(solver, ty, renames))
        .collect();
    obligation.set_assoc_types(assoc);
}

/// `r` as an instance reads it: its types as [`instance_type`] reads them, and the names it reads
/// and binds renamed.
fn instance_requirement(
    solver: &mut Solver,
    r: &TraitRequirement,
    renames: &crate::ccl::scope::Renames,
) -> TraitRequirement {
    r.map_types(|t| instance_type(solver, t, renames))
        .map_names(|n| renames.get(n).cloned().unwrap_or_else(|| n.clone()))
}

/// `b` as an instance reads it ([`instance_type`]), its substitutions' binders renamed.
fn instance_bound(solver: &mut Solver, b: Bound, renames: &crate::ccl::scope::Renames) -> Bound {
    let ids = crate::ccl::Ids::Fresh;
    Bound {
        origin: b.origin,
        self_subst: b.self_subst.renaming_names(renames, ids),
        ty: instance_type(solver, &b.ty, renames),
        ty_subst: b.ty_subst.renaming_names(renames, ids),
        rendered: Default::default(),
    }
}

/// `ty` as an instance reads it: each binder of the definition renamed to the instance's, and
/// each variable the instance shares with the definition read under the renames of the binders
/// it stands under.
///
/// A variable at or below the cutoff is not copied, so it keeps the definition's binders in its
/// telescope and its bounds. The instance reads it as `𝑉‹ρ›`, the suspension of the renames on
/// it, so that what the instance relates it to is spelled in the instance's binders.
pub(crate) fn instance_type(
    solver: &mut Solver,
    ty: &Type,
    renames: &crate::ccl::scope::Renames,
) -> Type {
    let mut ty = ty.clone();
    InstanceNames::new().apply(solver, &mut ty, renames);
    ty
}

/// Memoize both parts of a use's binder substitution across all its type positions.
struct InstanceNames {
    names: crate::ccl::scope::RenameWork,
    reads: crate::ccl::ccl_utils::PredMemo,
}

impl InstanceNames {
    fn new() -> Self {
        Self {
            names: crate::ccl::scope::RenameWork::new(crate::ccl::Ids::Fresh),
            reads: Default::default(),
        }
    }

    fn rename_held(&self, original: &mut Rc<HeldTerm>, renames: &crate::ccl::scope::Renames) {
        let mut term = original.clone_preserving_ids();
        if self.names.rename_term(&mut term, renames) {
            *original = HeldTerm::derived(term, original);
        }
    }

    fn apply_to_held(
        &self,
        solver: &mut Solver,
        term: &mut Rc<HeldTerm>,
        renames: &crate::ccl::scope::Renames,
    ) {
        use super::held::HeldRewriter;
        if renames.is_empty() {
            return;
        }
        let _f = crate::ccl::provenance::copy_frame("infer.instance_binders");
        self.rename_held(term, renames);
        SharedUnder {
            solver,
            renames,
            memo: &self.reads,
        }
        .held_term(term);
    }

    fn apply(&self, solver: &mut Solver, ty: &mut Type, renames: &crate::ccl::scope::Renames) {
        if renames.is_empty() {
            return;
        }
        let _f = crate::ccl::provenance::copy_frame("infer.instance_binders");
        self.names.rename_type(ty, renames);
        read_shared_under(solver, ty, renames, &self.reads);
    }
}

/// A copied predicate or index term can already hold live variables from
/// its previous use. Its binders and the variables' telescopes must agree.
pub(in crate::ccl::infer) fn freshen_type_term(solver: &mut Solver, term: &mut TypedExpr) {
    let renames = crate::ccl::scope::freshen_bound_names(term, crate::ccl::Ids::Fresh);
    if !renames.is_empty() {
        read_shared_under(solver, term, &renames, &Default::default());
    }
}

/// Replace each variable whose telescope holds a binder `renames` maps by its suspension
/// under those renames ([`instance_type`]).
fn read_shared_under(
    solver: &mut Solver,
    ty: &mut impl HoldsSolverState,
    renames: &crate::ccl::scope::Renames,
    memo: &crate::ccl::ccl_utils::PredMemo,
) {
    ty.rewrite_held(&mut SharedUnder {
        solver,
        renames,
        memo,
    });
}

struct SharedUnder<'a> {
    solver: &'a mut Solver,
    renames: &'a crate::ccl::scope::Renames,
    memo: &'a crate::ccl::ccl_utils::PredMemo,
}

impl super::held::HeldRewriter for SharedUnder<'_> {
    fn type_variable(&mut self, ty: &Type) -> Option<Type> {
        let Type::Infer(v) = ty else { return None };
        let under = v
            .telescope
            .iter()
            .filter_map(|n| self.renames.get(n).map(|to| (n.clone(), to.clone())))
            .fold(Subst::id(), |s, (from, to)| s.extended_rename(from, to));
        (!under.is_id()).then(|| under.apply_type_in(self.solver, ty))
    }

    fn held_term(&mut self, held: &mut dyn crate::ccl::ty::TermHolder) -> bool {
        let memo = self.memo;
        super::held::rewrite_held_term(memo, held, |term| term.rewrite_held(self))
    }
}

/// A copy of a type variable carries its funkind variable's copy, made before the copy is
/// minted, and its bounds, kinding constraints, watches and suspended memberships, copied once
/// it is registered.
impl Copied for Type {
    fn copy_fixed(
        solver: &mut Solver,
        lim: Level,
        original: &Rc<InferVar>,
        telescope: &Telescope,
        target: FreshenLevel,
        cache: &mut FreshenCache,
        plan: &mut CopyPlan,
    ) -> crate::ccl::infer_var::TypeVarFixed {
        debug_assert!(
            original.fun_kind().level(solver) <= original.level(solver),
            "a type variable's funkind is available at its level"
        );
        // Each field of the original, and what the copy makes of it.
        let crate::ccl::infer_var::InferVarFields {
            // The copy's own.
            uid: (),
            // The target's level for the original's.
            level: (),
            // Minted by this solver.
            home: (),
            // Rescoped to the use ([`FreshenCache::copied_telescope`]).
            telescope: (),
            // A barrier variable's copy is one, under the copies of its opaque binders, below.
            opaque: (),
            // Freshened in `copy_recorded`, lower, upper and type kinds.
            bounds: (),
            // The original's funkind variable, copied below when it is above the cutoff.
            fun_kind: (),
            // Freshened, each obligation's frames copied (`freshen_watches`).
            watches: (),
            // A memo of the variables reading this one under substitutions, minted afresh as
            // the copy is read; the memberships recorded on them come across in `copy_recorded`.
            suspensions: (),
            // `mark_named_domain`, in `copy_recorded`.
            named_domain: (),
            // `inherit_stands_for`, in `copy_recorded`.
            stands_for: (),
            // `inherit_witness_placement_renamed`, in `copy_recorded`.
            witness_scopes: (),
            // A barrier variable's checks: each upper bound's report comes across with it, in
            // `copy_recorded`, and the copy is checked afresh.
            barrier: (),
        } = original.fields(solver);
        // Freshen the kind through the same cache as the bounds, so both retain their witness
        // correspondences. A type and its suspension share one kind. Lowering one of the type
        // variables into a monomorphic binding can leave that kind below the copy's cutoff.
        let fun_kind = plan.mint(solver, lim, original.fun_kind(), target, cache);
        // A barrier variable's copy is one, standing under the copies of its opaque binders: an
        // instance binds its own copy of each binder its definition binds. The copied telescope
        // holds them, as the original's holds the originals.
        let opaque = original.opaque().map(|opaque| {
            let opaque: Rc<[crate::ccl::Name]> = opaque
                .iter()
                .map(|n| cache.binders.get(n).cloned().unwrap_or_else(|| n.clone()))
                .collect();
            debug_assert!(
                opaque.iter().all(|n| telescope.contains(n)),
                "a barrier variable's copy stands under the copies of its opaque binders"
            );
            opaque
        });
        crate::ccl::infer_var::TypeVarFixed::new(fun_kind, opaque)
    }

    fn prepare_identity(
        solver: &mut Solver,
        lim: Level,
        original: &Rc<InferVar>,
        copy: &Rc<InferVar>,
        target: FreshenLevel,
        cache: &mut FreshenCache,
        plan: &mut CopyPlan,
    ) {
        // The kinds the original sits under are this copy's kinds, whichever this walk
        // reaches first: a variable copied before the function it is a part of would
        // otherwise sit under the definition's kind, which nothing at the use relates to.
        for k in original.witness_scope_kinds(solver) {
            plan.mint(solver, lim, &k, target, cache);
        }
        copy.inherit_witness_placement_renamed(
            solver,
            original,
            |k| cache.copy_of(k).unwrap_or_else(|| Rc::clone(k)),
            |w| cache.witnesses.get(w).copied().unwrap_or(*w),
        );
        if original.names_domain(solver) {
            copy.mark_named_domain(solver);
        }
        copy.inherit_stands_for(solver, original);
    }

    fn copy_recorded(
        solver: &mut Solver,
        lim: Level,
        original: &Rc<InferVar>,
        copy: &Rc<InferVar>,
        target: FreshenLevel,
        cache: &mut FreshenCache,
    ) {
        // Snapshot bounds before recursing — the recursion may touch
        // other variables but must not see partially-mutated state.
        let (lows, ups, kinds, incoming, guarded) = {
            let s = original.bounds(solver);
            (
                Rc::clone(s.lower()),
                Rc::clone(s.upper()),
                s.type_kinds.clone(),
                s.incoming_variables().to_vec(),
                s.guarded_upper.clone(),
            )
        };
        // Freshen the bound's type *and* its edge substitutions' discharge
        // payloads: a payload is a captured argument *term* whose type
        // slots still reference the source graph's variables, so it is
        // freshened through the same `cache`.
        let new_lows: Vec<_> = lows
            .iter()
            .map(|b| Bound {
                origin: b.origin,
                self_subst: freshen_subst_payloads(solver, lim, &b.self_subst, target, cache),
                ty: freshen_above(solver, lim, &b.ty, target, cache),
                ty_subst: freshen_subst_payloads(solver, lim, &b.ty_subst, target, cache),
                rendered: Default::default(),
            })
            .collect();
        let new_ups: Vec<_> = ups
            .iter()
            .map(|b| Bound {
                origin: b.origin,
                self_subst: freshen_subst_payloads(solver, lim, &b.self_subst, target, cache),
                ty: freshen_above(solver, lim, &b.ty, target, cache),
                ty_subst: freshen_subst_payloads(solver, lim, &b.ty_subst, target, cache),
                rendered: Default::default(),
            })
            .collect();
        // Every instantiation gets its own copy of the kinding constraints. A
        // generalized definition's requirement is part of its scheme, so dropping
        // it here would make the requirement vanish at each use site — the
        // constraint would be checked on a variable nothing resolves and never on
        // the ones that do.
        let new_kinds: Vec<_> = kinds
            .iter()
            .map(|k| k.map_children(|t| freshen_above(solver, lim, t, target, cache)))
            .collect();
        // And of the guarded bounds, for the same reason: each instantiation's lower bounds
        // are checked under its own copy. The guard is freshened as the refinement it is, on
        // the copy of the variable it guards.
        let new_guarded: Vec<_> = guarded
            .iter()
            .map(|g| crate::ccl::infer_var::GuardedBound {
                guard: freshen_above(solver, lim, &g.guard, target, cache),
                bound: Bound {
                    origin: g.bound.origin,
                    self_subst: freshen_subst_payloads(
                        solver,
                        lim,
                        &g.bound.self_subst,
                        target,
                        cache,
                    ),
                    ty: freshen_above(solver, lim, &g.bound.ty, target, cache),
                    ty_subst: freshen_subst_payloads(solver, lim, &g.bound.ty_subst, target, cache),
                    rendered: Default::default(),
                },
            })
            .collect();
        let (new_lows, new_ups, new_kinds, new_guarded) =
            if let Some(renames) = cache.definition_renames() {
                let _f = crate::ccl::provenance::copy_frame("infer.instance_binders");
                instance_bound_records(solver, (new_lows, new_ups, new_kinds, new_guarded), renames)
            } else {
                (new_lows, new_ups, new_kinds, new_guarded)
            };
        let s = copy.bounds_mut(solver);
        s.set_lower(new_lows);
        s.set_upper(new_ups);
        s.type_kinds = new_kinds;
        s.guarded_upper = new_guarded;
        for other in incoming {
            let other = freshen_handle(solver, lim, &other, target, cache);
            if other.level(solver) == copy.level(solver) {
                copy.record_incoming_variable(solver, other);
            }
        }
        // A suspension's kinds are decided on it, and so on its copy
        // ([`crate::ccl::infer_var::SuspendedMembership`]).
        for m in crate::ccl::infer_var::suspended_memberships_of(solver, original) {
            let kind = m
                .kind
                .map_children(|t| freshen_above(solver, lim, t, target, cache));
            let witnesses = m
                .witnesses
                .map_types(|t| freshen_above(solver, lim, t, target, cache));
            crate::ccl::infer_var::record_suspended_membership(
                solver,
                crate::ccl::infer_var::SuspendedMembership {
                    var: Rc::clone(copy),
                    kind,
                    witnesses,
                    origin: m.origin,
                },
            );
        }
        // And a membership recorded on a reading of the original, which only the original's
        // suspensions reach: the copy reads the same way, and the kind is decided on that.
        let readings: Vec<Rc<InferVar>> = original
            .suspensions(solver)
            .iter()
            .map(|(_, held)| Rc::clone(held))
            .filter(|held| crate::ccl::infer_var::has_suspended_memberships(solver, held))
            .collect();
        for held in readings {
            freshen_above(solver, lim, &Type::Infer(held), target, cache);
        }
        let watches = original.watches(solver).to_vec();
        if original.is_barrier() {
            // An upper bound's report is the edge's that recorded it, the copy's too.
            for (i, upper) in original.barrier_uppers(solver).iter().enumerate() {
                if let Some(report) = &upper.report {
                    copy.report_upper(solver, i, Rc::clone(report));
                }
            }
            // A barrier variable is never an operand, so the copy records the watch
            // without `TraitObligation::watch`, which would make it one.
            freshen_watches(
                solver,
                lim,
                watches,
                &|solver, _, obligation, pos, _| {
                    copy.watches_mut(solver).push((Rc::clone(obligation), pos))
                },
                target,
                cache,
            );
        } else {
            freshen_watches(
                solver,
                lim,
                watches,
                &|solver, from, obligation, pos, cache| {
                    obligation.copy_watch(
                        solver,
                        from,
                        pos,
                        original.uid,
                        copy,
                        cache.definition_renames(),
                    )
                },
                target,
                cache,
            );
        }
    }
}

/// How [`freshen_watches`] records a copy's watch on the freshened variable: given the original
/// obligation, its copy and the watched position.
type AttachWatch<'a> =
    dyn Fn(&mut Solver, &TraitObligation, &Rc<TraitObligation>, u8, &FreshenCache) + 'a;

/// Copy the trait obligations in `watches`, a variable's watch list, onto its freshened
/// counterpart: `attach` records the watch of each copy on it, given the original the copy
/// is of.
///
/// Runs *after* the bounds write-back, so an obligation reached through a bound has
/// already had its variables freshened into the cache and the copy's watches line up
/// with the copy's variables.
///
/// The clone is inserted into the cache **before** its associated positions are
/// freshened.
/// The obligation graph is cyclic — an obligation holds its output type, which holds
/// a variable, which watches the obligation — so freshening the output re-enters
/// here, and a clone that is not yet reachable would be minted twice: once per
/// operand, each watching a different copy, and neither ever narrowed by both
/// operands.
fn freshen_watches(
    solver: &mut Solver,
    lim: Level,
    watches: Vec<(Rc<TraitObligation>, u8)>,
    attach: &AttachWatch<'_>,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) {
    for (obligation, pos) in watches {
        let copy = freshen_handle(solver, lim, &obligation, target, cache);
        attach(solver, &obligation, &copy, pos, cache);
    }
}

/// A new copy of `obligation`: its candidates and state, and, once the copy is reachable, its
/// operands, associated types, effects and refinement inputs as this freshening copies them
/// ([`freshen_held`]).
fn copy_obligation(
    solver: &mut Solver,
    lim: Level,
    obligation: &Rc<TraitObligation>,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Rc<TraitObligation> {
    let copy = TraitObligation::new_from(solver, obligation, cache.site.as_ref());
    cache.record_copy(obligation, Rc::clone(&copy));
    CopyPlan(vec![Held::Obligation(Rc::clone(obligation))]).install(solver, lim, target, cache);
    copy
}

fn install_obligation(
    solver: &mut Solver,
    lim: Level,
    obligation: &Rc<TraitObligation>,
    copy: &Rc<TraitObligation>,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) {
    // A specialization clone turns the binding's own type parameters, the ones
    // one level above the cutoff, into variables; an assumption about one of
    // them no longer describes the copy. The parameters are told apart by identity:
    // a sibling definition's parameters can sit at the same level.
    let mut reset = false;
    if let Some(own) = cache.scope.own_params() {
        reset = copy.reset_for_specialization(&own);
        if reset {
            cache.reset_obligations.push(Rc::clone(copy));
        }
    }
    // What the copy assumes names enclosing definitions' parameters, which freshen to
    // themselves, and nested definitions' ones, which the copy re-mints through this cache.
    copy.map_assumptions(|t| freshen_above(solver, lim, t, target, cache));
    // A copy made for a use is answered under what the use assumes, where nothing the
    // definition assumed about its trait answers it: one assuming nothing, or one the reset
    // took the definition's own assumptions from.
    if reset || copy.assumptions().is_empty() {
        copy.assume_more(&cache.use_assumptions);
    }
    // Phase 2: now that re-entry finds the copy, freshen every operand, and the
    // output and the input expressions a refinement template builds from. An
    // operand the definition's operator minted is above the cutoff, and its copy
    // is reached here rather than only through the type being freshened: the
    // variable a literal flows into is reached through no type, and the copy
    // states its requirement whole only with it. An obligation the enclosing scope
    // minted has its operands at or below the cutoff; they freshen to themselves,
    // the copy watches none of them, and it states no requirement of the
    // definition's.
    for operand in obligation.operands().into_iter().flatten() {
        freshen_above(solver, lim, &operand, target, cache);
    }
    copy.set_assoc_types(
        obligation
            .assoc_types()
            .iter()
            .map(|ty| freshen_above(solver, lim, ty, target, cache))
            .collect(),
    );
    // What the copy selects is what its copies of the definition's associated effect types
    // hold.
    copy.set_effects(
        obligation
            .effects()
            .into_iter()
            .map(|(assoc, var)| (assoc, freshen_handle(solver, lim, &var, target, cache)))
            .collect(),
    );
    if let Some(renames) = cache.definition_renames() {
        let _f = crate::ccl::provenance::copy_frame("infer.instance_binders");
        instance_obligation(solver, copy, renames);
    }
    let _f = crate::ccl::provenance::copy_frame("infer.freshen_obligation_inputs");
    if let Some(operands) = copy.refinement_operands() {
        copy.set_refinement_operands(
            operands
                .into_iter()
                .map(|mut expr| {
                    freshen_expr_type_slots(solver, &mut expr, lim, target, cache);
                    if let Some(renames) = cache.definition_renames() {
                        crate::ccl::scope::rename_names_in_term(
                            &mut expr,
                            renames,
                            crate::ccl::Ids::Fresh,
                        );
                    }
                    expr
                })
                .collect(),
        );
    }
}

/// Freshen every type slot reachable from an expression, through one shared
/// [`FreshenCache`], recursing into child terms. Slot coverage is
/// [`TypedExpr::walk_type_slots_mut`]'s — `expr.ty`, the user annotation, each
/// binder's declared type, a `Cast`'s target — rather than enumerated here, so a
/// new type-slot-bearing variant cannot leave a clone with a mix of fresh and
/// original variables. Used to freshen a
/// specialization clone's whole subtree (`infer::solve::specialize_use`).
///
/// Refinement predicates carried on those types are freshened by the same walk
/// ([`super::transport::transport_refinement`]), so this walk reaches every type
/// in the AST. A definition's interior carries variables (e.g. `Proj` seeds)
/// that never appear in its root type; missing them would leave a clone with a
/// mix of fresh and original variables and coalesce to an unresolved type.
pub fn freshen_expr_type_slots(
    solver: &mut Solver,
    expr: &mut TypedExpr,
    lim: Level,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) {
    Copying::with(solver, lim, target, cache, |solver, copying| {
        super::transport::transport_term(solver, expr, copying);
    });
}

/// The copy of `obligation` this freshening makes: one exists where a variable it watches is
/// above the cutoff, and freshening that variable copies the obligation with it
/// ([`freshen_watches`]). An obligation has no level. If no copied watch reached it,
/// freshening copies it here.
fn freshen_obligation(
    solver: &mut Solver,
    lim: Level,
    obligation: &Rc<TraitObligation>,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Rc<TraitObligation> {
    freshen_handle(solver, lim, obligation, target, cache)
}

/// Freshen the payloads of a bound edge's substitution: each captured *term* has its type
/// slots renamed through `cache`. Renames and an unkeyed join carry no term, so only
/// [`crate::ccl::subst::Mapping::Discharge`] and keyed [`crate::ccl::subst::Mapping::Join`]
/// entries are touched.
fn freshen_subst_payloads(
    solver: &mut Solver,
    lim: Level,
    subst: &Subst,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Subst {
    Copying::with(solver, lim, target, cache, |solver, copying| {
        super::transport::transport_subst(solver, subst, copying)
    })
}

/// [`freshen_subst_payloads`] with no binder renamed: the payloads' type slots and the witness
/// half freshened through `cache`.
fn freshen_subst_payload_terms(
    solver: &mut Solver,
    lim: Level,
    subst: &Subst,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Subst {
    Copying::with(solver, lim, target, cache, |solver, copying| {
        copying.rename_names = false;
        super::transport::transport_subst(solver, subst, copying)
    })
}

#[cfg(test)]
mod tests {
    use super::super::type_level;
    use super::*;

    fn checked_instance(solver: &mut Solver, scheme: &PolyScheme) -> Instance {
        let instance = scheme.instantiate_with_params(
            solver,
            0,
            &Telescope::empty(),
            NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        for relation in &instance.bounds {
            super::super::constrain_subtype(
                solver,
                &relation.lower,
                &relation.upper,
                &mut super::super::ConstrainCache::new(),
            )
            .unwrap();
        }
        instance
    }

    #[test]
    fn a_polymorphic_type_instantiates_its_subtype_relations() {
        use crate::ccl::BaseType;
        use crate::ccl::ty::{PolyParam, TypeParam};
        let solver = &mut Solver::new();
        let a = TypeParam::opened("A", 1, None, None);
        let b = TypeParam::opened("B", 1, None, None);
        let lower = Type::Param(Rc::clone(&a));
        let upper = Type::Param(Rc::clone(&b));
        let poly = PolyType {
            params: [a, b]
                .into_iter()
                .map(|p| PolyParam::with_bound(p, None, None))
                .collect(),
            requires: Vec::new(),
            subtypes: vec![SubtypeRequirement::new(lower.clone(), upper.clone())],
            result_barriers: Vec::new(),
            memberships: Vec::new(),
            function_kinds: Default::default(),
            capability_scheme: Default::default(),
            body: Type::fun(lower, upper),
        };
        let scheme = PolyScheme::from_poly(0, poly);
        for base in [BaseType::Int, BaseType::String] {
            let instance = checked_instance(solver, &scheme);
            let Type::Fun {
                domain, codomain, ..
            } = instance.ty
            else {
                panic!("function")
            };
            let ty = Type::Base(base);
            super::super::constrain_subtype(
                solver,
                &ty,
                &domain,
                &mut super::super::ConstrainCache::new(),
            )
            .unwrap();
            super::super::constrain_subtype(
                solver,
                &codomain,
                &ty,
                &mut super::super::ConstrainCache::new(),
            )
            .unwrap();
            assert!(
                super::super::constrain_subtype(
                    solver,
                    &codomain,
                    &Type::Base(BaseType::Bool),
                    &mut super::super::ConstrainCache::new()
                )
                .is_err()
            );
        }
    }

    #[test]
    fn a_polymorphic_type_relates_families_at_each_argument() {
        use crate::ccl::BaseType;
        use crate::ccl::ty::{FamilyApp, PolyParam, TypeKind, TypeParam};
        use crate::ccl::{Lit, Name};
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let string = Type::Base(BaseType::String);
        let f = TypeParam::opened_family("F", 1, None, None, vec![int.clone()]);
        let g = TypeParam::opened_family("G", 1, None, None, vec![int.clone()]);
        let app = |p: &Rc<TypeParam>, arg: TypedExpr| {
            Type::FamilyApp(FamilyApp::new(
                Rc::clone(p),
                vec![HeldTerm::new(arg.with_ty(int.clone()))],
            ))
        };
        let mut pointwise = |p: &Rc<TypeParam>| {
            let k = Name::fresh("k");
            Type::family(
                solver,
                vec![(k.clone(), int.clone())],
                app(p, TypedExpr::var(k)),
            )
        };
        let lower = pointwise(&f);
        let upper = pointwise(&g);
        let body = Type::Tuple(vec![
            app(&f, TypedExpr::lit(Lit::int(1))),
            app(&g, TypedExpr::lit(Lit::int(1))),
            app(&f, TypedExpr::lit(Lit::int(2))),
            app(&g, TypedExpr::lit(Lit::int(2))),
        ]);
        let poly = PolyType {
            params: [f, g]
                .into_iter()
                .map(|param| PolyParam {
                    param,
                    kind: TypeKind::family(vec![int.clone()], None),
                    bound_at: None,
                    lower: Vec::new(),
                    upper: Vec::new(),
                })
                .collect(),
            requires: Vec::new(),
            subtypes: vec![SubtypeRequirement::new(lower, upper)],
            result_barriers: Vec::new(),
            memberships: Vec::new(),
            function_kinds: Default::default(),
            capability_scheme: Default::default(),
            body,
        };
        let scheme = PolyScheme::from_poly(0, poly);
        let constrain = |solver: &mut Solver, a, b| {
            super::super::constrain_subtype(solver, a, b, &mut super::super::ConstrainCache::new())
        };
        let Type::Tuple(parts) = checked_instance(solver, &scheme).ty else {
            panic!("tuple")
        };
        constrain(solver, &int, &parts[0]).unwrap();
        constrain(solver, &string, &parts[2]).unwrap();
        constrain(solver, &parts[1], &int).unwrap();
        constrain(solver, &parts[3], &string).unwrap();
        assert!(constrain(solver, &parts[1], &string).is_err());
    }

    #[test]
    fn calls_in_held_terms_read_their_own_instance_obligation() {
        use crate::ccl::expr::CallObligation;
        use crate::ccl::infer::solver::traits::StdTrait;
        use crate::ccl::{BinOpKind, CompareKind, Expr};
        let solver = &mut Solver::new();
        let p = Type::Infer(InferVar::fresh(solver, 1));
        let mut call = Expr::binop(
            Expr::var("x").with_ty(p.clone()),
            BinOpKind::Compare(CompareKind::Equals),
            Expr::var("x").with_ty(p.clone()),
        )
        .with_ty(Type::Base(BaseType::Bool));
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let trait_ = instances.std_trait(StdTrait::Equatable);
        let original = TraitObligation::new(
            &instances,
            trait_,
            vec![],
            call.node_id(),
            crate::ccl::infer_var::Origin::Node(call.node_id()),
        );
        original.watch(solver, &p, 0);
        original.watch(solver, &p, 1);
        *call.node.call_obligation_mut().unwrap() = CallObligation::placed(Rc::clone(&original));
        let body = Type::Tuple(vec![
            p,
            Type::refined_one(
                Type::Base(BaseType::Bool),
                Refinement::born(HeldTerm::new(call)),
            ),
        ]);
        let scheme = PolyScheme::poly(0, body).generalize(solver);
        let mut at_use = || {
            let at = NodeId::fresh();
            let instance = scheme.instantiate_with_params(
                solver,
                0,
                &Telescope::empty(),
                at.into(),
                &[],
                Default::default(),
            );
            let [requirement] = instance.requires.as_slice() else {
                panic!("one trait premise")
            };
            let proof = TraitObligation::new(
                &instances,
                requirement.trait_.clone(),
                Vec::new(),
                at,
                crate::ccl::infer_var::Origin::Node(at),
            );
            for (i, arg) in requirement.args.iter().enumerate() {
                proof.watch(solver, arg, i as u8);
            }
            let mut body = instance.ty;
            super::super::generalize::bind_premises([&mut body], std::slice::from_ref(&proof));
            let Type::Tuple(parts) = body else {
                panic!("tuple")
            };
            let [refinement] = parts[1].refinements() else {
                panic!("held operator")
            };
            let bound = refinement
                .predicate
                .node
                .call_obligation()
                .unwrap()
                .get()
                .unwrap();
            assert!(Rc::ptr_eq(&proof, bound));
            Rc::clone(bound)
        };
        assert!(!Rc::ptr_eq(&at_use(), &at_use()));
    }

    #[test]
    fn parameter_bounds_reach_a_parameter_named_only_by_a_family_bound() {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let scalar = crate::ccl::ty::TypeParam::opened("T", 1, Some(int.clone()), None);
        let key = crate::ccl::Name::fresh("k");
        let bound = Type::family(
            solver,
            vec![(key, int.clone())],
            Type::Param(Rc::clone(&scalar)),
        );
        let family =
            crate::ccl::ty::TypeParam::opened_family("F", 1, None, None, vec![int.clone()]);
        let mut scheme = PolyScheme::poly(0, Type::Hole);
        Rc::make_mut(&mut scheme.polymorphic).params.extend([
            crate::ccl::ty::PolyParam::with_bound(Rc::clone(&scalar), Some(int.clone()), None),
            crate::ccl::ty::PolyParam {
                param: Rc::clone(&family),
                kind: crate::ccl::ty::TypeKind::family(vec![int.clone()], Some(bound)),
                bound_at: None,
                lower: Vec::new(),
                upper: Vec::new(),
            },
        ]);
        let mut scheme_use = scheme.at_use(
            solver,
            0,
            &Telescope::empty(),
            NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        let target = FreshenLevel::At(0);
        let ParameterValue::Inferred(family_value) = scheme_use
            .cache
            .specialization_parameter(solver, 0, target, &family)
        else {
            panic!("the family has an inferred type");
        };
        let Type::Family {
            binders,
            body: family_body,
        } = &family_value
        else {
            panic!("the family has a typed index");
        };
        assert_eq!(binders[0].1, int);
        let name = binders[0].0.as_ref().unwrap();
        let bounds = scheme_use.parameter_bounds(solver);
        let scalar_body = scheme_use
            .cache
            .parameter_copy(scalar.id)
            .expect("family bound reaches T");
        assert_eq!(bounds.len(), 2);
        assert_eq!(bounds[0].lower, family_value);
        let Type::Family { body, .. } = &bounds[0].upper else {
            panic!("a bound on a family is pointwise");
        };
        assert_eq!(**body, scalar_body);
        assert_eq!(bounds[1], SubtypeRequirement::new(scalar_body, int));
        assert!(scheme_use.cache.parameter_copy(family.id).is_none());
        let arg = HeldTerm::new(TypedExpr::var(name).with_ty(Type::Base(BaseType::Int)));
        let app = Type::FamilyApp(crate::ccl::ty::FamilyApp::new(family, vec![arg]));
        assert_eq!(
            freshen_above(solver, 0, &app, target, &mut scheme_use.cache),
            **family_body
        );
    }

    #[test]
    fn a_copied_family_index_reads_the_copied_collection() {
        use crate::ccl::ty::{CollectionProjection, PolyParam, TypeParam};
        use crate::ccl::{Name, TypedExprNode};
        let solver = &mut Solver::new();
        let collection = Name::fresh("collection");
        let key = Name::fresh("key");
        let parameter = TypeParam::opened("C", 1, None, None);
        let collections = Type::Param(Rc::clone(&parameter));
        let keys = Type::CollectionProjection(CollectionProjection::keys(HeldTerm::new(
            TypedExpr::var(collection.clone()).with_ty(collections.clone()),
        )));
        let family = TypeParam::opened_family("F", 1, None, None, vec![collections, keys])
            .with_index_names([collection.clone(), key]);
        let mut scheme = PolyScheme::poly(0, Type::Hole);
        Rc::make_mut(&mut scheme.polymorphic).params.extend([
            PolyParam::with_bound(parameter, None, None),
            PolyParam {
                kind: crate::ccl::ty::TypeKind::family(family.index_domains().to_vec(), None),
                ..PolyParam::with_bound(Rc::clone(&family), None, None)
            },
        ]);
        let mut instance = scheme.at_use(
            solver,
            0,
            &Telescope::empty(),
            NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        let ParameterValue::Inferred(Type::Family { binders, .. }) = instance
            .cache
            .specialization_parameter(solver, 0, FreshenLevel::At(0), &family)
        else {
            panic!("an inferred family");
        };
        let [(Some(copy), domain), (_, Type::CollectionProjection(keys))] = binders.as_slice()
        else {
            panic!("the collection and its key");
        };
        assert_ne!(copy, &collection);
        assert!(matches!(&keys.term.node, TypedExprNode::Var(name) if name == copy));
        assert_eq!(&keys.term.ty, domain);
    }

    #[test]
    fn a_copied_family_domain_reads_the_earlier_binder_in_the_copy() {
        use crate::ccl::ty::{CollectionProjection, TypeParam};
        use crate::ccl::{Name, TypedExprNode};

        let solver = &mut Solver::new();
        let collection = Name::fresh("collection");
        let key = Name::fresh("key");
        let collections = Type::Param(TypeParam::opened("C", 1, None, None));
        let read = HeldTerm::new(TypedExpr::var(collection.clone()).with_ty(collections.clone()));
        let keys = Type::CollectionProjection(CollectionProjection::keys(read));
        let family = Type::family(
            solver,
            vec![(collection.clone(), collections), (key, keys)],
            Type::Base(BaseType::Int),
        );
        let mut cache = FreshenCache {
            scope: FreshenScope::Instance {
                definition: Telescope::empty(),
                site: Telescope::empty(),
            },
            ..Default::default()
        };
        let Type::Family { binders, .. } =
            freshen_above(solver, 0, &family, FreshenLevel::At(0), &mut cache)
        else {
            panic!("a copied family");
        };
        let [(Some(copy), domain), (_, Type::CollectionProjection(keys))] = binders.as_slice()
        else {
            panic!("the copied collection and its key domain");
        };
        assert_ne!(copy, &collection);
        assert!(matches!(&keys.term.node, TypedExprNode::Var(name) if name == copy));
        assert_eq!(&keys.term.ty, domain);
    }

    #[test]
    fn an_instantiated_bound_reads_its_capture_under_the_premise_binder() {
        let solver = &mut Solver::new();
        let local = crate::ccl::Name::fresh("local");
        let telescope = Telescope::empty().extended(local.clone());
        solver
            .binder_domains
            .insert(local.clone(), Type::Base(BaseType::Int));
        let root = InferVar::fresh_in(solver, 1, &telescope);
        let captured = InferVar::fresh_in(solver, 0, &telescope);
        root.bounds_mut(solver)
            .set_lower(vec![Bound::conc(Type::Infer(Rc::clone(&captured)))]);
        let scheme = PolyScheme::poly(0, Type::Infer(root)).generalize(solver);
        let instance = scheme.instantiate_with_params(
            solver,
            0,
            &Telescope::empty(),
            NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        let [relation] = &instance.bounds[..] else {
            panic!("one lower bound");
        };
        let Type::Infer(reading) = &relation.lower else {
            panic!("a captured variable read under its new frame");
        };
        let [(renamed, _)] = &relation.context.as_ref().unwrap().binders[..] else {
            panic!("one premise binder");
        };
        assert!(!Rc::ptr_eq(reading, &captured));
        assert!(reading.telescope.contains(renamed));
        assert!(!reading.telescope.contains(&local));
    }

    #[test]
    fn binder_discovery_precedes_copying_and_stops_at_retained_records() {
        let solver = &mut Solver::new();
        let local = crate::ccl::Name::fresh("local");
        let not_copied = crate::ccl::Name::fresh("not_copied");
        let root = InferVar::fresh(solver, 1);
        let nested = InferVar::fresh_in(solver, 1, &Telescope::empty().extended(local.clone()));
        let captured = InferVar::fresh(solver, 0);
        let hidden =
            InferVar::fresh_in(solver, 1, &Telescope::empty().extended(not_copied.clone()));
        captured
            .bounds_mut(solver)
            .set_lower(vec![Bound::conc(Type::Infer(hidden))]);
        root.bounds_mut(solver)
            .set_lower(vec![Bound::conc(Type::Tuple(vec![
                Type::Infer(nested),
                Type::Infer(captured),
            ]))]);
        let mut cache = FreshenCache {
            scope: FreshenScope::Instance {
                definition: Telescope::empty(),
                site: Telescope::empty(),
            },
            ..Default::default()
        };
        cache.plan_binders(solver, 0, |walk| {
            Type::Infer(Rc::clone(&root)).walk_held(walk)
        });
        assert!(cache.binders.contains_key(&local));
        assert!(!cache.binders.contains_key(&not_copied));
        assert!(cache.copies.is_empty());
    }

    #[test]
    fn a_definition_plan_keeps_names_introduced_by_opening_in_the_copy() {
        let solver = &mut Solver::new();
        let source = crate::ccl::Name::fresh("source");
        let definition = Telescope::empty();
        let scope = definition.extended(source.clone());
        solver
            .binder_domains
            .insert(source.clone(), Type::Base(BaseType::Int));
        let body = Type::Infer(InferVar::fresh_in(solver, 1, &scope));
        let family = Type::Family {
            binders: vec![(None, Type::Base(BaseType::Int))],
            body: Box::new(body),
        };
        let scheme = PolyScheme::poly(0, family).generalize(solver);
        let mut scheme_use = scheme.at_use(
            solver,
            0,
            &Telescope::empty(),
            NodeId::fresh().into(),
            &[],
            Default::default(),
        );
        let plan = scheme_use.cache.binders.clone();
        let Type::Family { binders, .. } = scheme_use.body(solver) else {
            panic!("an opened family closes again");
        };
        assert_eq!(scheme_use.cache.binders, plan);
        assert_ne!(plan[&source], source);
        let name = binders[0].0.as_ref().expect("opening named the binder");
        assert_eq!(scheme_use.cache.binder_name(name), *name);
        assert_eq!(scheme_use.cache.binders, plan);
        let renamed = scheme_use.cache.copied_telescope(&scope);
        assert!(renamed.contains(&plan[&source]));
        assert!(!renamed.contains(&source));
        assert!(scheme_use.cache.copied_telescopes.get(&scope).is_some());
        assert!(
            scheme_use
                .cache
                .copied_telescope(&scope)
                .contains(&plan[&source])
        );
    }

    #[test]
    fn a_scheme_instantiates_binders_named_only_in_a_requirement() {
        let solver = &mut Solver::new();
        let local = crate::ccl::Name::solver_arg(None);
        solver
            .binder_domains
            .insert(local.clone(), Type::Base(BaseType::Int));
        let captured = Type::Infer(InferVar::fresh_in(
            solver,
            1,
            &Telescope::empty().extended(local.clone()),
        ));
        let member = Rc::new(TraitRequirement {
            trait_: crate::ccl::infer::solver::traits::Trait::method("member"),
            args: vec![captured],
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            assoc: Vec::new(),
            binders: vec![(local.clone(), Type::Base(BaseType::Int))],
            output_refinement: None,
            at: None,
            obligation_source: None,
        });
        let instance = PolyScheme::poly(0, Type::Base(BaseType::Int))
            .with_requires(vec![member])
            .generalize(solver)
            .instantiate_with_params(
                solver,
                0,
                &Telescope::empty(),
                NodeId::PLACEHOLDER.into(),
                &[],
                HashMap::new(),
            );
        let Type::Infer(copy) = &instance.requires[0].args[0] else {
            panic!("the requirement has one fresh operand");
        };
        let [(renamed, _)] = &instance.requires[0].binders[..] else {
            panic!("one quantified requirement binder");
        };
        assert!(copy.telescope.contains(renamed));
        assert!(!copy.telescope.contains(&local));
    }

    #[test]
    fn an_ordering_copy_transports_known_capability_operands() {
        use crate::ccl::capabilities::{CapabilitySet, Effect, Raised};
        use crate::ccl::provenance::NodeId;
        let solver = &mut Solver::new();
        let original = InferVar::fresh(solver, 1);
        let caps = Capabilities::known(CapabilitySet {
            causes: [Effect::Raise(Raised::at(
                NodeId::PLACEHOLDER,
                Type::Infer(Rc::clone(&original)),
            ))]
            .into_iter()
            .collect(),
            ..Default::default()
        });
        let ordering = Requirement::orderable_if_required_by(
            solver,
            Type::Base(BaseType::Int),
            caps,
            NodeId::PLACEHOLDER,
            NodeId::PLACEHOLDER,
            None,
            Vec::new(),
        );
        let mut cache = FreshenCache::new();
        let copy = freshen_requirement(solver, 0, &ordering, FreshenLevel::At(0), &mut cache);
        let known = copy.ordering().unwrap().capabilities.known_set().unwrap();
        let Some(Effect::Raise(raised)) = known.causes.iter().next() else {
            panic!("copied raise")
        };
        let expected = cache
            .copy_of(&original)
            .expect("the raised type was copied");
        assert_eq!(raised.ty, Type::Infer(expected));
    }

    #[test]
    fn an_ordering_operand_can_have_a_bound_naming_the_same_proof() {
        use crate::ccl::capabilities::CapabilitySet;
        use crate::ccl::provenance::NodeId;
        let solver = &mut Solver::new();
        let positions = InferVar::fresh(solver, 1);
        let requirement = Requirement::orderable_if_required_by(
            solver,
            Type::Infer(Rc::clone(&positions)),
            Capabilities::none(),
            NodeId::PLACEHOLDER,
            NodeId::PLACEHOLDER,
            None,
            Vec::new(),
        );
        let bound = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: Capabilities::known(CapabilitySet {
                requires: [requirement.clone()].into_iter().collect(),
                ..Default::default()
            }),
        };
        positions
            .bounds_mut(solver)
            .set_lower(vec![Bound::conc(bound)]);
        let mut cache = FreshenCache::new();
        let copied = freshen_requirement(solver, 0, &requirement, FreshenLevel::At(0), &mut cache);
        let Type::Infer(copy) = &copied.ordering().unwrap().positions else {
            panic!("a copied operand is a variable");
        };
        assert!(!Rc::ptr_eq(copy, &positions));
        let Type::Fun { capabilities, .. } = &copy.bounds(solver).lower()[0].ty else {
            panic!("the copied operand carries its bound");
        };
        assert_eq!(
            capabilities.known_set().unwrap().requires.iter().next(),
            Some(&copied)
        );
        assert!(cache.assembling_orderings.is_empty() && cache.deferred_records.0.is_empty());
    }

    #[test]
    fn one_invocation_reuses_the_transformed_annotation_of_a_shared_term() {
        let solver = &mut Solver::new();
        let original = InferVar::fresh(solver, 1);
        let held = HeldTerm::new(TypedExpr::var("p").with_ty(Type::Infer(Rc::clone(&original))));
        let ty = Type::Tuple(vec![
            Type::refined_one(Type::Base(BaseType::Int), Refinement::sharing(&held)),
            Type::refined_one(Type::Base(BaseType::Bool), Refinement::sharing(&held)),
        ]);
        let mut cache = FreshenCache::new();
        let Type::Tuple(types) = freshen_above(solver, 0, &ty, FreshenLevel::At(0), &mut cache)
        else {
            panic!("a tuple copies to a tuple")
        };
        let a = &types[0].refinements()[0].predicate;
        let b = &types[1].refinements()[0].predicate;
        assert!(Rc::ptr_eq(a, b));
        assert!(!Rc::ptr_eq(a, &held));
        assert_eq!(a.ty, Type::Infer(cache.copy_of(&original).unwrap()));
    }

    #[test]
    fn a_variable_only_capability_union_shares_within_one_freshening() {
        use crate::ccl::capabilities::of_parts_in;
        let solver = &mut Solver::new();
        let cap = Capabilities::var(CapabilityVar::fresh(solver, 1, &Telescope::empty()));
        let union = of_parts_in(solver, &[&cap, &Capabilities::none()]);
        let copy = |solver: &mut Solver, cache: &mut FreshenCache| {
            Copying::with(solver, 0, FreshenLevel::At(1), cache, |solver, copying| {
                super::super::transport::transport_capabilities(solver, &union, Side::Both, copying)
            })
        };
        let mut cache = FreshenCache::new();
        let first = copy(solver, &mut cache);
        let again = copy(solver, &mut cache);
        let other = copy(solver, &mut FreshenCache::new());
        assert!(std::ptr::eq(first.repr(), again.repr()));
        assert!(!std::ptr::eq(first.repr(), other.repr()));
        assert_ne!(first, other);
    }

    #[test]
    fn independent_roots_share_the_held_copy_but_independent_freshenings_do_not() {
        let solver = &mut Solver::new();
        let source = InferVar::fresh(solver, 1);
        let held = HeldTerm::new(TypedExpr::var("p").with_ty(Type::Infer(Rc::clone(&source))));
        let predicate = |base| Type::refined_one(Type::Base(base), Refinement::sharing(&held));
        let mut cache = FreshenCache::new();
        let a = freshen_above(
            solver,
            0,
            &predicate(BaseType::Int),
            FreshenLevel::At(0),
            &mut cache,
        );
        let b = freshen_above(
            solver,
            0,
            &predicate(BaseType::Bool),
            FreshenLevel::At(0),
            &mut cache,
        );
        let c = freshen_above(
            solver,
            0,
            &predicate(BaseType::Int),
            FreshenLevel::At(0),
            &mut FreshenCache::new(),
        );
        let a = &a.refinements()[0].predicate;
        let b = &b.refinements()[0].predicate;
        let c = &c.refinements()[0].predicate;
        assert!(Rc::ptr_eq(a, b));
        assert!(!Rc::ptr_eq(a, c));
        assert_eq!(a.ty, Type::Infer(cache.copy_of(&source).unwrap()));
    }

    #[test]
    fn a_discharge_shares_the_transport_of_its_held_term() {
        let solver = &mut Solver::new();
        let source = InferVar::fresh(solver, 1);
        let term = HeldTerm::new(TypedExpr::var("sum").with_ty(Type::Infer(Rc::clone(&source))));
        let frame = Subst::eliminating(Rc::clone(&term));
        let cutoff = 0;
        let at = FreshenLevel::At(0);
        let mut cache = FreshenCache::new();
        let left = freshen_subst_payloads(solver, cutoff, &frame, at, &mut cache);
        let right = freshen_subst_payloads(solver, cutoff, &frame, at, &mut cache);
        let (left, _) = left.top_elim().unwrap();
        let (right, _) = right.top_elim().unwrap();
        assert!(Rc::ptr_eq(&left, &right));
        assert!(!Rc::ptr_eq(&term, &left));
        assert_eq!(left.ty, Type::Infer(cache.copy_of(&source).unwrap()));
    }

    #[test]
    fn held_copy_memo_distinguishes_edge_naming_modes_and_level_revisions() {
        let solver = &mut Solver::new();
        let term = HeldTerm::new(TypedExpr::var("p").with_ty(Type::Base(BaseType::Int)));
        let mut cache = FreshenCache::new();
        let copy = |solver: &mut Solver, cache: &mut FreshenCache, rename_names| {
            Copying::with(solver, 0, FreshenLevel::At(0), cache, |solver, copying| {
                copying.rename_names = rename_names;
                super::super::transport::transport_held_term(
                    solver,
                    &term,
                    "infer.transport_predicate",
                    copying,
                )
            })
        };
        let a = copy(solver, &mut cache, true);
        let b = copy(solver, &mut cache, false);
        assert!(!Rc::ptr_eq(&a, &b));
        assert!(Rc::ptr_eq(&a, &copy(solver, &mut cache, true)));
        assert!(Rc::ptr_eq(&b, &copy(solver, &mut cache, false)));
        let changed = InferVar::fresh(solver, 1);
        changed.lower_level(solver, 0);
        assert!(!Rc::ptr_eq(&a, &copy(solver, &mut cache, true)));
    }

    #[test]
    fn a_written_sum_binder_is_renamed_once_in_each_freshening() {
        let solver = &mut Solver::new();
        let result = Type::Infer(InferVar::fresh(solver, 1));
        let sum = Type::sum_over(
            crate::ccl::ty::TypeKind::Enumerated(vec![Type::UIntRange(2), Type::UIntRange(3)]),
            None,
            result,
        );
        let mut cache = FreshenCache::new();
        let first = freshen_above(solver, 0, &sum, FreshenLevel::At(1), &mut cache);
        let again = freshen_above(solver, 0, &sum, FreshenLevel::At(1), &mut cache);
        let other = freshen_above(
            solver,
            0,
            &sum,
            FreshenLevel::At(1),
            &mut FreshenCache::new(),
        );
        let witness = |sum: &Type| *sum.sum().expect("a written sum")[0].id();
        assert_eq!(witness(&first), witness(&again));
        assert_ne!(witness(&first), witness(&sum));
        assert_ne!(witness(&first), witness(&other));
        assert_eq!(again.domain(), Some(Type::WitnessRef(witness(&first))));
        let Some(Type::Infer(result)) = first.codomain() else {
            panic!("the copied result is an inference variable");
        };
        assert_eq!(
            result.witness_scopes(solver),
            &[crate::ccl::infer_var::WitnessScope::Binders(vec![witness(
                &first
            )])]
        );
    }

    #[test]
    fn a_held_copy_is_shared_only_under_its_witness_correspondence() {
        use crate::ccl::{TypeKind, Witness};
        let solver = &mut Solver::new();
        let from = *Witness::mint(TypeKind::UIntRanges).id();
        let to = *Witness::mint(TypeKind::UIntRanges).id();
        let term = HeldTerm::new(TypedExpr::var("p").with_ty(Type::WitnessRef(from)));
        let mut cache = FreshenCache::new();
        Copying::with(
            solver,
            0,
            FreshenLevel::At(0),
            &mut cache,
            |solver, copying| {
                let a = super::super::transport::transport_held_term(
                    solver,
                    &term,
                    "infer.transport_predicate",
                    copying,
                );
                let b = super::super::transport::transport_held_term(
                    solver,
                    &term,
                    "infer.transport_predicate",
                    copying,
                );
                assert!(Rc::ptr_eq(&a, &b));
                copying.cache.record_witness(from, to);
                let c = super::super::transport::transport_held_term(
                    solver,
                    &term,
                    "infer.transport_predicate",
                    copying,
                );
                assert!(!Rc::ptr_eq(&a, &c));
                assert_eq!(c.ty, Type::WitnessRef(to));
            },
        );
    }

    #[test]
    fn a_copy_places_only_variables_it_allocated() {
        let solver = &mut Solver::new();
        let mut cache = FreshenCache::new();
        let original = InferVar::fresh(solver, 1);
        let first = freshen_above(
            solver,
            0,
            &Type::Infer(Rc::clone(&original)),
            FreshenLevel::At(1),
            &mut cache,
        );
        let unrelated = InferVar::fresh(solver, 0);
        let kind = FunKindVar::fresh(solver, 1, &Telescope::empty());
        let function = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Var(Rc::clone(&kind)),
            domain: Box::new(Type::Infer(Rc::clone(&unrelated))),
            codomain: Box::new(Type::Infer(original)),
            capabilities: Capabilities::none(),
        };
        let copied = freshen_above(solver, 0, &function, FreshenLevel::At(1), &mut cache);
        let Type::Fun {
            fun_kind: FunKind::Var(kind),
            codomain,
            ..
        } = copied
        else {
            panic!("expected a copied function");
        };
        let Type::Infer(owned) = first else {
            panic!("expected a copied variable")
        };
        assert_eq!(*codomain, Type::Infer(Rc::clone(&owned)));
        assert!(
            owned
                .witness_scope_kinds(solver)
                .iter()
                .any(|k| Rc::ptr_eq(k, &kind))
        );
        assert!(unrelated.witness_scope_kinds(solver).is_empty());
    }

    #[test]
    fn an_instance_suspends_shared_variables_in_held_terms() {
        let solver = &mut Solver::new();
        let x = crate::ccl::Name::raw("x");
        let y = crate::ccl::Name::raw("y");
        let telescope = Telescope::empty().extended(x.clone());
        let v = InferVar::fresh_in(solver, 0, &telescope);
        let term = HeldTerm::new(TypedExpr::var(x.clone()).with_ty(Type::Infer(Rc::clone(&v))));
        let ty =
            Type::CollectionProjection(crate::ccl::ty::CollectionProjection::witness_at(term, 0));
        let renamed = instance_type(solver, &ty, &[(x.clone(), y.clone())].into_iter().collect());
        let Type::CollectionProjection(p) = renamed else {
            panic!("expected a projection")
        };
        let Type::Infer(held) = &p.term.ty else {
            panic!("expected a suspended variable")
        };
        assert!(!Rc::ptr_eq(held, &v));
        assert!(held.telescope.contains(&y));
        assert!(!held.telescope.contains(&x));
    }

    use crate::ccl::Refinement;
    use crate::ccl::ty::{FunKind, FunKindVar, KindPin};
    use crate::ccl::{BaseType, InferVar};

    #[rstest::rstest]
    #[case::plain_before(KindPin::Plain, true)]
    #[case::plain_after(KindPin::Plain, false)]
    #[case::compute_before(KindPin::Compute, true)]
    #[case::compute_after(KindPin::Compute, false)]
    #[case::sum_before(KindPin::Sum(1), true)]
    #[case::sum_after(KindPin::Sum(1), false)]
    fn a_kind_proxy_preserves_the_pin_and_any_witness_range_at_instantiation(
        #[case] pin: KindPin,
        #[case] before: bool,
    ) {
        use crate::ccl::ty::{TypeKind, Witness};
        let range = TypeKind::Enumerated(vec![Type::UIntRange(3)]);
        let (kind, expected) = match pin {
            KindPin::Plain => (FunKind::Data(None), None),
            KindPin::Compute => (FunKind::Compute, None),
            KindPin::Sum(1) => (
                FunKind::Data(Some(Rc::new(vec![Witness::mint(range.clone())]))),
                Some(range),
            ),
            _ => unreachable!(),
        };
        let solver = &mut Solver::new();
        let original = FunKindVar::fresh(solver, 2, &Telescope::empty());
        if before {
            original.record(solver, kind.clone(), true);
        }
        let proxy = super::super::constrain::proxy_of(solver, &original, &[true], 1);
        if !before {
            original.record(solver, kind, true);
        }
        let check = |solver: &mut Solver, kind: &Rc<FunKindVar>| {
            assert_eq!(kind.resolved_in(solver), pin);
            let bounds = kind.lower(solver);
            assert_eq!(bounds.len(), usize::from(expected.is_some()));
            if let [source] = bounds.as_slice() {
                assert_eq!(source.witnesses().first().map(|w| w.type_kind()), expected);
            }
        };
        check(solver, &proxy);

        let mut cache = FreshenCache::new();
        let instance = freshen_handle(solver, 0, &proxy, FreshenLevel::At(1), &mut cache);
        assert!(!Rc::ptr_eq(&instance, &proxy));
        check(solver, &instance);
    }

    #[test]
    fn freshening_a_transaction_requirement_shares_its_realm_with_the_type() {
        use crate::ccl::capabilities::{Capability, LocatedCapability, Requirement};
        let solver = &mut Solver::new();
        let realm = Type::Infer(InferVar::fresh(solver, 5));
        let caps = CapabilityVar::fresh(solver, 5, &Telescope::empty());
        caps.record(
            solver,
            LocatedCapability {
                item: Capability::Requires(Requirement::transaction_in(&realm)),
                at: None,
            },
        );
        let mut cache = FreshenCache::new();
        let fresh = freshen_above(solver, 0, &realm, FreshenLevel::At(1), &mut cache);
        let copy = freshen_handle(solver, 0, &caps, FreshenLevel::At(1), &mut cache);
        assert_ne!(fresh, realm);
        assert_eq!(
            copy.resolved_set(solver).requires,
            [Requirement::transaction_in(&fresh)].into()
        );
    }

    #[test]
    fn freshening_mints_a_distinct_kind_var_per_instantiation() {
        let solver = &mut Solver::new();
        // A generalized function's kind must be decided per use. Freshening
        // a Fun whose kind is an unpinned var must mint a *new* FunKindVar (the pin
        // copied), not share the original — otherwise pinning one instantiation's
        // kind contaminates the other into a spurious `DomainJoinConflict`.
        let kv = FunKindVar::fresh(solver, 5, &Telescope::empty());
        kv.stamp_data(solver); // a def-intrinsic answer to carry onto each instantiation
        // A quantified domain (level > lim) so the Fun is instantiated, not
        // early-returned as a captured/monomorphic shape.
        let f = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Var(Rc::clone(&kv)),
            domain: Box::new(Type::Infer(InferVar::fresh(solver, 5))),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: Capabilities::none(),
        };
        let mut cache = FreshenCache::new();
        let fresh = freshen_above(solver, 0, &f, FreshenLevel::At(1), &mut cache);
        let Type::Fun {
            fun_kind: FunKind::Var(kv2),
            ..
        } = fresh
        else {
            panic!("expected a kind var on the freshened function");
        };
        assert_ne!(
            kv.uid, kv2.uid,
            "instantiation must mint a distinct kind var"
        );
        assert_eq!(
            kv2.resolved_in(solver),
            KindPin::Data,
            "the definition's pin is copied to the fresh var"
        );
        // Pinning the fresh instantiation must not reach back to the original.
        kv2.record(solver, FunKind::Compute, true);
        assert_eq!(
            kv.resolved_in(solver),
            KindPin::Data,
            "the original var stays decoupled from this instantiation"
        );
    }

    #[test]
    fn a_copied_guard_reads_its_own_kind() {
        use crate::ccl::capabilities::{Effect, LocatedCapability};
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let kind = FunKindVar::fresh(solver, 1, &scope);
        let source = CapabilityVar::fresh(solver, 1, &scope);
        let receiver = CapabilityVar::fresh(solver, 1, &scope);
        receiver.flows_from(
            solver,
            &source,
            Filter {
                when_data: Some(Rc::clone(&kind)),
                ..Filter::default()
            },
        );
        let raised = LocatedCapability {
            item: Capability::Causes(Effect::AffectWorld),
            at: None,
        };
        source.record(solver, raised.clone());
        let scheme = PolyScheme::poly(
            0,
            Type::Fun {
                binder: crate::ccl::FunBinder::None,
                fun_kind: FunKind::Var(Rc::clone(&kind)),
                domain: Box::new(Type::Base(BaseType::Int)),
                codomain: Box::new(Type::Base(BaseType::Int)),
                capabilities: Capabilities::var(Rc::clone(&receiver)),
            },
        );
        let instantiate = |solver: &mut Solver| {
            let Type::Fun {
                fun_kind: FunKind::Var(k),
                capabilities,
                ..
            } = scheme.instantiate(solver, 0)
            else {
                panic!("expected the guarded function")
            };
            let Repr::Var(v) = capabilities.repr() else {
                panic!("expected the copied capabilities")
            };
            (k, Rc::clone(v))
        };
        let (first_kind, first) = instantiate(solver);
        let (_, second) = instantiate(solver);
        assert!(first.resolved(solver).is_empty());
        first_kind.stamp_data(solver);
        assert!(first.resolved(solver).contains(&raised));
        assert!(second.resolved(solver).is_empty());
        assert!(receiver.resolved(solver).is_empty());
    }

    #[test]
    fn a_definition_not_the_use_site_determines_which_binders_are_copied() {
        use crate::ccl::Name;
        let captured = Name::fresh("captured");
        let local = Name::fresh("local");
        let use_binder = Name::fresh("use_site");
        let definition = Telescope::empty().extended(captured.clone());
        let original = definition.extended(local.clone());
        let mut cache = FreshenCache {
            scope: FreshenScope::Instance {
                definition: definition.clone(),
                site: Telescope::empty().extended(use_binder.clone()),
            },
            ..FreshenCache::new()
        };
        let copied = cache.copied_telescope(&original);
        assert!(copied.contains(&captured));
        assert!(!cache.binders.contains_key(&captured));
        assert!(copied.contains(&use_binder));
        assert!(!copied.contains(&local));
        assert!(copied.contains(&cache.binders[&local]));
        let mut second = FreshenCache {
            scope: FreshenScope::Instance {
                definition,
                site: Telescope::empty(),
            },
            ..FreshenCache::new()
        };
        let another = second.copied_telescope(&original);
        assert!(another.contains(&captured));
        assert_ne!(cache.binders[&local], second.binders[&local]);
        assert!(another.contains(&second.binders[&local]));
    }

    #[test]
    fn a_copied_filter_names_its_instance_types_and_places() {
        use crate::ccl::Name;
        use crate::ccl::capabilities::{Effect, Every, Raised};
        let solver = &mut Solver::new();
        let place = Name::fresh("place");
        let ty = Type::Infer(InferVar::fresh(solver, 1));
        let mut cache = FreshenCache {
            scope: FreshenScope::Specialization {
                scope: SpecializationScope {
                    definition: Telescope::empty(),
                    entered: Vec::new(),
                },
                own_params: Rc::from([]),
            },
            ..FreshenCache::new()
        };
        let copied = freshen_filter(
            solver,
            0,
            Filter {
                discharges: [Requirement::read(place.clone())].into_iter().collect(),
                stated: [Capability::Causes(Effect::Raise(Raised::at(
                    NodeId::fresh(),
                    ty.clone(),
                )))]
                .into_iter()
                .collect(),
                except: [Capability::Every(Every {
                    except: [Capability::Causes(Effect::Write(place.clone().into()))]
                        .into_iter()
                        .collect(),
                    ..Every::of_direction(true)
                })]
                .into_iter()
                .collect(),
                ..Filter::default()
            },
            FreshenLevel::At(0),
            &mut cache,
        );
        let renamed = cache
            .binders
            .get(&place)
            .expect("a place of the definition");
        assert!(
            copied
                .discharges
                .contains(&Requirement::read(renamed.clone()))
        );
        let Some(Capability::Every(top)) = copied.except.first() else {
            panic!("a top with an exclusion")
        };
        assert!(
            top.except
                .contains(&Capability::Causes(Effect::Write(renamed.clone().into())))
        );
        let Some(Capability::Causes(Effect::Raise(raised))) = copied.stated.first() else {
            panic!("a stated exception")
        };
        assert_ne!(raised.ty, ty);
        assert_eq!(
            raised.ty,
            freshen_above(solver, 0, &ty, FreshenLevel::At(0), &mut cache)
        );
    }

    /// A function whose funkind variable stands at the cutoff and whose only quantified content is
    /// a capability variable is still copied: each use collects its own capabilities.
    #[test]
    fn a_capability_variable_beside_a_shared_funkind_variable_is_copied() {
        let solver = &mut Solver::new();
        let kind = FunKindVar::fresh(solver, 0, &Telescope::empty());
        let quantified = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Var(Rc::clone(&kind)),
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: Capabilities::var(Rc::clone(&quantified)),
        };
        let Type::Fun {
            fun_kind: FunKind::Var(copied_kind),
            capabilities,
            ..
        } = PolyScheme::poly(0, ty).instantiate(solver, 0)
        else {
            panic!("expected a function with a funkind variable");
        };
        assert_eq!(
            copied_kind.uid, kind.uid,
            "a funkind variable at the cutoff is shared"
        );
        let Repr::Var(copy) = capabilities.repr() else {
            panic!("expected a capability variable");
        };
        assert_ne!(
            copy.uid, quantified.uid,
            "the capability variable above the cutoff is copied"
        );
    }

    /// The function `domain => Int` whose capabilities are `capabilities`.
    fn function_over(domain: Type, capabilities: &Rc<CapabilityVar>) -> Type {
        Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(domain),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: Capabilities::var(Rc::clone(capabilities)),
        }
    }

    /// A variable a scheme's capabilities flow into, which an instantiation keeps, holds the
    /// exception each use raises: the definition's exception reaches it extruded, so its type is
    /// a variable at the kept level that each instance's copy of the exception's type flows into.
    #[test]
    fn a_kept_variable_holds_the_exception_each_use_raises() {
        use crate::ccl::capabilities::{Effect, LocatedCapability, Raised};
        let solver = &mut Solver::new();
        let kept = CapabilityVar::fresh(solver, 0, &Telescope::empty());
        let quantified = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        let raised = InferVar::fresh(solver, 1);
        quantified.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::Raise(Raised::at(
                    NodeId::fresh(),
                    Type::Infer(Rc::clone(&raised)),
                ))),
                at: None,
            },
        );
        kept.flows_from(solver, &quantified, Filter::default());
        let ty = function_over(Type::Infer(Rc::clone(&raised)), &quantified);
        let Type::Fun { domain, .. } = PolyScheme::poly(0, ty).instantiate(solver, 0) else {
            panic!("expected a function");
        };
        // The use passes an `Int`, which its instance raises.
        super::super::constrain::constrain_subtype(
            solver,
            &Type::Base(BaseType::Int),
            &domain,
            &mut super::super::constrain::ConstrainCache::new(),
        )
        .expect("an Int argument");
        let types: Vec<_> = kept
            .resolved(solver)
            .iter()
            .filter_map(|c| match &c.item {
                Capability::Causes(Effect::Raise(r)) => Some(r.resolved(solver)),
                _ => None,
            })
            .collect();
        assert_eq!(types, vec![Some(Type::Base(BaseType::Int))]);
    }

    /// Lowering a capability variable lowers each deeper variable it pushes into, as lowering an
    /// inference variable lowers its bounds: an instantiation then keeps that variable, which
    /// holds what the lowered one comes to hold later.
    #[test]
    fn lowering_a_capability_variable_lowers_what_it_pushes_into() {
        use crate::ccl::capabilities::{Effect, LocatedCapability};
        let solver = &mut Solver::new();
        let source = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        let downstream = CapabilityVar::fresh(solver, 1, &Telescope::empty());
        downstream.flows_from(solver, &source, Filter::default());
        let int = || Type::Base(BaseType::Int);
        super::super::constrain::lower_levels(solver, &function_over(int(), &source), 0);
        assert_eq!(downstream.level(solver), 0);
        let Type::Fun { capabilities, .. } =
            PolyScheme::poly(0, function_over(int(), &downstream)).instantiate(solver, 0)
        else {
            panic!("expected a function");
        };
        let Repr::Var(instance) = capabilities.repr() else {
            panic!("expected a capability variable");
        };
        assert_eq!(instance.uid, downstream.uid, "the instantiation keeps it");
        let affects_world = Capability::Causes(Effect::AffectWorld);
        source.record(
            solver,
            LocatedCapability {
                item: affects_world.clone(),
                at: None,
            },
        );
        assert!(
            instance
                .resolved(solver)
                .iter()
                .any(|c| c.item == affects_world)
        );
    }

    /// A function with concrete structural positions still reports the level of a variable
    /// in a nested refinement's predicate, and freshens it for a use.
    #[test]
    fn a_variable_reachable_only_through_a_predicate_is_freshened() {
        let solver = &mut Solver::new();
        let quantified = InferVar::fresh(solver, 5);
        // A predicate term whose *type slot* holds the quantified variable.
        let predicate = HeldTerm::new(
            TypedExpr::lit(crate::ccl::Lit::Bool(true))
                .with_ty(Type::Infer(Rc::clone(&quantified))),
        );
        let refined_domain = Type::refined_one(Type::UIntRange(3), Refinement::sharing(&predicate));
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(refined_domain),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: Capabilities::none(),
        };
        assert_eq!(type_level(solver, &ty), 0);
        assert_eq!(super::super::levels::copy_level(solver, &ty), 5);

        let mut cache = FreshenCache::new();
        let fresh = freshen_above(solver, 0, &ty, FreshenLevel::At(1), &mut cache);

        let Type::Fun { domain, .. } = &fresh else {
            panic!("expected a function type");
        };
        let [r] = domain.refinements() else {
            panic!("expected the refinement to survive freshening");
        };
        let Type::Infer(v) = &r.predicate.ty else {
            panic!("expected the predicate's type slot to stay a variable");
        };
        assert_ne!(
            v.uid, quantified.uid,
            "a quantified variable reachable only through a predicate must be \
             freshened — sharing it with the definition mints a duplicate \
             specialization"
        );
    }

    /// A copy keeps the original's edge into a variable the freshening leaves in place, beside
    /// the original's own. An edge into a variable it copies comes across with that variable's
    /// copy instead.
    #[test]
    fn a_capability_copy_keeps_its_edge_into_a_variable_left_in_place() {
        use crate::ccl::capabilities::Filter;
        let solver = &mut Solver::new();
        let original = CapabilityVar::fresh(solver, 2, &Telescope::empty());
        let kept = CapabilityVar::fresh(solver, 0, &Telescope::empty());
        let copied_sink = CapabilityVar::fresh(solver, 2, &Telescope::empty());
        kept.flows_from(solver, &original, Filter::default());
        copied_sink.flows_from(solver, &original, Filter::default());
        let function = |capabilities, codomain| Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(codomain),
            capabilities,
        };
        let ty = function(
            Capabilities::var(Rc::clone(&original)),
            function(
                Capabilities::var(Rc::clone(&copied_sink)),
                Type::Base(BaseType::Int),
            ),
        );
        let mut cache = FreshenCache::new();
        freshen_above(solver, 1, &ty, FreshenLevel::At(1), &mut cache);
        let copy = cache
            .copy_of(&original)
            .expect("above the cutoff, so copied");
        let sink_copy = cache
            .copy_of(&copied_sink)
            .expect("above the cutoff, so copied");
        let sources = |v: &CapabilityVar, solver: &Solver| -> Vec<CapabilityVarId> {
            v.incoming_chains(solver)
                .into_iter()
                .map(|(s, _)| s.uid)
                .chain(v.pushed_from(solver).into_iter().map(|s| s.uid))
                .collect()
        };
        let into_kept = sources(&kept, solver);
        assert!(
            into_kept.contains(&original.uid) && into_kept.contains(&copy.uid),
            "{into_kept:?}"
        );
        assert!(sources(&sink_copy, solver).contains(&copy.uid));
        assert!(!sources(&copied_sink, solver).contains(&copy.uid));
    }

    #[test]
    fn a_fixed_kind_can_record_a_candidate_reaching_its_copy_holder() {
        let solver = &mut Solver::new();
        let v = InferVar::fresh(solver, 1);
        let kind = Rc::clone(v.fun_kind());
        let sum = FunKind::Data(Some(Rc::new(vec![crate::ccl::Witness::mint(
            crate::ccl::TypeKind::Enumerated(vec![Type::Infer(Rc::clone(&v))]),
        )])));
        kind.record(solver, sum, true);
        let mut cache = FreshenCache::new();
        let copied = freshen_above(
            solver,
            0,
            &Type::Infer(Rc::clone(&v)),
            FreshenLevel::At(0),
            &mut cache,
        );
        let Type::Infer(copy) = copied else {
            unreachable!()
        };
        assert_ne!(copy.uid, v.uid);
        let copied_kind = copy.fun_kind();
        assert_ne!(copied_kind.uid, kind.uid);
        let candidate = copied_kind
            .lower_edges(solver)
            .into_iter()
            .find_map(|(k, _)| {
                if let FunKind::Data(Some(witnesses)) = k {
                    Some(witnesses)
                } else {
                    None
                }
            })
            .expect("the recorded candidate is installed");
        let crate::ccl::TypeKind::Enumerated(types) = candidate[0].type_kind() else {
            unreachable!()
        };
        assert_eq!(types[0], Type::Infer(Rc::clone(&copy)));
        assert!(cache.deferred_records.0.is_empty());
        assert!(cache.deferred_installation.is_empty());
        assert!(!cache.installing);
        assert!(matches!(
            cache.copies[&v.held_key()],
            CopyEntry::Installed(_)
        ));
        assert!(matches!(
            cache.copies[&kind.held_key()],
            CopyEntry::Installed(_)
        ));
    }
}

#[cfg(all(test, debug_assertions))]
mod copy_audit_tests {
    use super::*;
    use crate::ccl::{BaseType, Expr, InferVar, Name, Refinement};

    #[test]
    fn the_copy_audit_enters_every_held_term() {
        let solver = &mut Solver::new();
        let variable = super::super::fresh_var(solver, 1);
        let held = HeldTerm::new(Expr::var("condition").with_ty(variable));
        let roots = [
            Type::refined_one(
                Type::Base(BaseType::Int),
                Refinement::born(Rc::clone(&held)),
            ),
            Type::FamilyApp(crate::ccl::ty::FamilyApp::new(
                crate::ccl::TypeParam::declared_family("V", 1),
                vec![Rc::clone(&held)],
            )),
            Type::CollectionProjection(crate::ccl::ty::CollectionProjection::witness_at(held, 0)),
        ];
        let before = Minted::now();
        for root in roots {
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    assert_copied_apart(solver, 0, &[root], &FreshenCache::new(), before);
                }))
                .is_err(),
                "a held variable shared above the cutoff must be rejected"
            );
        }
    }

    #[test]
    fn settled_sum_kinds_on_copied_edges_freshen_their_candidates() {
        let solver = &mut Solver::new();
        let candidate = super::super::fresh_var(solver, 1);
        let sum = Type::sum_over(
            crate::ccl::TypeKind::Enumerated(vec![candidate.clone()]),
            None,
            Type::Base(BaseType::Int),
        );
        let kind = FunKind::fresh_var(solver, 1, &Telescope::empty());
        let FunKind::Var(k) = &kind else {
            unreachable!()
        };
        k.record_under(solver, sum.fun_kind().unwrap().clone(), true, Subst::id());
        let ty = Type::fun_over(
            Name::fresh("x"),
            Type::Base(BaseType::Int),
            Type::Base(BaseType::Int),
            kind,
        );
        let variable = InferVar::fresh(solver, 1);
        variable.fun_kind().record_under(
            solver,
            sum.fun_kind().unwrap().clone(),
            true,
            Subst::id(),
        );
        for source in [ty, Type::Infer(variable)] {
            let instance = PolyScheme::poly(0, source).instantiate(solver, 0);
            let copied = match &instance {
                Type::Infer(v) => Rc::clone(v.fun_kind()),
                ty => match ty.fun_kind().unwrap() {
                    FunKind::Var(k) => Rc::clone(k),
                    _ => unreachable!(),
                },
            };
            let edge = copied
                .lower_edges(solver)
                .into_iter()
                .find_map(|(kind, _)| match kind {
                    FunKind::Data(Some(witnesses)) => Some(witnesses),
                    _ => None,
                })
                .unwrap();
            let crate::ccl::TypeKind::Enumerated(types) = edge[0].type_kind() else {
                unreachable!()
            };
            assert_ne!(types[0], candidate);
        }
    }

    #[test]
    fn copying_a_function_places_only_its_fresh_variables_under_the_copy() {
        let solver = &mut Solver::new();
        let captured = InferVar::fresh(solver, 0);
        let quantified = InferVar::fresh(solver, 1);
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::fresh_var(solver, 1, &Telescope::empty()),
            domain: Box::new(Type::Tuple(vec![
                Type::Infer(Rc::clone(&captured)),
                Type::Infer(quantified),
            ])),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: Capabilities::none(),
        };
        let instance = PolyScheme::poly(0, ty).instantiate(solver, 0);
        let Type::Fun {
            fun_kind: FunKind::Var(kind),
            domain,
            ..
        } = instance
        else {
            unreachable!()
        };
        let Type::Tuple(parts) = *domain else {
            unreachable!()
        };
        let Type::Infer(fresh) = &parts[1] else {
            unreachable!()
        };
        assert!(captured.witness_scope_kinds(solver).is_empty());
        assert_eq!(parts[0], Type::Infer(captured));
        assert!(
            fresh
                .witness_scope_kinds(solver)
                .iter()
                .any(|k| k.uid == kind.uid)
        );
    }

    #[test]
    fn a_funkind_is_copied_even_when_its_function_has_no_type_variables() {
        let solver = &mut Solver::new();
        let kind = FunKind::fresh_var(solver, 1, &Telescope::empty());
        let int = Type::Base(BaseType::Int);
        let ty = Type::fun_over(Name::fresh("x"), int.clone(), int, kind.clone());
        let scheme = PolyScheme::poly(0, ty);
        let a = scheme.instantiate(solver, 0);
        let b = scheme.instantiate(solver, 0);
        let kind_id = |t: &Type| match t.fun_kind().unwrap() {
            FunKind::Var(k) => k.uid,
            _ => panic!("an unpinned funkind remains a variable"),
        };
        let FunKind::Var(original) = kind else {
            unreachable!()
        };
        assert_ne!(kind_id(&a), original.uid);
        assert_ne!(kind_id(&a), kind_id(&b));
    }
}
