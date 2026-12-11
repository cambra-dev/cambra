use super::{Binding, InferCtx, LoopSource, ParameterScope, PlaceBinding, ScopeExit};
use crate::ccl::capabilities::{Capabilities, CapabilityVar, Effect};
use crate::ccl::infer::schemes::OperatorSchemes;
use crate::ccl::infer::solver::compact::{CompactType, compact_positive_with_origins};
use crate::ccl::infer::solver::scheme::{
    InstanceCopy, InstantiationSite, ParameterValue, SpecializationScope,
};
use crate::ccl::infer::solver::{Solver, traits::InstanceTable};
use crate::ccl::infer::solver::{coalesce_compact, simplify_type};
use crate::ccl::infer::{
    EmissionCheckpoint, EmissionValidation, LocatedInferError, emit_constraints, validate_emission,
};
use crate::ccl::infer_var::{Origin, Telescope, TelescopeEntries};
use crate::ccl::provenance::NodeId;
use crate::ccl::{Duplicate, Expr, FieldKey, Level, Name, Type, TypedBinding, TypedExprNode};
use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

pub(super) struct Reemission {
    bodies: HashMap<Name, ReplayBody>,
    bindings: Rc<RefCell<RetainedBindings>>,
    scopes: TelescopeEntries,
    channel_seeds: ChannelSeeds,
    argument_seeds: HashMap<Name, SeedArgument>,
    instance_copies: Vec<InstanceCopy>,
}

impl Reemission {
    pub(super) fn new() -> Self {
        Self {
            bodies: HashMap::new(),
            bindings: Rc::default(),
            scopes: TelescopeEntries::default(),
            channel_seeds: ChannelSeeds::default(),
            argument_seeds: HashMap::new(),
            instance_copies: Vec::new(),
        }
    }

    pub(super) fn discard(&mut self, name: &Name) {
        self.bodies.remove(name);
    }

    fn take(&mut self, opaque: &HashMap<Name, Type>) -> RetainedEmission {
        if !self.bodies.is_empty() {
            self.bindings.borrow_mut().opaque = opaque.clone();
        }
        self.scopes = TelescopeEntries::default();
        RetainedEmission {
            bodies: std::mem::take(&mut self.bodies),
            scope: RetainedScope(std::mem::take(&mut self.bindings)),
        }
    }
}

/// Bindings recorded by one emission walk, shared by the lowered definitions it retains.
#[derive(Default)]
pub(in crate::ccl::infer) struct RetainedEmission {
    pub(in crate::ccl::infer) bodies: HashMap<Name, ReplayBody>,
    pub(in crate::ccl::infer) scope: RetainedScope,
}

#[derive(Default)]
pub(in crate::ccl::infer) struct RetainedScope(Rc<RefCell<RetainedBindings>>);

impl RetainedScope {
    pub(in crate::ccl::infer) fn channel_names(&self, node: NodeId) -> Option<HashMap<Name, Name>> {
        self.0.borrow().instance_channels.get(&node).cloned()
    }
}

/// The additional binding records in the scope where a specialization stands.
pub(in crate::ccl::infer) struct SpecializationBindings {
    telescope: Telescope,
    entered: Vec<(Name, RetainedBinding)>,
    discarded: bool,
}

impl SpecializationBindings {
    pub(in crate::ccl::infer) fn new(
        scope: &SpecializationScope,
        retained: &[RetainedScope],
        reads: &BTreeSet<Name>,
        discarded: bool,
    ) -> Option<Self> {
        let telescope = scope.telescope();
        if !reads.iter().all(|name| telescope.contains(name)) {
            return None;
        }
        let entered = scope
            .entered
            .iter()
            .map(|name| {
                let entry = retained
                    .iter()
                    .rev()
                    .find_map(|s| s.0.borrow().entries.get(name).cloned())?;
                (!entry.binding.generalized && !entry.binding.poisoned && entry.exit.is_some())
                    .then(|| (name.clone(), entry))
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Self {
            telescope,
            entered,
            discarded,
        })
    }
}

/// A lowered function retained with the environment its definition was emitted in.
pub(in crate::ccl::infer) struct ReplayBody {
    pub(in crate::ccl::infer) lowered: Expr,
    declared_parameters: Vec<crate::ccl::ty::PolyParam>,
    environment: EmissionEnvironment,
}

#[derive(Default)]
struct RetainedBindings {
    entries: HashMap<Name, RetainedBinding>,
    opaque: HashMap<Name, Type>,
    /// Each channel name minted during emission and the site that minted it. A name
    /// read through more than one recorded occurrence has no unique source here.
    channel_origins: HashMap<Name, Option<ChannelOrigin>>,
    instance_channels: HashMap<NodeId, HashMap<Name, Name>>,
}

#[derive(Clone, PartialEq, Eq)]
enum ChannelOrigin {
    Declaration(NodeId),
    Instance { use_at: NodeId, in_scheme: Name },
}

#[derive(Default)]
struct ChannelSeeds {
    declarations: HashMap<NodeId, Name>,
    instances: HashMap<NodeId, HashMap<Name, Name>>,
}

impl ChannelSeeds {
    fn is_empty(&self) -> bool {
        self.declarations.is_empty() && self.instances.is_empty()
    }

    fn insert(&mut self, origin: &ChannelOrigin, name: Name) {
        match origin {
            ChannelOrigin::Declaration(at) => {
                self.declarations.insert(*at, name);
            }
            ChannelOrigin::Instance { use_at, in_scheme } => {
                self.instances
                    .entry(*use_at)
                    .or_default()
                    .insert(in_scheme.clone(), name);
            }
        }
    }

    fn for_copy(&self, body: &Expr, origins: &HashMap<NodeId, NodeId>) -> Self {
        if self.is_empty() {
            return Self::default();
        }
        fn visit(
            expr: &Expr,
            origins: &HashMap<NodeId, NodeId>,
            input: &ChannelSeeds,
            output: &mut ChannelSeeds,
        ) {
            let new = expr.node_id();
            if let Some(old) = origins.get(&new) {
                if let Some(name) = input.declarations.get(old) {
                    output.declarations.insert(new, name.clone());
                }
                if let Some(names) = input.instances.get(old) {
                    output.instances.insert(new, names.clone());
                }
            }
            expr.walk_children(|child| visit(child, origins, input, output));
        }
        let mut out = Self::default();
        visit(body, origins, self, &mut out);
        out
    }

    /// Every paired declaration is in the lowered definition, and every paired use
    /// instantiates a captured binding's scheme.
    fn in_body(&self, body: &Expr) -> bool {
        if self.is_empty() {
            return true;
        }
        let captures = crate::ccl::ccl_utils::free_names(body);
        fn visit(
            expr: &Expr,
            captures: &BTreeSet<Name>,
            declarations: &mut HashSet<NodeId>,
            instances: &mut HashSet<NodeId>,
        ) {
            match &expr.node {
                TypedExprNode::Var(name) if captures.contains(name) => {
                    instances.remove(&expr.node_id());
                }
                TypedExprNode::Defer => {
                    declarations.remove(&expr.node_id());
                }
                _ => {}
            }
            expr.walk_children(|child| visit(child, captures, declarations, instances));
        }
        let mut declarations = self.declarations.keys().copied().collect();
        let mut instances = self.instances.keys().copied().collect();
        visit(body, &captures, &mut declarations, &mut instances);
        declarations.is_empty() && instances.is_empty()
    }
}

#[derive(Clone)]
struct RetainedBinding {
    binding: Binding,
    exit: Option<ScopeExit>,
    parameter_group: Option<Name>,
    place: Option<RetainedPlace>,
    loop_source: Option<Rc<LoopSource>>,
    opaque: Option<Type>,
}

/// The lexical record of a place, including the read of an open borrowed parameter and
/// the source sites contributing to a feed.
#[derive(Clone)]
struct RetainedPlace {
    binding: PlaceBinding,
    read: Option<(crate::ccl::infer_var::InferVarId, Type)>,
    feed_sites: Vec<NodeId>,
}

impl RetainedBinding {
    fn enter(&self, ctx: &mut InferCtx, name: &Name, copied_site: &impl Fn(NodeId) -> NodeId) {
        if ctx.scopes.lookup(name).is_none() {
            ctx.scopes.bind(name.clone(), self.binding.clone());
            if let Some(exit) = &self.exit {
                ctx.scope_exits.insert(name.clone(), vec![exit.clone()]);
            }
            if let Some(place) = &self.place {
                ctx.places.insert(name.clone(), place.binding.clone());
                if let Some((variable, ty)) = &place.read {
                    ctx.place_reads.insert(*variable, ty.clone());
                }
                if !place.feed_sites.is_empty() {
                    ctx.feed_places.insert(
                        name.clone(),
                        place
                            .feed_sites
                            .iter()
                            .map(|site| copied_site(*site))
                            .collect(),
                    );
                }
            }
            if let Some(source) = &self.loop_source {
                ctx.loop_sources.insert(name.clone(), Rc::clone(source));
            }
            if let Some(ty) = &self.opaque {
                ctx.opaque_binders.insert(name.clone(), ty.clone());
            }
            if let Some(group) = &self.parameter_group {
                ctx.parameter_groups.insert(name.clone(), group.clone());
            }
        }
    }
}

struct EmissionEnvironment {
    bindings: Rc<RefCell<RetainedBindings>>,
    telescope: Telescope,
    root_telescope: Telescope,
    transactions: Vec<Option<Name>>,
    marks: Rc<HashMap<NodeId, crate::ccl::lower::Mark>>,
    sources: Rc<HashMap<String, Type>>,
    schemes: Rc<OperatorSchemes>,
    instances: Rc<InstanceTable>,
    instance_effects: Rc<RefCell<HashMap<crate::ccl::ty::TypeParamId, Rc<CapabilityVar>>>>,
    parameters: ParameterScope,
    assumptions: Vec<Rc<crate::ccl::ty::TraitRequirement>>,
}

impl EmissionEnvironment {
    fn context(
        &self,
        solver: Solver,
        root: NodeId,
        origins: &HashMap<NodeId, NodeId>,
        scope: &SpecializationBindings,
        level: Level,
    ) -> InferCtx {
        let mut ctx = InferCtx::with_schemes(
            solver,
            Rc::clone(&self.sources),
            root,
            Rc::clone(&self.schemes),
        );
        ctx.solver.proxies.walk();
        ctx.instances = Rc::clone(&self.instances);
        ctx.instance_effects = Rc::clone(&self.instance_effects);
        ctx.parameters = self.parameters.clone();
        ctx.assumptions = self.assumptions.clone();
        ctx.telescope = scope.telescope.clone();
        ctx.open_transactions = self.transactions.clone();
        ctx.capability_frames[0].outer = self.root_telescope.clone();
        ctx.level = level;
        ctx.scopes.push_scope();
        let bindings = self.bindings.borrow();
        let copies = OnceCell::new();
        let copied_site = |site| {
            copies
                .get_or_init(|| {
                    origins
                        .iter()
                        .map(|(new, old)| (*old, *new))
                        .collect::<HashMap<_, _>>()
                })
                .get(&site)
                .copied()
                .unwrap_or(site)
        };
        ctx.opaque_binders = bindings.opaque.clone();
        for name in self.telescope.iter() {
            if let Some(retained) = bindings.entries.get(name) {
                retained.enter(&mut ctx, name, &copied_site);
            }
        }
        for (name, retained) in &scope.entered {
            retained.enter(&mut ctx, name, &copied_site);
        }
        ctx.marks = Rc::new(
            origins
                .iter()
                .filter_map(|(new, old)| self.marks.get(old).map(|mark| (*new, *mark)))
                .collect(),
        );
        ctx
    }
}

pub(in crate::ccl::infer) struct ReemittedBody {
    context: InferCtx,
    checkpoint: EmissionCheckpoint,
}

pub(in crate::ccl::infer) struct EmittedDefinitions {
    pub(in crate::ccl::infer) definition_telescopes: HashMap<Name, Telescope>,
    pub(in crate::ccl::infer) bound_at_annotation: HashSet<Name>,
    pub(in crate::ccl::infer) retained: RetainedEmission,
}

impl ReemittedBody {
    pub(in crate::ccl::infer) fn finish(
        mut self,
        solver: &mut Solver,
        clone: &Expr,
        pinned: bool,
    ) -> Result<EmittedDefinitions, Vec<LocatedInferError>> {
        self.context.solver = std::mem::take(solver);
        let validation = if pinned {
            validate_emission(
                &mut self.context,
                clone,
                self.checkpoint,
                EmissionValidation::Specialization,
            )
        } else {
            Ok(())
        };
        self.context.scopes.pop_scope();
        *solver = std::mem::take(&mut self.context.solver);
        validation.map_err(|failure| failure.errors)?;
        let retained = self.context.take_retained_emission();
        Ok(EmittedDefinitions {
            retained,
            definition_telescopes: self.context.definition_telescopes,
            bound_at_annotation: self.context.bound_at_annotation,
        })
    }
}

/// A clause with no unresolved capability variable or quantified requirement. Its place names
/// are read in the function's lexical scope, like names in its type.
fn settled_capabilities(capabilities: &Capabilities) -> bool {
    let Some(set) = capabilities.known_set() else {
        return false;
    };
    let closed_type = |ty: &Type| {
        supported_argument_shape(ty)
            && crate::ccl::subst::type_free_vars(ty).is_empty()
            && !crate::ccl::subst::type_contains_infer(ty)
            && !crate::ccl::ty::has_free_witness_ref(ty, &[])
    };
    set.params.is_empty()
        && set.vars.is_empty()
        && set.tops.is_empty()
        && set.requires.iter().all(|r| {
            let requirement = r.requirement();
            r.ordering().is_none()
                && requirement.binders.is_empty()
                && requirement.effect_assoc.is_empty()
                && requirement.args.iter().all(closed_type)
                && requirement.assoc.iter().all(|(_, ty)| closed_type(ty))
        })
        && set.causes.iter().all(|effect| match effect {
            Effect::Raise(raised) => closed_type(&raised.ty),
            _ => true,
        })
}

/// An induction history's domain is established by its enclosing loop, not by the
/// borrowed parameter's value contract.
fn open_induction_value(ty: &Type) -> Option<&Type> {
    let (domain, value, kind) = ty.history_parts()?;
    (kind == crate::ccl::ty::HistoryKind::Overwrite
        && matches!(domain, Type::Infer(_) | Type::Undetermined(_)))
    .then_some(value)
}

/// A forwarded feed in a definition checked on its own can still have an abstract domain.
/// Its identity comes from the live borrow. Equality edges can name it in the definition's scope.
fn scoped_feed_domain(solver: &Solver, live: &Type, scope: &Telescope) -> Option<Type> {
    let (Type::Infer(root), _, crate::ccl::HistoryKind::Append) = live.history_parts()? else {
        return None;
    };
    let mut pending = vec![Rc::clone(root)];
    let mut visited = HashSet::new();
    while let Some(v) = pending.pop() {
        if !visited.insert(v.uid) {
            continue;
        }
        if v.telescope.iter().all(|name| scope.contains(name)) {
            return Some(Type::Infer(v));
        }
        // At a single level, each direction of an invariant constraint is recorded on its
        // lower variable. A one-way edge or a change of frame does not establish identity.
        for other in v
            .bounds(solver)
            .upper()
            .iter()
            .filter_map(crate::ccl::Bound::same_scope_variable)
        {
            if other
                .bounds(solver)
                .upper()
                .iter()
                .filter_map(crate::ccl::Bound::same_scope_variable)
                .any(|back| back.uid == v.uid)
            {
                pending.push(Rc::clone(other));
            }
        }
    }
    None
}

/// The argument type formers for which re-emission accepts a settled positive reading.
fn supported_argument_shape(ty: &Type) -> bool {
    let former = ty.former();
    if let Some(value) = open_induction_value(former) {
        return supported_argument_shape(value);
    }
    match former {
        Type::Base(_)
        | Type::UIntRange(_)
        | Type::WitnessRef(_)
        | Type::CollectionProjection(_)
        | Type::Txn(_)
        | Type::ChanDom(..) => {
            return true;
        }
        Type::Tuple(_)
        | Type::DepTuple(_)
        | Type::Record(_)
        | Type::Variant(_, crate::ccl::Openness::Closed)
        | Type::Nominal(..)
        | Type::Family { .. }
        | Type::History { .. } => {}
        Type::Fun {
            fun_kind: crate::ccl::FunKind::Compute | crate::ccl::FunKind::Data(_),
            capabilities,
            ..
        } if settled_capabilities(capabilities) => {}
        _ => return false,
    }
    let mut supported = true;
    former.walk_children(|child| supported &= supported_argument_shape(child));
    supported
}

struct SeedArgument {
    ty: Type,
    origin: Option<Origin>,
}

enum ParameterTypes {
    Independent(Vec<Type>),
    Dependent(Vec<(Option<Name>, Type)>),
}

impl ParameterTypes {
    fn of(domain: Type, arity: usize) -> Option<Self> {
        if arity == 1 {
            return Some(Self::Independent(vec![domain]));
        }
        let domain = match domain.lets_distributed() {
            std::borrow::Cow::Borrowed(_) => domain,
            std::borrow::Cow::Owned(ty) => ty,
        };
        match (arity, domain) {
            (0, Type::Base(crate::ccl::BaseType::Unit)) => Some(Self::Independent(Vec::new())),
            (n, Type::Tuple(types)) if types.len() == n => Some(Self::Independent(types)),
            (n, Type::DepTuple(components)) if components.len() == n => {
                Some(Self::Dependent(components))
            }
            _ => None,
        }
    }

    fn get(&self, index: usize) -> &Type {
        match self {
            Self::Independent(types) => &types[index],
            Self::Dependent(components) => &components[index].1,
        }
    }

    fn get_mut(&mut self, index: usize) -> &mut Type {
        match self {
            Self::Independent(types) => &mut types[index],
            Self::Dependent(components) => &mut components[index].1,
        }
    }

    fn open(self, solver: &mut Solver, params: &[TypedBinding]) -> Vec<Type> {
        match self {
            Self::Independent(types) => types,
            Self::Dependent(components) => {
                // Stored terms refer to earlier components by index. The live bounds of
                // an instantiated family refer to those same components by name.
                let into_replay = components
                    .iter()
                    .zip(params)
                    .filter_map(|((from, _), to)| from.as_ref().map(|from| (from, &to.name)))
                    .fold(crate::ccl::subst::Subst::id(), |s, (from, to)| {
                        s.extended_rename(from, to)
                    });
                crate::ccl::subst::open_tuple_components(
                    solver,
                    &components,
                    |index, _| crate::ccl::subst::Mapping::Rename(params[index].name.clone()),
                    crate::ccl::Ids::Fresh,
                )
                .into_iter()
                .map(|ty| into_replay.apply_type_in(solver, &ty))
                .collect()
            }
        }
    }
}

struct SeedArguments {
    live: ParameterTypes,
    borrowed: Option<ParameterTypes>,
    origins: Vec<Option<Origin>>,
}

impl SeedArguments {
    fn open(self, solver: &mut Solver, params: &[TypedBinding]) -> HashMap<Name, SeedArgument> {
        use crate::ccl::place::ParameterMode;
        let mut borrowed = self.borrowed.map(|ty| ty.open(solver, params).into_iter());
        params
            .iter()
            .zip(self.live.open(solver, params))
            .zip(self.origins)
            .map(|((param, live), origin)| {
                let positive = borrowed.as_mut().and_then(Iterator::next);
                let ty = if param.parameter_mode == ParameterMode::Borrow {
                    positive.expect("a borrowed parameter has a storage type")
                } else {
                    live
                };
                (param.name.clone(), SeedArgument { ty, origin })
            })
            .collect()
    }
}

pub(in crate::ccl::infer) struct ReplayInputs {
    arguments: Option<SeedArguments>,
    channel_seeds: ChannelSeeds,
    scope: SpecializationBindings,
}

pub(in crate::ccl::infer) enum ReplayUnavailable {
    Unsupported,
    AbstractBorrow,
}

pub(in crate::ccl::infer) struct ReplayInstantiation {
    inputs: ReplayInputs,
    parameters: Vec<ParameterValue>,
    checkpoint: EmissionCheckpoint,
    instance_copies: Vec<InstanceCopy>,
    use_assumptions: Vec<Rc<crate::ccl::ty::TraitRequirement>>,
}

impl ReplayInputs {
    pub(in crate::ccl::infer) fn instantiated(
        self,
        parameters: Vec<ParameterValue>,
        checkpoint: EmissionCheckpoint,
        instance_copies: Vec<InstanceCopy>,
        use_assumptions: Vec<Rc<crate::ccl::ty::TraitRequirement>>,
    ) -> ReplayInstantiation {
        ReplayInstantiation {
            inputs: self,
            parameters,
            checkpoint,
            instance_copies,
            use_assumptions,
        }
    }
}

impl ReplayBody {
    pub(in crate::ccl::infer) fn inputs(
        &self,
        solver: &mut Solver,
        use_ty: &Type,
        resolved: &Type,
        channel_names: &HashMap<Name, Name>,
        scope: SpecializationBindings,
    ) -> Result<ReplayInputs, ReplayUnavailable> {
        Ok(ReplayInputs {
            arguments: match &self.lowered.node {
                TypedExprNode::Lambda { params, .. } => {
                    Some(self.arguments(solver, use_ty, &scope, params)?)
                }
                TypedExprNode::Var(_) | TypedExprNode::TraitFn { .. } => None,
                _ => unreachable!("retained definition cannot be re-emitted"),
            },
            channel_seeds: self
                .channel_seeds(resolved, channel_names)
                .ok_or(ReplayUnavailable::Unsupported)?,
            scope,
        })
    }

    fn arguments(
        &self,
        solver: &mut Solver,
        use_ty: &Type,
        scope: &SpecializationBindings,
        params: &[TypedBinding],
    ) -> Result<SeedArguments, ReplayUnavailable> {
        use crate::ccl::place::ParameterMode;
        let live_domain = use_ty.domain().ok_or(ReplayUnavailable::Unsupported)?;
        let graph = compact_positive_with_origins(solver, &live_domain);
        let single_origin = |position: &CompactType| {
            let mut origins = position.origins.contributions().map(|(origin, _)| origin);
            let first = origins.next()?;
            origins.all(|origin| origin == first).then_some(first)
        };
        let origins = if params.len() == 1 {
            vec![single_origin(&graph.term)]
        } else {
            (0..params.len())
                .map(|index| {
                    graph
                        .term
                        .rec
                        .as_ref()?
                        .get(&FieldKey::Index(index))
                        .and_then(single_origin)
                })
                .collect()
        };
        let positive = coalesce_compact(solver, &simplify_type(graph))
            .map_err(|_| ReplayUnavailable::Unsupported)?;
        if !crate::ccl::free_names::names_in_type_with_capabilities(&positive)
            .iter()
            .all(|name| scope.telescope.contains(name))
            || crate::ccl::ty::has_free_witness_ref(&positive, &[])
        {
            return Err(ReplayUnavailable::Unsupported);
        }

        // The live argument preserves constraints and dependent collection domains.
        // A borrow uses the storage type read outside the original instance's
        // formal parameters, which may already have contributed writes to the place.
        let live =
            ParameterTypes::of(live_domain, params.len()).ok_or(ReplayUnavailable::Unsupported)?;
        let borrowed = if params
            .iter()
            .any(|p| p.parameter_mode == ParameterMode::Borrow)
        {
            let mut positive =
                ParameterTypes::of(positive, params.len()).ok_or(ReplayUnavailable::Unsupported)?;
            for (i, param) in params.iter().enumerate() {
                if param.parameter_mode == ParameterMode::Borrow {
                    let ty = positive.get_mut(i);
                    let checked: &Type;
                    if scope.discarded
                        && let Type::History {
                            function,
                            history_kind: crate::ccl::HistoryKind::Append,
                        } = ty
                        && let Type::Fun {
                            domain, codomain, ..
                        } = function.as_mut()
                        && matches!(**domain, Type::Infer(_))
                    {
                        **domain = scoped_feed_domain(solver, live.get(i), &scope.telescope)
                            .ok_or(ReplayUnavailable::AbstractBorrow)?;
                        checked = codomain;
                    } else {
                        checked = open_induction_value(ty).unwrap_or(ty);
                    }
                    if !supported_argument_shape(checked)
                        || crate::ccl::subst::type_contains_infer(checked)
                    {
                        return Err(ReplayUnavailable::Unsupported);
                    }
                }
            }
            Some(positive)
        } else {
            None
        };
        Ok(SeedArguments {
            live,
            borrowed,
            origins,
        })
    }

    /// Reuse the instance's quantified result channels. Other channels in the result
    /// are supplied by the caller or captured from the environment.
    fn channel_seeds(
        &self,
        resolved: &Type,
        instance_channels: &HashMap<Name, Name>,
    ) -> Option<ChannelSeeds> {
        fn channel_names(ty: &Type, names: &mut HashSet<Name>) {
            if let Type::ChanDom(name, _) = ty {
                names.insert(name.clone());
            }
            ty.walk_children(|child| channel_names(child, names));
        }
        if instance_channels.is_empty() {
            return Some(ChannelSeeds::default());
        }
        let mut wanted = HashSet::new();
        channel_names(&resolved.codomain()?, &mut wanted);
        let retained = self.environment.bindings.borrow();
        let target_read = self.lowered.node_id();
        let forwarded = match self.lowered.node {
            TypedExprNode::Var(_) => retained.instance_channels.get(&target_read),
            _ => None,
        };
        let mut seeds = ChannelSeeds::default();
        for (definition, instance) in instance_channels {
            if wanted.contains(instance) {
                if forwarded.is_some_and(|names| names.contains_key(definition)) {
                    // The alias and its target instantiate the same declared channel.
                    seeds.insert(
                        &ChannelOrigin::Instance {
                            use_at: target_read,
                            in_scheme: definition.clone(),
                        },
                        instance.clone(),
                    );
                } else {
                    let origin = retained.channel_origins.get(definition)?.as_ref()?;
                    seeds.insert(origin, instance.clone());
                }
            }
        }
        seeds.in_body(&self.lowered).then_some(seeds)
    }

    pub(in crate::ccl::infer) fn emit(
        &self,
        solver: &mut Solver,
        clone: &mut Expr,
        origins: &HashMap<NodeId, NodeId>,
        instantiation: ReplayInstantiation,
        level: Level,
    ) -> Result<ReemittedBody, Vec<LocatedInferError>> {
        let ReplayInstantiation {
            inputs,
            parameters,
            checkpoint,
            instance_copies,
            use_assumptions,
        } = instantiation;
        let mut ctx = self.environment.context(
            std::mem::take(solver),
            clone.node_id(),
            origins,
            &inputs.scope,
            level,
        );
        ctx.reemission.instance_copies = instance_copies;
        for assumption in use_assumptions {
            if !ctx.assumptions.contains(&assumption) {
                ctx.assumptions.push(assumption);
            }
        }
        if let Err(error) =
            ctx.open_specialization_parameters(&self.declared_parameters, parameters)
        {
            ctx.scopes.pop_scope();
            *solver = std::mem::take(&mut ctx.solver);
            return Err(vec![error]);
        }
        ctx.reemission.channel_seeds = inputs.channel_seeds.for_copy(clone, origins);
        if let Some(arguments) = inputs.arguments {
            let TypedExprNode::Lambda { params, .. } = &clone.node else {
                unreachable!("only a lambda has formal arguments to seed");
            };
            ctx.reemission.argument_seeds = arguments.open(&mut ctx.solver, params);
        }
        let emitted = emit_constraints(&mut ctx, clone).map_err(|failure| failure.errors);
        *solver = std::mem::take(&mut ctx.solver);
        if emitted.is_ok() {
            debug_assert!(
                ctx.reemission.channel_seeds.is_empty(),
                "every paired channel is declared or instantiated in the copied body"
            );
            debug_assert!(
                ctx.reemission.argument_seeds.is_empty(),
                "the copied lambda binds every seeded parameter"
            );
        }
        if let Err(errors) = emitted {
            ctx.scopes.pop_scope();
            return Err(errors);
        }
        Ok(ReemittedBody {
            context: ctx,
            checkpoint,
        })
    }
}

impl InferCtx {
    pub(in crate::ccl::infer) fn instantiation_site(&self, node: NodeId) -> InstantiationSite {
        InstantiationSite::in_copies(node, &self.reemission.instance_copies)
    }

    /// The use whose specialization contains this copy of a definition's node.
    pub(super) fn enclosing_use(&self, node: NodeId) -> Option<NodeId> {
        self.reemission
            .instance_copies
            .iter()
            .rev()
            .find(|copy| copy.origins.contains_key(&node))
            .map(|copy| copy.site.node)
    }

    pub(super) fn seed_reemitted_parameter(
        &mut self,
        param: &TypedBinding,
        ty: &mut Type,
    ) -> Result<(), LocatedInferError> {
        if let Some(argument) = self.reemission.argument_seeds.remove(&param.name) {
            self.require_sub_at(
                &argument.ty,
                ty,
                &|| "the specialization argument".to_string(),
                argument.origin,
            )?;
            if param.parameter_mode == crate::ccl::place::ParameterMode::Borrow
                && open_induction_value(&argument.ty).is_none()
            {
                *ty = argument.ty;
            }
        }
        Ok(())
    }

    pub(in crate::ccl::infer) fn take_channel_names(
        &mut self,
        node: NodeId,
    ) -> HashMap<Name, Name> {
        self.reemission
            .channel_seeds
            .instances
            .remove(&node)
            .unwrap_or_default()
    }

    pub(in crate::ccl::infer) fn remember_channel_names(
        &mut self,
        node: NodeId,
        names: &HashMap<Name, Name>,
    ) {
        if names.is_empty() {
            return;
        }
        self.reemission
            .bindings
            .borrow_mut()
            .instance_channels
            .insert(node, names.clone());
        for (from, to) in names {
            self.remember_channel_origin(
                to,
                ChannelOrigin::Instance {
                    use_at: node,
                    in_scheme: from.clone(),
                },
            );
        }
    }

    pub(super) fn declared_channel_name(&mut self, binding: &Name, at: NodeId) -> Name {
        let name = self
            .reemission
            .channel_seeds
            .declarations
            .remove(&at)
            .unwrap_or_else(|| binding.clone());
        self.remember_channel_origin(&name, ChannelOrigin::Declaration(at));
        name
    }

    fn remember_channel_origin(&mut self, name: &Name, origin: ChannelOrigin) {
        self.reemission
            .bindings
            .borrow_mut()
            .channel_origins
            .entry(name.clone())
            .and_modify(|recorded| {
                if recorded.as_ref() != Some(&origin) {
                    *recorded = None;
                }
            })
            .or_insert(Some(origin));
    }

    pub(in crate::ccl::infer) fn remember_replay_body(
        &mut self,
        binding: &TypedBinding,
        definition: &Expr,
    ) {
        if self.written_type_predicates != 0
            || !self.facts.is_empty()
            || !self.narrowed.is_empty()
            || !matches!(
                &definition.node,
                TypedExprNode::Lambda { .. }
                    | TypedExprNode::Var(_)
                    | TypedExprNode::TraitFn { .. }
            )
            || matches!(
                definition.ty,
                Type::Fun {
                    fun_kind: crate::ccl::FunKind::Data(_),
                    ..
                }
            )
        {
            return;
        }
        let declared_parameters = match binding.annotation_ty() {
            Some(Type::Poly(poly))
                if poly.params.iter().all(|p| {
                    matches!(
                        p.kind,
                        crate::ccl::ty::TypeKind::Type
                            | crate::ccl::ty::TypeKind::SubtypesOf(_)
                            | crate::ccl::ty::TypeKind::Family { .. }
                    )
                }) =>
            {
                poly.params.clone()
            }
            Some(Type::Poly(_)) => return,
            _ => Vec::new(),
        };
        fn supported(e: &Expr) -> bool {
            use TypedExprNode::*;
            !matches!(
                e.node,
                Transact { .. } | LetRec { .. } | DefGroup { .. } | Run { .. } | Abstract | Error
            ) && !e.any_child(|child| !supported(child))
        }
        if !supported(definition) {
            return;
        }
        let names = crate::ccl::ccl_utils::free_names(definition);
        self.retain_reemission_scope();
        // A run-owned declaration's name enters the telescope before its binding does.
        // Capture a referenced binder even if its telescope entry was visited earlier.
        for name in names {
            self.retain_reemission_binding(&name);
        }
        self.reemission.bodies.insert(
            binding.name.clone(),
            ReplayBody {
                lowered: definition.clone_preserving_ids(),
                declared_parameters,
                environment: EmissionEnvironment {
                    bindings: Rc::clone(&self.reemission.bindings),
                    telescope: self.telescope.clone(),
                    root_telescope: self.capability_frames[0].outer.clone(),
                    transactions: self.open_transactions.clone(),
                    marks: Rc::clone(&self.marks),
                    sources: Rc::clone(&self.sources),
                    schemes: Rc::clone(&self.schemes),
                    instances: Rc::clone(&self.instances),
                    instance_effects: Rc::clone(&self.instance_effects),
                    parameters: self.parameters.clone(),
                    assumptions: self.assumptions.clone(),
                },
            },
        );
    }

    pub(in crate::ccl::infer) fn remember_specialization_scope(&mut self, name: &Name) {
        if self
            .scopes
            .lookup(name)
            .is_some_and(|binding| binding.generalized)
        {
            self.retain_reemission_scope();
        }
    }

    fn retain_reemission_scope(&mut self) {
        let mut names = Vec::new();
        self.reemission
            .scopes
            .visit(&self.telescope, |name| names.push(name.clone()));
        for name in names {
            self.retain_reemission_binding(&name);
        }
    }

    /// A group enters all member names before it binds each member. Record the member at binding,
    /// even if the preceding scope walk already visited its telescope entry.
    pub(super) fn retain_group_member(&mut self, name: &Name) {
        self.retain_reemission_binding(name);
    }

    fn retain_reemission_binding(&self, name: &Name) {
        let mut retained = self.reemission.bindings.borrow_mut();
        if let std::collections::hash_map::Entry::Vacant(entry) =
            retained.entries.entry(name.clone())
            && let Some(binding) = self.scopes.lookup(name)
        {
            let exit = self
                .scope_exits
                .get(name)
                .and_then(|exits| exits.last())
                .cloned();
            entry.insert(RetainedBinding {
                binding: binding.clone(),
                exit,
                parameter_group: self.parameter_groups.get(name).cloned(),
                place: self.places.get(name).map(|place| RetainedPlace {
                    binding: place.clone(),
                    read: match &binding.scheme.polymorphic.body {
                        Type::Infer(v) => {
                            self.place_reads.get(&v.uid).cloned().map(|ty| (v.uid, ty))
                        }
                        _ => None,
                    },
                    feed_sites: self.feed_places.get(name).cloned().unwrap_or_default(),
                }),
                loop_source: self.loop_sources.get(name).cloned(),
                opaque: self.opaque_binders.get(name).cloned(),
            });
        }
    }

    pub(in crate::ccl::infer) fn take_retained_emission(&mut self) -> RetainedEmission {
        self.reemission.take(&self.opaque_binders)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::infer::solver::{ConstrainCache, constrain_subtype};
    use crate::ccl::{BaseType, InferVar};

    #[test]
    fn an_abstract_feed_keeps_its_domain_identity_across_scopes() {
        let solver = &mut Solver::new();
        let outer = Telescope::empty();
        let inner = outer.extended(Name::raw("local"));
        let caller = Type::Infer(InferVar::fresh_in(solver, 1, &outer));
        let argument = Type::Infer(InferVar::fresh_in(solver, 1, &inner));
        let feed = Type::feed(argument.clone(), Type::Base(BaseType::Int));
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &argument, &caller, &mut cache).unwrap();
        assert!(scoped_feed_domain(solver, &feed, &outer).is_none());
        constrain_subtype(solver, &caller, &argument, &mut cache).unwrap();
        assert_eq!(scoped_feed_domain(solver, &feed, &outer), Some(caller));
    }
}
