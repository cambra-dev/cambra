//! Polymorphic schemes and freshening (instantiation).
//!
//! [`PolyScheme`] is the generalized-type representation; [`freshen_above`]
//! and its helpers mint a fresh copy of a scheme body (or a specialization
//! clone's whole subtree) at a use-site level, renaming quantified variables
//! uniformly across terms, types, refinement predicates, and the suspended
//! discharge payloads riding bound edges.

use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::held::{Held, HeldKey, HeldKind};
use crate::ccl::infer::solver::var::{Recorded, SolverVar};
use std::collections::HashMap;
use std::rc::Rc;

use super::traits::TraitObligation;
use crate::ccl::Duplicate;
use crate::ccl::capabilities::{Capabilities, Capability, CapabilityVar, CapabilityVarId, Repr};
use crate::ccl::infer_var::Telescope;
use crate::ccl::subst::Subst;
use crate::ccl::ty::TraitRequirement;
use crate::ccl::ty::{FunKind, FunKindVar, FunKindVarId};
use crate::ccl::{Bound, InferVar, InferVarId, Level, Refinement, Type, TypedExpr};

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
    /// Scheme body. May contain quantified vars (level > self.level)
    /// and free vars (level ≤ self.level).
    pub body: Type,
    /// The `requires` clause of a binding annotated with a polymorphic type, over
    /// its opened type parameters: what each use instantiates as trait obligations
    /// beside the body (`src/ccl/design/type-parameters.md`, "Instantiation"). Empty
    /// for every other scheme, whose obligations ride the body's variables.
    pub requires: Vec<Rc<TraitRequirement>>,
    /// The lexical binders the definition captures, fixed when its scheme is formed.
    definition_scope: Telescope,
}

/// One use's copy of a [`PolyScheme`] ([`PolyScheme::instantiate_with_params`]).
pub struct Instance {
    /// The body, freshened.
    pub ty: Type,
    /// Each type parameter's instantiation with its bound, freshened through the
    /// same copy, and where the bound was written: the use records
    /// `instantiation <: bound`.
    pub bounds: Vec<(Type, Type, Option<chl_parser::ast::Span>)>,
    /// The scheme's `requires` clause, freshened through the same copy: the use
    /// mints an obligation for each.
    pub requires: Vec<TraitRequirement>,
    /// The copy of each capability variable the scheme reaches, by the original's id
    /// ([`FreshenCache::copies`]), which the specialization the use mints takes: a
    /// requirement's associated effect type is linked through it too.
    pub capability_copies: HashMap<CapabilityVarId, Rc<CapabilityVar>>,
    /// The use's copy of each trait obligation the scheme carries: the use answers each under
    /// what it assumes, and links each to the instance it selects
    /// ([`TraitObligation::effects`]).
    pub obligations: Vec<Rc<TraitObligation>>,
}

impl PolyScheme {
    /// A monotype scheme: no quantified variables. Convenience for
    /// scalar operator types like `Bool → Bool`.
    pub fn mono(body: Type) -> Self {
        Self::poly(0, body)
    }

    /// Construct a polytype with the given quantification cutoff.
    pub fn poly(level: Level, body: Type) -> Self {
        Self {
            level,
            body,
            requires: Vec::new(),
            definition_scope: Telescope::empty(),
        }
    }

    pub(crate) fn defined_in(self, scope: &Telescope) -> Self {
        Self {
            definition_scope: scope.clone(),
            ..self
        }
    }

    /// This scheme stating `requires`, a polymorphic annotation's `requires` clause.
    pub fn with_requires(self, requires: Vec<Rc<TraitRequirement>>) -> Self {
        Self { requires, ..self }
    }

    /// Mint a fresh copy of `body` with quantified variables replaced
    /// by fresh variables at `current_level`.
    ///
    /// Called at every use site of the scheme to ensure each occurrence
    /// gets independent constraints (e.g. two uses of `Compare` can
    /// compare `Int`s and `String`s respectively without conflict).
    pub fn instantiate(&self, solver: &mut Solver, current_level: Level) -> Type {
        #[cfg(debug_assertions)]
        let before = Minted::now();
        let mut cache = FreshenCache::new();
        let ty = freshen_above(
            solver,
            self.level,
            &self.body,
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
    /// parameters** and state a `requires` clause: the body, each parameter's
    /// bound, and each requirement, freshened through one copy, so a parameter is
    /// one variable across all three.
    ///
    /// The caller records `instantiation <: bound` for each bound and an obligation
    /// for each requirement: both are checked at every use, at the use's types
    /// (`src/ccl/design/type-parameters.md`, "Instantiation"). A variable minted for
    /// a parameter stands in `telescope`, the use site's, since a parameter has no
    /// variable a copy could inherit a scope from. Every other variable stands there too,
    /// under the binders its original stood under inside the definition
    /// ([`FreshenCache::use_telescope`]).
    pub fn instantiate_with_params(
        &self,
        solver: &mut Solver,
        current_level: Level,
        telescope: &Telescope,
        use_at: crate::ccl::provenance::NodeId,
        assumptions: &[Rc<TraitRequirement>],
    ) -> Instance {
        #[cfg(debug_assertions)]
        let before = Minted::now();
        let mut cache = FreshenCache::new();
        cache.use_at = Some(use_at);
        cache.use_assumptions = assumptions.to_vec();
        cache.param_telescope = Some(telescope.clone());
        cache.use_telescope = Some(telescope.clone());
        cache.definition_site = Some(self.definition_scope.clone());
        let at = FreshenLevel::At(current_level);
        let ty = freshen_above(solver, self.level, &self.body, at, &mut cache);
        let requires: Vec<TraitRequirement> = self
            .requires
            .iter()
            .map(|r| r.map_types(|t| freshen_above(solver, self.level, t, at, &mut cache)))
            .collect();
        // A bound can name a parameter nothing freshened yet, which the bound's own
        // freshening then maps, so the parameters are drained until none is new.
        let mut bounds = Vec::new();
        let mut done = std::collections::HashSet::new();
        loop {
            let mut pending: Vec<_> = cache
                .params
                .values()
                .filter(|(param, _)| !done.contains(&param.id))
                .cloned()
                .collect();
            if pending.is_empty() {
                break;
            }
            pending.sort_by(|a, b| a.0.cmp(&b.0));
            for (param, instantiation) in pending {
                done.insert(param.id);
                // A family parameter this freshening re-opens carries its bound on its own.
                if param.arity > 0 {
                    continue;
                }
                if let Some(bound) = &param.bound {
                    let bound = freshen_above(solver, self.level, bound, at, &mut cache);
                    bounds.push((instantiation, bound, param.bound_at));
                }
            }
        }
        // An instantiated family parameter's variable is below its bound at the variable's own
        // binders ([`FreshenCache::family_params`]).
        let mut families: Vec<_> = cache.family_params.values().cloned().collect();
        families.sort_by(|a, b| a.0.cmp(&b.0));
        for (param, names, var) in families {
            if let Some(bound) = &param.bound {
                let fresh = freshen_above(solver, self.level, bound, at, &mut cache);
                let bound = crate::ccl::subst::family_at_names(solver, &fresh, &names);
                bounds.push((var, bound, param.bound_at));
            }
        }
        let (ty, requires, bounds) = if cache.binders.is_empty() {
            (ty, requires, bounds)
        } else {
            rename_instance_binders(solver, &cache);
            let _f = crate::ccl::provenance::copy_frame("infer.instance_binders");
            let renames: crate::ccl::scope::Renames = cache.binders.clone().into_iter().collect();
            (
                instance_type(solver, &ty, &renames),
                requires
                    .iter()
                    .map(|r| instance_requirement(solver, r, &renames))
                    .collect(),
                bounds
                    .iter()
                    .map(|(v, b, at)| {
                        (
                            instance_type(solver, v, &renames),
                            instance_type(solver, b, &renames),
                            *at,
                        )
                    })
                    .collect(),
            )
        };
        // The instance is the body, each bound with its instantiation, and each requirement.
        #[cfg(debug_assertions)]
        assert_copied_apart_from(solver, self.level, &cache, before, &mut |visit| {
            visit(&ty);
            for (instantiation, bound, _) in &bounds {
                visit(instantiation);
                visit(bound);
            }
            for r in &requires {
                r.args.iter().for_each(&mut *visit);
                r.assoc.iter().for_each(|(_, t)| visit(t));
                r.binders.iter().for_each(|(_, t)| visit(t));
            }
        });
        Instance {
            ty,
            bounds,
            requires,
            capability_copies: cache
                .copies::<Rc<CapabilityVar>>()
                .filter_map(|(key, copy)| match key {
                    HeldKey::Capability(id) => Some((id, copy)),
                    _ => None,
                })
                .collect(),
            obligations: cache
                .copies::<Rc<TraitObligation>>()
                .map(|(_, copy)| copy)
                .collect(),
        }
    }

    /// [`instantiate`](Self::instantiate), stamping the *use site's* telescope
    /// on every variable the instantiation mints. For an operator scheme the
    /// template's variables stand nowhere — they were built outside any
    /// program scope, so inheriting their (empty) telescopes would leave the
    /// instantiation's variables scope-free at a position that has scope, and
    /// a dependent refinement flowing into an operand variable would be an open
    /// record. A *let*-generalized scheme instantiates through
    /// [`instantiate_with_params`](Self::instantiate_with_params), whose variables keep the
    /// binders the definition's own stood under, entered after the use site's
    /// ([`FreshenCache::use_telescope`]).
    pub fn instantiate_in(
        &self,
        solver: &mut Solver,
        current_level: Level,
        telescope: &Telescope,
    ) -> Type {
        #[cfg(debug_assertions)]
        let before = Minted::now();
        let mut cache = FreshenCache::new();
        cache.site_telescope = Some(telescope.clone());
        let ty = freshen_above(
            solver,
            self.level,
            &self.body,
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

/// The first variable and funkind variable ids an instantiation could mint: whatever has a smaller
/// id stood before it, and whatever has a larger one the instantiation made.
#[cfg(debug_assertions)]
#[derive(Clone, Copy)]
pub(crate) struct Minted {
    var: InferVarId,
    funkind: FunKindVarId,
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
        kinds: std::collections::HashSet<FunKindVarId>,
        terms: std::collections::HashSet<crate::ccl::PredicateId>,
        /// The copies the cache holds, which a specialization may have taken from its use's
        /// instantiation before `before` (`UseCapabilities::copies`).
        capability_copies: std::collections::HashSet<CapabilityVarId>,
        /// The binders the freshening renamed: a copy names their renames, never them.
        renamed: std::collections::HashSet<crate::ccl::ty::WitnessId>,
    }
    impl Audit<'_> {
        /// A substitution a copy's bound or funkind edge carries: the kinds its eliminations name
        /// are audited as the copy's own, and it names no binder the freshening renamed.
        fn subst(&mut self, subst: &Subst) {
            for k in subst.eliminated_kinds() {
                self.kind(&FunKind::Var(Rc::clone(k)));
            }
            for w in subst.witness_ids() {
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
        fn term(&mut self, term: &Rc<TypedExpr>) {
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
                if let Repr::Var(c) = capabilities.repr() {
                    assert!(
                        c.uid >= self.before.capability
                            || c.level(self.solver) <= self.lim
                            || self.capability_copies.contains(&c.uid),
                        "an instantiation shares a capability variable above the cutoff {} with its scheme: {c:?}",
                        self.lim
                    );
                }
            }
            for r in ty.refinements() {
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

/// A term a freshening copied: the original, held so that its address is not reused, and the copy.
type TermCopy = (Rc<TypedExpr>, Rc<TypedExpr>);

/// Cache for [`freshen_above`]: each original quantified variable maps to its
/// single fresh replacement so multiple occurrences share the same fresh var,
/// and each quantified channel-domain name ([`Type::ChanDom`]) maps to its
/// single fresh (or pre-seeded — see [`seed_chan_dom_pairings`]) rename.
#[derive(Default)]
pub struct FreshenCache {
    /// The first variable this freshening can mint. Earlier variables keep their existing
    /// witness scopes when a function carrying them is copied.
    pub first_var: Option<InferVarId>,
    /// When set, every variable this freshening mints stands at *this* telescope instead
    /// of its original's — the operator-scheme instantiation mode
    /// ([`PolyScheme::instantiate_in`]). A template's own variables stand nowhere but under
    /// the template's own functions, so an original's telescope holds only those
    /// functions' binders, and the copy enters each after the site's as this
    /// instantiation names it ([`binders`](Self::binders)). Unset for specialization
    /// clones, which stand where their definition stood or under the binders their use
    /// entered ([`entered_binders`](Self::entered_binders)).
    pub site_telescope: Option<Telescope>,
    /// Each solver handle this freshening copied, by the original's key, with its copy: an
    /// inference, barrier, kind or capability variable, an ordering requirement, a trait
    /// obligation ([`HeldKey`]). Every kind is copied once per freshening and the same copy is
    /// read wherever the original is, so two uses of one generalized definition are
    /// constrained apart: a kind forced to `Data` at one use stays open at another, and a
    /// `String` use of `λ 𝑥 → 𝑥 + 1` does not narrow the `Int` use's obligation. A copy is
    /// recorded before the original's state is copied into it, so a cycle reaches the copy.
    pub copies: HashMap<HeldKey, CopyEntry>,
    /// Ordering copies whose operands are still being built.
    pub(crate) orderings_building: Vec<HeldKey>,
    /// Own capability entries that reach an ordering copy still being built.
    pub(crate) waiting_orderings: Vec<WaitingOrdering>,
    /// Original quantified channel-domain name → its rename. Seeded by
    /// `specialize_use` with use-site pairings; unpaired names mint fresh.
    pub chan_doms: HashMap<crate::ccl::Name, crate::ccl::Name>,
    /// Original kind-variable binder → the copy's binder at the same position.
    ///
    /// A kind variable's binders are quantified with it: they are the scope its edges
    /// rename into (`src/ccl/design/type-inference.md`, "A consumer's binders are a scope,
    /// not a name"), and the references naming them live in the bounds this freshening
    /// copies. Carrying a reference across without the rename leaves the copy's bounds
    /// spelling the definition's binder, which nothing below the copy binds — the same
    /// α-conversion [`Type::alpha_convert_sum`] performs for a written sum and
    /// [`chan_doms`](Self::chan_doms) for a rigid channel name.
    pub witnesses: HashMap<crate::ccl::ty::WitnessId, crate::ccl::ty::WitnessId>,
    /// Original type parameter → what this copy stands it at
    /// (`src/ccl/design/type-parameters.md`, "Instantiation" and "Specialization").
    ///
    /// Instantiation maps each parameter above the cutoff to a fresh variable at the
    /// use's level, which the use then bounds. A specialization clone maps the
    /// specialized binding's own parameters, the ones at the cutoff's next level, to
    /// fresh variables its pin ties to the use's types; a parameter deeper than that
    /// belongs to a definition nested in the clone, which stays generic, so it is
    /// re-minted as a new parameter.
    pub params: HashMap<crate::ccl::ty::TypeParamId, (Rc<crate::ccl::ty::TypeParam>, Type)>,
    /// The scope a variable minted for a type parameter stands in: the use site's,
    /// at instantiation, and the clone's, in a specialization clone. A parameter has no
    /// variable of its own whose telescope a copy could inherit.
    pub param_telescope: Option<Telescope>,
    /// The scope a let-generalized binding's instantiation stands in: the use site's, which
    /// holds the definition site's and every binder entered between the two. Each variable
    /// minted stands there with the binders its original stood under inside the definition
    /// entered after it, so an argument whose type reads a binder of the use site flows into
    /// the instance ([`PolyScheme::instantiate_with_params`]).
    pub use_telescope: Option<Telescope>,
    /// Each refinement predicate this freshening copied, by the original's allocation, with the
    /// original and its copy ([`freshen_refinement_predicate`]). The original is held so that its
    /// address cannot be reused while the entry stands.
    pub(crate) predicates: HashMap<*const TypedExpr, TermCopy>,
    /// Each substitution payload this freshening copied, by the original's allocation and
    /// whether the instance's binder names were applied, with the original and its copy
    /// ([`freshen_payload`]).
    pub(crate) payloads: HashMap<(*const TypedExpr, bool), TermCopy>,
    /// The level bound and the target level of the copies [`Self::predicates`] and
    /// [`Self::payloads`] hold, set by the first copy. A copy depends on both, so one cache serves
    /// one of each ([`Self::enter_term_copy`]).
    pub(crate) term_copy_frame: Option<(Level, FreshenLevel)>,
    /// The definition's enclosing scope, recorded at its binding. It determines which
    /// binders a copy keeps, independent of the scope where the copy stands.
    /// None for a copy that keeps every original name.
    pub definition_site: Option<Telescope>,
    /// The binders a specialization clone stands under besides its definition's: those
    /// between the definition and the use that the use's instance reads, which the clone is
    /// placed under (`infer::solve::specialize_use`). Each variable minted stands where its
    /// original did with these entered.
    pub entered_binders: Vec<crate::ccl::Name>,
    /// The obligation copies a specialization clone reset, having assumed one of the
    /// binding's own type parameters ([`Self::own_params`]): each resolves against its trait's
    /// instances once the pin delivers the use's types (`infer::solve::specialize_use`).
    pub reset_obligations: Vec<Rc<TraitObligation>>,
    /// For a specialization clone, the specialized binding's own type parameters:
    /// an obligation copy assuming one is reset
    /// ([`TraitObligation::reset_for_specialization`]), and the rest of its
    /// assumptions are freshened with the clone. `None` for an instantiation.
    pub own_params: Option<Rc<[crate::ccl::ty::TypeParamId]>>,
    /// The use an instantiation or a specialization clone is made for, where each copy of an
    /// ordering requirement is reported (`docs/chl-spec.md`, "Conditional ordering
    /// requirements"). `None` for a copy no use makes.
    pub use_at: Option<crate::ccl::provenance::NodeId>,
    /// The assumptions in scope at that use: each copy of a trait obligation or an ordering
    /// requirement made for the use is answered under them too, its instantiation's and its
    /// specialization's alike.
    pub use_assumptions: Vec<Rc<TraitRequirement>>,
    /// An operator scheme's Pi binder → the name this instantiation gives it.
    pub binders: HashMap<crate::ccl::Name, crate::ccl::Name>,
    /// The names in `binders`' values: each a name [`Self::binder_name`] minted.
    pub(crate) minted_binders: std::collections::HashSet<crate::ccl::Name>,
    /// Opened family parameter → what this instantiation stands it at: a variable that may
    /// read the binders beside it, one per term the parameter is applied to. An application
    /// is the variable with those binders discharged to its terms
    /// (`src/ccl/design/nominal-types.md`, "Family parameters").
    pub family_params: HashMap<
        crate::ccl::ty::TypeParamId,
        (Rc<crate::ccl::ty::TypeParam>, Vec<crate::ccl::Name>, Type),
    >,
    /// Fixed-field dependencies, each minted with its holder's fixed part, before the holder,
    /// and installed once the holder is registered. Minting reads no recorded state.
    pub(crate) pending_installation: Vec<Held>,
    /// Type-variable records can wait until other records have named their copies.
    /// Draining them at the outermost copy bounds the stack by type structure, not
    /// by the length of the solver's bound graph.
    pub(crate) deferred_installation: std::collections::VecDeque<Held>,
    pub(crate) installing: bool,
}

/// A recorded copy's lifecycle, in the same map that makes it reachable.
/// Proof copies and handles seeded by a caller are installed directly.
pub enum CopyEntry {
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

pub(crate) struct WaitingOrdering {
    on: HeldKey,
    copy: Rc<CapabilityVar>,
    capability: crate::ccl::capabilities::LocatedCapability,
}

impl FreshenCache {
    pub fn new() -> Self {
        Self::default()
    }

    /// Check that a term copy made at the level bound `lim` and the target `target` may be read
    /// from or stored in this cache. Every term copy one cache holds was made at one level bound
    /// and one target: a copy found by the original's allocation is returned without asking
    /// either, so a cache serving a second would return a copy made for the first.
    fn enter_term_copy(&mut self, lim: Level, target: FreshenLevel) {
        let frame = *self.term_copy_frame.get_or_insert((lim, target));
        assert!(
            frame == (lim, target),
            "one freshening copies its terms at one level bound and one target: {frame:?} then \
             {:?}",
            (lim, target)
        );
    }

    /// The scope a copy of a variable standing in `original` stands in.
    ///
    /// An operator scheme's template stands nowhere but under its own functions' binders, so the
    /// copy enters each, as this instantiation names it, after the site's
    /// ([`Self::site_telescope`]). A let-generalized binding's instance stands at the use with
    /// the binders its original stood under inside the definition entered after it, each of the
    /// definition's own under the instance's name ([`Self::binders`]);
    /// [`rename_instance_binders`] carries the renames into what the copies' bounds read. A
    /// specialization clone stands where its original did, each of the definition's own binders
    /// under the clone's name, with the binders its use entered ([`Self::entered_binders`]).
    pub(crate) fn copied_telescope(&mut self, original: &Telescope) -> Telescope {
        if let Some(site) = self.site_telescope.clone() {
            let mut template: Vec<_> = original.iter().cloned().collect();
            template.reverse();
            return template
                .into_iter()
                .fold(site, |t, n| t.extended(self.binder_name(&n)));
        }
        match self.use_telescope.clone() {
            Some(site) => {
                let definition = self
                    .definition_site
                    .clone()
                    .expect("an instance knows the scope of its definition");
                site.entered_from_as(original, |n| {
                    if is_definition_binder(&definition, n) && !self.names_instance_binder(n) {
                        self.binder_name(n)
                    } else {
                        n.clone()
                    }
                })
            }
            None => {
                let renamed = match self.definition_site.clone() {
                    Some(site) => {
                        let mut entries: Vec<crate::ccl::Name> = original
                            .iter()
                            .map(|n| {
                                if is_definition_binder(&site, n) && !self.names_instance_binder(n)
                                {
                                    self.binder_name(n)
                                } else {
                                    n.clone()
                                }
                            })
                            .collect();
                        entries.reverse();
                        entries
                            .into_iter()
                            .fold(Telescope::empty(), |t, n| t.extended(n))
                    }
                    None => original.clone(),
                };
                renamed.entered(self.entered_binders.iter().cloned())
            }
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
    pub fn record_copy<K: HeldKind>(&mut self, original: &K, copy: K) {
        let previous = self
            .copies
            .insert(original.held_key(), CopyEntry::Installed(copy.into_held()));
        debug_assert!(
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
        if self.site_telescope.is_some() {
            return self.binder_name(n);
        }
        match self.definition_site.clone() {
            Some(site) if is_definition_binder(&site, n) => self.binder_name(n),
            _ => n.clone(),
        }
    }

    /// The renames this instance owes `names`: each of the definition's binders among them, to
    /// the name this instance gives it ([`is_definition_binder`]). Empty for a freshening that
    /// keeps its definition's names.
    fn instance_renames(
        &mut self,
        names: impl IntoIterator<Item = crate::ccl::Name>,
    ) -> crate::ccl::scope::Renames {
        let Some(site) = self.definition_site.clone() else {
            return crate::ccl::scope::Renames::new();
        };
        let owed: Vec<crate::ccl::Name> = names
            .into_iter()
            .filter(|n| is_definition_binder(&site, n) && !self.names_instance_binder(n))
            .collect();
        owed.into_iter()
            .map(|n| {
                let to = self.binder_name(&n);
                (n, to)
            })
            .collect()
    }

    /// Whether `n` is a name this freshening gave one of the definition's binders: the
    /// instance's own, already renamed.
    fn names_instance_binder(&self, n: &crate::ccl::Name) -> bool {
        self.minted_binders.contains(n)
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

    /// `key` with each of the copied definition's own binders it names under this copy's name
    /// for it ([`Self::instance_renames`]).
    fn renamed_key(
        &mut self,
        key: &crate::ccl::place::FootprintKey,
    ) -> crate::ccl::place::FootprintKey {
        use crate::ccl::place::FootprintKey;
        let named = std::cell::RefCell::new(Vec::new());
        key.mapped_names(&|name| {
            named.borrow_mut().push(name.clone());
            Some(FootprintKey::value(name.clone()))
        });
        let renames = self.instance_renames(named.into_inner());
        key.mapped_names(&|name| {
            Some(FootprintKey::value(
                renames.get(name).cloned().unwrap_or_else(|| name.clone()),
            ))
        })
        .unwrap_or_else(|| key.clone())
    }

    /// Name afresh each of `names` that is the copied definition's own binder
    /// ([`is_definition_binder`]): a clone's term binders, named before its types are copied so
    /// the two agree.
    pub fn name_definition_binders(&mut self, names: impl IntoIterator<Item = crate::ccl::Name>) {
        if let Some(scope) = self.definition_site.clone() {
            for n in names {
                assert!(
                    !scope.contains(&n),
                    "a definition binds a name already in its enclosing scope"
                );
                if is_definition_binder(&scope, &n) {
                    self.binder_name(&n);
                }
            }
        }
    }

    /// The name this freshening gives the binder `n`, minted the first time it is asked. A name
    /// this freshening minted is already the instance's and is its own.
    fn binder_name(&mut self, n: &crate::ccl::Name) -> crate::ccl::Name {
        if self.names_instance_binder(n) {
            return n.clone();
        }
        let minted = &mut self.minted_binders;
        self.binders
            .entry(n.clone())
            .or_insert_with(|| {
                let to = crate::ccl::Name::fresh_like(n);
                minted.insert(to.clone());
                to
            })
            .clone()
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
    /// [`Preserve`](Self::Preserve), with every level raised by this much. A
    /// specialization made for a use inside a definition checked alone stands at
    /// least as deep as that definition's opaque type parameters, so they can flow
    /// into it (`src/ccl/design/type-parameters.md`, "Specialization").
    Raise(Level),
}

impl FreshenLevel {
    /// The level a fresh copy of something at `original` is minted at.
    pub fn level_of(self, original: Level) -> Level {
        match self {
            FreshenLevel::At(level) => level,
            FreshenLevel::Preserve => original,
            FreshenLevel::Raise(by) => original + by,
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
    match fun_kind {
        FunKind::Compute | FunKind::Data(None) => fun_kind.clone(),
        FunKind::Data(Some(witnesses)) => FunKind::Data(Some(Rc::new(
            witnesses
                .iter()
                .map(|w| w.map_types(|t| freshen_above(solver, lim, t, target, cache)))
                .collect(),
        ))),
        FunKind::Var(kv) => FunKind::Var(freshen_handle(solver, lim, kv, target, cache)),
    }
}

/// A conditional requirement with its operands copied through the function's substitution.
fn freshen_requirement(
    solver: &mut Solver,
    lim: Level,
    r: &crate::ccl::capabilities::Requirement,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> crate::ccl::capabilities::Requirement {
    if r.ordering().is_none() {
        return r.map_types(|t| freshen_above(solver, lim, t, target, cache));
    }
    freshen_handle(solver, lim, r, target, cache)
}

/// A new copy of `r`, an ordering requirement, over its positions, source and capabilities
/// as this freshening copies them ([`freshen_held`]).
fn copy_ordering(
    solver: &mut Solver,
    lim: Level,
    r: &crate::ccl::capabilities::Requirement,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> crate::ccl::capabilities::Requirement {
    let order = r
        .ordering()
        .expect("an ordering handle holds an ordering requirement");
    let iter = order
        .iter
        .as_ref()
        .map(|t| freshen_above(solver, lim, t, target, cache));
    let positions = freshen_above(solver, lim, &order.positions, target, cache);
    let capabilities = match order.capabilities.repr() {
        Repr::Var(v) => Capabilities::var(freshen_handle(solver, lim, v, target, cache)),
        _ => order.capabilities.clone(),
    };
    let assumptions = order.assumptions(solver).to_vec();
    let (node, source) = cache
        .use_at
        .map_or((order.node, order.source), |at| (at, at));
    let copy = crate::ccl::capabilities::Requirement::orderable_if_required_by(
        solver,
        positions,
        capabilities,
        node,
        source,
        iter,
        assumptions,
    );
    let copy = match cache.use_at {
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
    if cache.use_at.is_some() {
        if cache.own_params.is_none() {
            copy.record(solver);
        }
        copy.ordering()
            .expect("a copy of an ordering requirement is one")
            .assume_more(solver, cache.use_assumptions.iter().cloned());
    }
    cache.record_copy(r, copy.clone());
    copy
}

/// `capabilities` as this freshening copies what they hold: each variable through
/// [`freshen_held`], each known set's requirements and raised types as a copied variable's own
/// are. Written clauses are kept: lowering wrote them, and they hold nothing of a run.
fn freshen_capabilities(
    solver: &mut Solver,
    lim: Level,
    capabilities: &Capabilities,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Capabilities {
    match capabilities.repr() {
        Repr::Var(v) => Capabilities::var(freshen_handle(solver, lim, v, target, cache)),
        Repr::Known(set) => {
            Capabilities::known(freshen_capability_set(solver, lim, set, target, cache))
        }
        Repr::Written(_) => capabilities.clone(),
        Repr::Children(_) => capabilities.map_children(|part, catches| {
            let part = freshen_capabilities(solver, lim, part, target, cache);
            let catches = catches.map(|types| {
                Rc::from(
                    types
                        .iter()
                        .map(|ty| freshen_above(solver, lim, ty, target, cache))
                        .collect::<Vec<_>>(),
                )
            });
            (part, catches)
        }),
    }
}

/// A known capability set's copy: every type it holds freshened, as a copied variable's own
/// capabilities are ([`Copied`]).
fn freshen_capability_set(
    solver: &mut Solver,
    lim: Level,
    set: &crate::ccl::capabilities::CapabilitySet,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> crate::ccl::capabilities::CapabilitySet {
    let mut copy = set.clone();
    copy.requires = set
        .requires
        .iter()
        .map(|r| freshen_requirement(solver, lim, r, target, cache))
        .collect();
    copy.causes = set
        .causes
        .iter()
        .map(|e| match e {
            crate::ccl::capabilities::Effect::Raise(raised) => {
                let ty = freshen_above(solver, lim, &raised.ty, target, cache);
                crate::ccl::capabilities::Effect::Raise(raised.instantiated(ty, cache.use_at))
            }
            e => e.map_types(&mut |ty| freshen_above(solver, lim, ty, target, cache)),
        })
        .collect();
    copy.tops = set
        .tops
        .iter()
        .map(|top| crate::ccl::capabilities::Every {
            except: top
                .except
                .iter()
                .map(|item| item.map_types(&mut |ty| freshen_above(solver, lim, ty, target, cache)))
                .collect(),
            ..top.clone()
        })
        .collect();
    copy.params = set
        .params
        .iter()
        .map(|param| crate::ccl::capabilities::ClauseParam {
            except: param
                .except
                .iter()
                .map(|item| item.map_types(&mut |ty| freshen_above(solver, lim, ty, target, cache)))
                .collect(),
            ..param.clone()
        })
        .collect();
    copy.vars = set
        .vars
        .values()
        .map(|v| {
            let c = freshen_handle(solver, lim, v, target, cache);
            (c.uid, c)
        })
        .collect();
    copy.params = copy
        .params
        .into_iter()
        .map(|mut p| {
            p.except = p
                .except
                .into_iter()
                .map(|item| freshen_filter_item(solver, lim, item, target, cache))
                .collect();
            p
        })
        .collect();
    copy.tops = copy
        .tops
        .into_iter()
        .map(|mut top| {
            top.except = top
                .except
                .into_iter()
                .map(|item| freshen_filter_item(solver, lim, item, target, cache))
                .collect();
            top
        })
        .collect();
    copy
}

/// `filter`, an edge of a copied capability variable's, as the copy's edge: it waits on the
/// copy's kind, catches at the copy's types, and states or takes away the copy's capabilities.
fn freshen_filter(
    solver: &mut Solver,
    lim: Level,
    mut filter: crate::ccl::capabilities::Filter,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> crate::ccl::capabilities::Filter {
    if let Some(kind) = &filter.when_data {
        filter.when_data = Some(freshen_handle(solver, lim, kind, target, cache));
    }
    if let Some(catch) = &filter.catches {
        let clauses = catch
            .clauses()
            .iter()
            .map(|c| freshen_above(solver, lim, c, target, cache))
            .collect();
        filter.catches = Some(Rc::new(catch.instantiated(clauses)));
    }
    filter.reference_arguments = filter
        .reference_arguments
        .into_iter()
        .map(|(name, ty)| (name, freshen_above(solver, lim, &ty, target, cache)))
        .collect();
    filter.stated = filter
        .stated
        .into_iter()
        .map(|item| freshen_filter_item(solver, lim, item, target, cache))
        .collect();
    filter.except = filter
        .except
        .into_iter()
        .map(|item| freshen_filter_item(solver, lim, item, target, cache))
        .collect();
    filter.discharges = filter
        .discharges
        .into_iter()
        .map(|r| {
            let r = freshen_requirement(solver, lim, &r, target, cache);
            let Capability::Requires(r) = cache.renamed_capability(&Capability::Requires(r)) else {
                unreachable!("renaming a discharged requirement keeps it a requirement")
            };
            r
        })
        .collect();
    // A function body's reads name the binders of the body the copy renames, and its calls are
    // the copy's calls.
    if let Some(reads) = filter.read_points.clone() {
        let calls = reads
            .calls_made()
            .map(|call| freshen_handle(solver, lim, call, target, cache))
            .collect();
        filter.read_points = Some(Rc::new(
            reads.renamed(&mut |key| cache.renamed_key(key), calls),
        ));
    }
    // A function body's keys, restated at the function's parameters, name the binders of the
    // body the copy renames: the copy's capabilities name the copy's.
    if let Some(crate::ccl::capabilities::KeyTransport::Parameters(keys)) = filter.keys.as_deref() {
        let keys = keys
            .iter()
            .map(|(from, to)| {
                (
                    cache.renamed_key(from),
                    to.as_ref().map(|to| cache.renamed_key(to)),
                )
            })
            .collect();
        filter.keys = Some(Rc::new(crate::ccl::capabilities::KeyTransport::Parameters(
            keys,
        )));
    }
    // A constraint's substitutions name the copied definition's binders, in their keys and in
    // the actual arguments they discharge to: the copy's edge names the copy's.
    if let Some(crate::ccl::capabilities::KeyTransport::Edge { source, holder }) =
        filter.keys.as_deref()
    {
        let source = freshen_subst_payloads(solver, lim, source, target, cache);
        let holder = freshen_subst_payloads(solver, lim, holder, target, cache);
        filter.keys = Some(Rc::new(crate::ccl::capabilities::KeyTransport::Edge {
            source,
            holder,
        }));
    }
    filter
}

/// A capability a copied edge states or takes away, at the instance's names and types.
fn freshen_filter_item(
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
            Capability::Causes(Effect::Raise(raised.instantiated(ty, cache.use_at)))
        }
        Capability::Every(mut top) => {
            top.except = top
                .except
                .into_iter()
                .map(|item| freshen_filter_item(solver, lim, item, target, cache))
                .collect();
            Capability::Every(top)
        }
        Capability::Param(mut param) => {
            param.except = param
                .except
                .into_iter()
                .map(|item| freshen_filter_item(solver, lim, item, target, cache))
                .collect();
            Capability::Param(param)
        }
        item => {
            let item = item.map_types(&mut |ty| freshen_above(solver, lim, ty, target, cache));
            cache.renamed_capability(&item)
        }
    }
}

/// A copy of a capability variable carries its own capabilities, its edges and its bounds.
impl Copied for Capabilities {
    fn copy_fixed(
        _solver: &mut Solver,
        _lim: Level,
        _original: &Rc<CapabilityVar>,
        _level: Level,
        _telescope: &Telescope,
        _target: FreshenLevel,
        _cache: &mut FreshenCache,
    ) {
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
        // A capability naming a parameter that stands for a clause is the definition's rigid
        // stand-in for what each use passes (`InferCtx::open_poly`), as an opened type parameter
        // stands for itself. A copy above the cutoff is the use's variable for the parameter, as a
        // copied type parameter is a fresh variable, so it holds what the use's arguments bring
        // instead.
        for capability in original.own(solver) {
            match &capability.item {
                Capability::Param(_) => {}
                // A use raises the exception at its own instance of the definition's types, and as
                // an exception of its own: two uses are two exceptions.
                Capability::Causes(crate::ccl::capabilities::Effect::Raise(raised)) => {
                    let ty = freshen_above(solver, lim, &raised.ty, target, cache);
                    let raised = raised.instantiated(ty, cache.use_at);
                    copy.record(
                        solver,
                        crate::ccl::capabilities::LocatedCapability {
                            item: Capability::Causes(crate::ccl::capabilities::Effect::Raise(
                                raised,
                            )),
                            ..capability.clone()
                        },
                    );
                }
                Capability::Requires(r) => {
                    if r.ordering().is_some() && cache.orderings_building.contains(&r.held_key()) {
                        cache.waiting_orderings.push(WaitingOrdering {
                            on: r.held_key(),
                            copy: Rc::clone(copy),
                            capability,
                        });
                        continue;
                    }
                    let requirement = freshen_requirement(solver, lim, r, target, cache);
                    let item = cache.renamed_capability(&Capability::Requires(requirement));
                    copy.record(
                        solver,
                        crate::ccl::capabilities::LocatedCapability { item, ..capability },
                    );
                }
                _ => {
                    let item = capability
                        .item
                        .map_types(&mut |ty| freshen_above(solver, lim, ty, target, cache));
                    let item = cache.renamed_capability(&item);
                    copy.record(
                        solver,
                        crate::ccl::capabilities::LocatedCapability { item, ..capability },
                    );
                }
            }
        }
        for (source, filter) in original.incoming(solver) {
            let source = freshen_handle(solver, lim, &source, target, cache);
            let filter = freshen_filter(solver, lim, filter, target, cache);
            copy.flows_from(solver, &source, filter);
        }
        // An edge into a variable this freshening leaves in place, an enclosing scope's, is the
        // copy's too: what the copy holds flows there as what the original holds does. An edge
        // into a variable this freshening copies comes across with that copy's incoming edges.
        for (sink, filter) in original.outgoing(solver) {
            if cache.copy_of(&sink).is_some() || sink.level(solver) > lim {
                continue;
            }
            let filter = freshen_filter(solver, lim, filter, target, cache);
            sink.flows_from(solver, copy, filter);
        }
        // Each use answers the bounds the definition states: a use's arguments can add capabilities
        // its copy holds and the definition's variable never does. A part a parameter stands in
        // admits whatever the use passes there, and the definition was checked against it, less
        // what the clause takes from the parameter: the top of its direction less that.
        for mut upper in original.uppers(solver) {
            // The copy is noted by the use that makes it ([`CapabilityVar::note_use`]).
            if let crate::ccl::capabilities::Blame::NestedTransaction { used_at, .. } =
                &mut upper.blame
            {
                *used_at = None;
            }
            // The bound states the definition's own binders in its keys, which the copy names
            // afresh.
            upper.set = upper
                .set
                .map_types(&mut |ty| freshen_above(solver, lim, ty, target, cache));
            upper.set.requires = upper
                .set
                .requires
                .into_iter()
                .map(|r| {
                    let r = if r.ordering().is_some() {
                        freshen_requirement(solver, lim, &r, target, cache)
                    } else {
                        r
                    };
                    match cache.renamed_capability(&Capability::Requires(r)) {
                        Capability::Requires(r) => r,
                        _ => unreachable!("renaming a requirement keeps it a requirement"),
                    }
                })
                .collect();
            upper.set.causes = std::mem::take(&mut upper.set.causes)
                .into_iter()
                .map(|e| match cache.renamed_capability(&Capability::Causes(e)) {
                    Capability::Causes(e) => e,
                    _ => unreachable!("renaming an effect keeps it an effect"),
                })
                .collect();
            upper.forbidden = upper
                .forbidden
                .iter()
                .map(|e| e.map_types(&mut |ty| freshen_above(solver, lim, ty, target, cache)))
                .collect();
            for param in std::mem::take(&mut upper.set.params) {
                if !param.except.is_empty() {
                    let every = crate::ccl::capabilities::Every::of_direction(param.of_causes)
                        .less(solver, param.except.iter().cloned());
                    upper.set.add_every_in(solver, every);
                } else if param.of_causes {
                    upper.of_causes = false;
                } else {
                    upper.of_requires = false;
                }
            }
            if upper.of_requires || upper.of_causes || !upper.forbidden.is_empty() {
                copy.bound_above(solver, upper);
            }
        }
    }
}

/// A sort of solver variable a freshening copies ([`copy_var`]).
trait Copied: Recorded {
    /// Whether copying other values can read this variable's installed state.
    /// Kind copies bind witness names, for example, before a type names them.
    const INSTALL_IMMEDIATELY: bool = true;

    /// What the copy of `original` carries besides what every variable has, made before the copy
    /// is minted at `level` in `telescope`.
    fn copy_fixed(
        solver: &mut Solver,
        lim: Level,
        original: &Rc<SolverVar<Self>>,
        level: Level,
        telescope: &Telescope,
        target: FreshenLevel,
        cache: &mut FreshenCache,
    ) -> Self::Fixed;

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

/// A new copy of the solver variable `original` with what the definition recorded on it
/// ([`freshen_held`]). The copy stands at the target's level for the original's, in the copy of
/// its telescope. It is registered before anything is freshened from the original: what the
/// original records can reach it again, through a cycle of bounds or of edges, and the cache is
/// what makes that reach find this copy rather than mint a second one.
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
    let outermost = !cache.installing;
    cache.installing = true;
    let ahead = cache.pending_installation.len();
    let copy = mint_copy(solver, lim, original, target, cache);
    // The holder is registered before any of its fixed-field dependencies' records may reach
    // it.
    for dependency in cache.pending_installation.split_off(ahead) {
        install_held(solver, lim, &dependency, target, cache);
    }
    if V::INSTALL_IMMEDIATELY {
        install_copy(solver, lim, original, target, cache);
    } else {
        cache
            .deferred_installation
            .push_back(original.clone().into_held());
    }
    if outermost {
        while let Some(pending) = cache.deferred_installation.pop_front() {
            install_held(solver, lim, &pending, target, cache);
        }
        cache.installing = false;
    }
    copy
}

/// Mint a fixed-field dependency, without installing what it records.
fn mint_dependency<V: Copied>(
    solver: &mut Solver,
    lim: Level,
    original: &Rc<SolverVar<V>>,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Rc<SolverVar<V>>
where
    Rc<SolverVar<V>>: HeldKind + Clone,
{
    if let Some(existing) = cache.copy_of(original) {
        return existing;
    }
    if original.level(solver) <= lim {
        return Rc::clone(original);
    }
    let copy = mint_copy(solver, lim, original, target, cache);
    cache
        .pending_installation
        .push(original.clone().into_held());
    copy
}

fn install_held(
    solver: &mut Solver,
    lim: Level,
    held: &Held,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) {
    match held {
        Held::Infer(v) => install_copy(solver, lim, v, target, cache),
        Held::FunKind(k) => install_copy(solver, lim, k, target, cache),
        Held::Capability(c) => install_copy(solver, lim, c, target, cache),
        Held::Ordering(_) | Held::Obligation(_) => {
            unreachable!("only solver variables have fixed fields")
        }
    }
}

fn install_copy<V: Copied>(
    solver: &mut Solver,
    lim: Level,
    original: &Rc<SolverVar<V>>,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) where
    Rc<SolverVar<V>>: HeldKind + Clone,
{
    let key = original.held_key();
    let copy = cache
        .copy_of(original)
        .expect("installation follows registration");
    let previous = cache
        .copies
        .insert(key, CopyEntry::Installing(copy.clone().into_held()));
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

/// The first half of [`copy_var`]: the copy of `original` minted and registered, with nothing
/// recorded on it yet. A variable whose fixed part holds another variable mints that one's copy
/// here and records on it once its own copy is registered.
fn mint_copy<V: Copied>(
    solver: &mut Solver,
    lim: Level,
    original: &Rc<SolverVar<V>>,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Rc<SolverVar<V>>
where
    Rc<SolverVar<V>>: HeldKind,
{
    let key = original.held_key();
    assert!(
        cache.copies.insert(key, CopyEntry::Minting).is_none(),
        "a fixed-field dependency cannot cycle before registration"
    );
    let level = target.level_of(original.level(solver));
    let telescope = cache.copied_telescope(&original.telescope);
    let fixed = V::copy_fixed(solver, lim, original, level, &telescope, target, cache);
    let copy = SolverVar::mint(solver, level, telescope, fixed, V::State::default());
    let previous = cache
        .copies
        .insert(key, CopyEntry::Minted(Rc::clone(&copy).into_held()));
    assert!(matches!(previous, Some(CopyEntry::Minting)));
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
    if let Some(copy) = cache.copies.get(&held.key()).and_then(CopyEntry::held) {
        return copy.clone();
    }
    if !held_above(solver, lim, held) {
        return held.clone();
    }
    match held {
        Held::Infer(v) => Held::Infer(copy_var(solver, lim, v, target, cache)),
        Held::FunKind(k) => Held::FunKind(copy_var(solver, lim, k, target, cache)),
        Held::Capability(c) => Held::Capability(copy_var(solver, lim, c, target, cache)),
        Held::Ordering(r) => {
            let key = held.key();
            cache.orderings_building.push(key);
            let copy = copy_ordering(solver, lim, r, target, cache);
            cache.orderings_building.retain(|building| *building != key);
            let (ready, rest): (Vec<_>, Vec<_>) = std::mem::take(&mut cache.waiting_orderings)
                .into_iter()
                .partition(|w| w.on == key);
            cache.waiting_orderings = rest;
            for mut waiting in ready {
                waiting.capability.item = Capability::Requires(copy.clone());
                waiting.copy.record(solver, waiting.capability);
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

/// Whether freshening copies `held`: a solver variable is copied where its level is above the
/// cutoff, and an ordering requirement or an obligation, which has no level, wherever freshening
/// reaches it. A funkind variable lowering minted is the program's, not a run's: it stands at
/// level 0, so a copy keeps it.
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
        _level: Level,
        _telescope: &Telescope,
        target: FreshenLevel,
        cache: &mut FreshenCache,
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
            Some(owner) => {
                fixed.binding_binders_of(mint_dependency(solver, lim, owner, target, cache))
            }
            None => fixed,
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
            // Minted by this solver.
            home: (),
            // The target's level for the original's.
            level: (),
            // The stamp, the binders and every edge, below.
            bounds: (),
            // A memo of the variable's component, recomputed for the copy when it is read.
            component_at: (),
            // A copy's witness positions belong to its own graph, so start without the cache.
            binder_positions_at: (),
        } = original.fields(solver);
        // **Everything the definition recorded comes across; the variable does not.** A pin the
        // definition site acquires later must not reach this instantiation, which a fresh `uid`
        // with copied state gives and a shared variable would not.
        //
        // All three, because all three are what the definition said: the construction stamp
        // (`fresh_data`'s `Data`, which no edge spells) and the bounds on either side.
        if original.stamped(solver) == crate::ccl::ty::KindPin::Data {
            copy.stamp_data(solver);
        }
        // **The binders come across renamed, before the edges.** A position the original has
        // named is named in the bounds being copied, and the copy binds its own name there, so
        // the rename has to be in the cache when those bounds are freshened. Every binder the
        // original has named, arity known or not: a name is minted ahead of the arity
        // ([`FunKindVar::binder_id_at`]).
        let _ = original.binder_ids(solver);
        for (i, from) in original.named_binder_ids(solver).into_iter().enumerate() {
            cache.witnesses.insert(from, copy.binder_id_at(solver, i));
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
                // A neighbor this freshening leaves in place, an enclosing scope's funkind
                // variable, is not copied, so its side of the edge is recorded here: the edge is
                // recorded on both ends, and `original`'s neighbor reads it as it reads its edge to
                // `original`.
                if let Some(kept) = &kept_neighbor {
                    let reverse = if lower {
                        kept.upper_edges(solver)
                    } else {
                        kept.lower_edges(solver)
                    };
                    for (back, back_edge) in reverse {
                        if matches!(&back, FunKind::Var(b) if b.uid == original.uid) {
                            // Read from the copy's frame into the neighbor's: the keys take the
                            // copy's names, and each of the definition's binders `original` stands
                            // under is read back as itself.
                            let back_edge =
                                freshen_subst_payload_terms(solver, lim, &back_edge, target, cache);
                            let renames = cache.instance_renames(
                                back_edge
                                    .mentioned_names()
                                    .into_iter()
                                    .chain(original.telescope.iter().cloned()),
                            );
                            let mut back_edge = back_edge.rename_keys(&renames);
                            for (from, to) in &renames {
                                if original.telescope.contains(from)
                                    && !back_edge.binders().any(|b| b == to)
                                {
                                    back_edge = back_edge.extended_rename(to.clone(), from.clone());
                                }
                            }
                            kept.record_under(
                                solver,
                                FunKind::Var(Rc::clone(copy)),
                                !lower,
                                back_edge,
                            );
                        }
                    }
                }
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

/// The level freshening compares with its cutoff: the highest level of the solver state `ty`
/// holds that an instantiation copies ([`super::levels::copy_level`]). That is every type,
/// funkind and capability variable, those in a capability set's payloads and in a held term's
/// type slots included, each channel domain's introduction level, and each opened type
/// parameter's level. A trait obligation or an ordering requirement has no level, and each use
/// copies it, so a type holding one stands at
/// [`Level::MAX`] and is always walked.
///
/// [`type_level`](super::type_level) is the bound's question instead: the level a bound holding
/// `ty` must stand at, which a held term's slots and a channel's level do not raise
/// ([`super::levels::bound_level`]).
fn freshen_level(solver: &Solver, ty: &Type) -> Level {
    super::levels::copy_level(solver, ty)
}

/// Whether `ty` holds an application of an opened family parameter.
fn holds_family_app(ty: &Type) -> bool {
    ty.holds_type(&|t| matches!(t, Type::FamilyApp(app) if app.param.opened_at.is_some()))
}

/// An application of the opened family parameter `app.param`, freshened: the variable this
/// instantiation stands the parameter at, its binders discharged to the application's terms
/// ([`FreshenCache::family_params`]). A parameter this freshening does not instantiate, one
/// deeper than the cutoff in a specialization clone, is re-minted as a parameter is.
fn freshen_family_app(
    solver: &mut Solver,
    lim: Level,
    app: &crate::ccl::ty::FamilyApp,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Type {
    let args: Vec<Rc<TypedExpr>> = app
        .args
        .iter()
        .map(|a| {
            let _f = crate::ccl::provenance::copy_frame("infer.freshen_family_arg");
            let mut term = (*a.term).duplicate();
            freshen_expr_type_slots(solver, &mut term, lim, target, cache);
            Rc::new(term)
        })
        .collect();
    let param = &app.param;
    let instantiated = matches!(target, FreshenLevel::At(_)) || param.level() == lim + 1;
    if !instantiated {
        let fresh = match cache.params.get(&param.id) {
            Some((_, Type::Param(p))) => Rc::clone(p),
            _ => {
                let bound = param
                    .bound
                    .as_ref()
                    .map(|b| freshen_above(solver, lim, b, target, cache));
                let kind = param.type_kind.as_deref().map(|kind| {
                    kind.map_children(|ty| freshen_above(solver, lim, ty, target, cache))
                });
                let p = crate::ccl::ty::TypeParam::opened_family(
                    param.spelling.clone(),
                    target.level_of(param.level()),
                    bound,
                    param.bound_at,
                    param.arity,
                )
                .with_type_kind(kind);
                cache
                    .params
                    .insert(param.id, (Rc::clone(param), Type::Param(Rc::clone(&p))));
                p
            }
        };
        return Type::FamilyApp(crate::ccl::ty::FamilyApp::new(fresh, args));
    }
    if !cache.family_params.contains_key(&param.id) {
        let names: Vec<crate::ccl::Name> = (0..param.arity)
            .map(|_| crate::ccl::Name::fresh(format!("__{}_k", param.spelling.to_lowercase())))
            .collect();
        let telescope = names.iter().fold(
            cache
                .param_telescope
                .clone()
                .unwrap_or_else(Telescope::empty),
            |t, n| t.extended(n.clone()),
        );
        let level = match target {
            FreshenLevel::At(at) => at,
            _ => target.level_of(param.level()),
        };
        let var = Type::Infer(InferVar::fresh_in(solver, level, &telescope));
        cache
            .family_params
            .insert(param.id, (Rc::clone(param), names, var));
    }
    let (_, names, var) = &cache.family_params[&param.id];
    crate::ccl::subst::discharge_binders(solver, names, var, &args)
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
    let first_var = *cache
        .first_var
        .get_or_insert_with(crate::ccl::infer_var::next_infer_var_id);
    // The short-circuit asks [`freshen_level`], not `type_level`: a refinement's
    // predicate holds type slots whose quantified variables a low base hides, and
    // freshening has to copy them (see [`freshen_level`] for why the two levels
    // are different questions). A `WitnessRef` is exempt outright: it is a name holding
    // no variable, so its level is 0 whether or not its binder is quantified, and what
    // decides that is the cache the arm below reads.
    if !matches!(ty, Type::WitnessRef(_)) && freshen_level(solver, ty) <= lim {
        return ty.clone();
    }
    match ty {
        // `BoundedHole` is a *pre-inference* annotation marker: `normalize_annotation`
        // erases it into a bounded variable before any constraint is emitted, so
        // the solver never sees one.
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
        Type::FamilyApp(app) if app.param.opened_at.is_none() => ty.clone(),
        Type::FamilyApp(app) => freshen_family_app(solver, lim, app, target, cache),
        // Each binder renamed as a function's is, and the body freshened opened, so an
        // application of a family parameter in it discharges that parameter's binders to the
        // terms by name.
        Type::Family { binders, body } => {
            let renamed: Vec<crate::ccl::Name> = binders
                .iter()
                .map(|(n, _)| {
                    let n = n
                        .clone()
                        .unwrap_or_else(|| crate::ccl::Name::fresh("__family_k"));
                    cache.label_name(&n)
                })
                .collect();
            let opened = crate::ccl::subst::open_family_body(
                solver,
                binders,
                body,
                |j| crate::ccl::subst::Mapping::Rename(renamed[j].clone()),
                crate::ccl::Ids::Fresh,
            );
            let fresh_body = freshen_above(solver, lim, &opened, target, cache);
            let fresh_binders = renamed
                .into_iter()
                .zip(binders)
                .map(|(n, (_, t))| (n, freshen_above(solver, lim, t, target, cache)))
                .collect();
            Type::family(solver, fresh_binders, fresh_body)
        }
        // `uncurry`'s scheme names its components as a function names its binder, so each
        // instantiation names its own, the way the `Fun` arm below renames, and the variables
        // under them follow ([`FreshenCache::binders`]).
        Type::DepTuple(components) => Type::DepTuple(
            components
                .iter()
                .map(|(name, t)| {
                    let name = match name {
                        Some(n) => Some(cache.label_name(n)),
                        _ => name.clone(),
                    };
                    (name, freshen_above(solver, lim, t, target, cache))
                })
                .collect(),
        ),
        // A channel domain minted inside the generalized definition
        // (level > lim) is *quantified* exactly like a variable — each
        // instantiation is its own channel. But a rigid name cannot be
        // identified through bounds the way a fresh var can, so instantiation
        // renames it here, cache-consistently ([`FreshenCache::chan_doms`] —
        // pre-seeded by `specialize_use` so the clone agrees with the use
        // site's pass-1 instantiation names). A free channel (level ≤ lim, a
        // captured outer defer) keeps its name: every instantiation's
        // contributions union into the one shared channel.
        Type::ChanDom(name, lvl) => {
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
        Type::Fun {
            binder,
            fun_kind,
            domain: d,
            codomain: c,
            capabilities,
        } => {
            // An operator scheme's binder names are the template's, like its witnesses, so
            // each instantiation names its own: two `box`es binding one name would put one
            // binder at two scopes. Cache-consistent, so the functions a scheme names alike
            // stay alike. A specialization clone keeps its definition's names; it stands
            // where the definition stood ([`FreshenCache::site_telescope`]).
            let binder = binder.map_names(|n| cache.label_name(n));
            let fun_kind = freshen_fun_kind(solver, fun_kind, lim, target, cache);
            let domain = freshen_above(solver, lim, d, target, cache);
            let codomain = if !binder.is_none() && holds_family_app(c) {
                // An application of a family parameter discharges that parameter's
                // binders to its terms by name, so a codomain holding one is freshened
                // opened at the binder.
                let b = crate::ccl::subst::named_binder(&binder);
                let opened = crate::ccl::subst::open_at_binder_in(
                    solver,
                    &b,
                    &domain,
                    c,
                    crate::ccl::Ids::Fresh,
                );
                let freshened = freshen_above(solver, lim, &opened, target, cache);
                crate::ccl::subst::close_at_binder(solver, &b, &freshened, crate::ccl::Ids::Fresh)
            } else {
                freshen_above(solver, lim, c, target, cache)
            };
            let out = Type::Fun {
                binder,
                fun_kind,
                domain: Box::new(domain),
                codomain: Box::new(codomain),
                capabilities: freshen_capabilities(solver, lim, capabilities, target, cache),
            };
            // The parts of a function whose kind may bind witnesses sit under those binders.
            if let Type::Fun {
                fun_kind,
                domain,
                codomain,
                ..
            } = &out
            {
                let owned = |v: &InferVar| v.uid >= first_var;
                InferVar::place_parts_under_where(solver, domain, fun_kind, &owned);
                InferVar::place_parts_under_where(solver, codomain, fun_kind, &owned);
            }
            // A scheme binds its witnesses, so each instantiation owes itself its own —
            // `box`'s scheme is one sum, and sharing its binders would make every `box`
            // in a program name the one the scheme was written with, joining two
            // independent conditional collections onto a single witness.
            if out.sum().is_some() {
                out.alpha_convert_sum(solver)
            } else {
                out
            }
        }
        Type::Tuple(ts) => Type::Tuple(
            ts.iter()
                .map(|t| freshen_above(solver, lim, t, target, cache))
                .collect(),
        ),
        Type::OpenTuple(ts) => Type::OpenTuple(
            ts.iter()
                .map(|t| freshen_above(solver, lim, t, target, cache))
                .collect(),
        ),
        Type::Nominal(decl, args) => Type::Nominal(
            decl.clone(),
            args.iter()
                .map(|t| freshen_above(solver, lim, t, target, cache))
                .collect(),
        ),
        Type::Split { input, output } => Type::Split {
            input: Box::new(freshen_above(solver, lim, input, target, cache)),
            output: Box::new(freshen_above(solver, lim, output, target, cache)),
        },
        Type::Record(fs) => Type::Record(
            fs.iter()
                .map(|(n, t)| (n.clone(), freshen_above(solver, lim, t, target, cache)))
                .collect(),
        ),
        Type::Variant(tags, openness) => Type::Variant(
            tags.iter()
                .map(|(k, t)| (k.clone(), freshen_above(solver, lim, t, target, cache)))
                .collect(),
            *openness,
        ),
        // Freshening is polarity-free (it copies structure, not constraints),
        // so the invariant payload recurses like any other position.
        // Both children recurse (mirror `Fun`): freshening the `domain` is
        // what lets a `Mut` param's fresh domain var generalize, so each call
        // site instantiates its own domain (induction index vs. `Txn`).
        Type::History {
            function,
            history_kind,
        } => Type::history_over(
            freshen_above(solver, lim, function, target, cache),
            *history_kind,
        ),
        // A witness reference names a binder, not a variable, so what freshening owes it
        // is the α-conversion its binder got. A written sum's binder is re-minted by
        // [`Type::alpha_convert_sum`] on the way out of the `Fun` arm; a kind variable's is
        // re-minted with the variable ([`copy_var`]), and the cache is what carries
        // that rename to the references — in this type and in the bounds copied with it.
        // A projection holds a term as a predicate does, and `unbox`'s stamped type holds
        // its own parameter, whose type holds the stamping's variables. Its slots freshen
        // as a predicate's do, so a specialization's projection resolves against the
        // clone's variables rather than sharing the definition's.
        Type::WitnessProjection(p) => {
            let _f = crate::ccl::provenance::copy_frame("infer.freshen_projection");
            let mut term = (*p.term).duplicate();
            freshen_expr_type_slots(solver, &mut term, lim, target, cache);
            Type::WitnessProjection(crate::ccl::ty::WitnessProjection::new(
                Rc::new(term),
                p.position,
            ))
        }
        Type::WitnessRef(w) => match cache.witnesses.get(w) {
            Some(fresh) => Type::WitnessRef(*fresh),
            None => ty.clone(),
        },
        Type::Refinement(inner, refinements) => Type::refined(
            freshen_above(solver, lim, inner, target, cache),
            // Faithfully freshen the predicate's own type slots through the same
            // `cache`, so a specialization's predicate is a proper freshen
            // instance — its slots are the clone's fresh variables, driven
            // concrete by the use's pin — rather than sharing the definition's
            // unresolved ones. Immutable predicate terms are acyclic, so this
            // cannot loop.
            refinements
                .iter()
                .map(|r| freshen_refinement_predicate(solver, lim, r, target, cache))
                .collect(),
        ),
        // A declared parameter, in an annotation slot a clone copies, names no solver
        // content and is copied as it is.
        Type::Param(param) if param.opened_at.is_none() => ty.clone(),
        Type::Param(param) => {
            if let Some((_, existing)) = cache.params.get(&param.id) {
                return existing.clone();
            }
            let telescope = cache
                .param_telescope
                .clone()
                .unwrap_or_else(Telescope::empty);
            let mut for_param = |level| {
                let v = InferVar::fresh_in(solver, level, &telescope);
                v.mark_stands_for(
                    solver,
                    crate::ccl::infer_var::StandsFor::Param(param.spelling.clone()),
                );
                Type::Infer(v)
            };
            let out = match target {
                FreshenLevel::At(at) => for_param(at),
                _ if param.level() == lim + 1 => for_param(target.level_of(param.level())),
                _ => {
                    let bound = param
                        .bound
                        .as_ref()
                        .map(|b| freshen_above(solver, lim, b, target, cache));
                    let kind = param.type_kind.as_deref().map(|kind| {
                        kind.map_children(|ty| freshen_above(solver, lim, ty, target, cache))
                    });
                    Type::Param(
                        crate::ccl::ty::TypeParam::opened(
                            param.spelling.clone(),
                            target.level_of(param.level()),
                            bound,
                            param.bound_at,
                        )
                        .with_type_kind(kind),
                    )
                }
            };
            cache
                .params
                .insert(param.id, (Rc::clone(param), out.clone()));
            out
        }
        // A `Poly` in a type slot is a definition's annotation, which `emit_let` opened
        // in place, copied with the term it annotates: in a specialization clone, or in
        // a substitution payload riding a copied bound. A parameter deeper than the
        // cutoff is re-minted, as its occurrences in the copied body are, through the
        // same cache. One that freshens to a variable, the specialized binding's own or
        // an instantiated one in a payload, keeps its name in the `Poly`, whose types
        // are what freshening made of it; nothing opens or instantiates that copy.
        Type::Poly(poly) => {
            let mut out = poly.map_types(|t| freshen_above(solver, lim, t, target, cache));
            for p in &mut out.params {
                if let Type::Param(param) = freshen_above(
                    solver,
                    lim,
                    &Type::Param(Rc::clone(&p.param)),
                    target,
                    cache,
                ) {
                    p.param = param;
                }
            }
            Type::Poly(Rc::new(out))
        }
        Type::Infer(tv) => Type::Infer(freshen_handle(solver, lim, tv, target, cache)),
    }
}

/// Rename, in every variable `cache` copied, each binder the definition binds to the name this
/// instance gives it ([`FreshenCache::binders`]): in each bound's type and substitutions, in each
/// kinding constraint and in each guarded bound.
///
/// A copy's telescope enters the instance's names as the copy is minted, but its bounds are
/// copied before every binder they read is known, so the renames run once the copy is complete.
/// Each binder is bound in one place, so every mention of a definition's binder is the
/// definition's, and the rename needs no scope (`src/ccl/design/type-inference.md`, "Every binder
/// is bound in one place").
pub(crate) fn rename_instance_binders(solver: &mut Solver, cache: &FreshenCache) {
    let _f = crate::ccl::provenance::copy_frame("infer.instance_binders");
    let renames: crate::ccl::scope::Renames = cache.binders.clone().into_iter().collect();
    let copies: Vec<Rc<InferVar>> = cache.copies::<Rc<InferVar>>().map(|(_, v)| v).collect();
    for v in copies {
        let (lows, ups, kinds, guarded) = {
            let s = v.bounds(solver);
            (
                Rc::clone(s.lower()),
                Rc::clone(s.upper()),
                s.type_kinds.clone(),
                s.guarded_upper.clone(),
            )
        };
        let (lows, ups) = map_bound_lists(&lows, &ups, |b| instance_bound(solver, b, &renames));
        let kinds = kinds
            .iter()
            .map(|k| k.map_children(|t| instance_type(solver, t, &renames)))
            .collect();
        let guarded = guarded
            .iter()
            .map(|g| crate::ccl::infer_var::GuardedBound {
                guard: {
                    let refined = Type::refined(Type::Hole, g.guard.clone());
                    instance_type(solver, &refined, &renames)
                        .refinements()
                        .iter()
                        .cloned()
                        .collect()
                },
                bound: instance_bound(solver, &g.bound, &renames),
            })
            .collect();
        let s = v.bounds_mut(solver);
        s.set_bound_lists(lows, ups);
        s.type_kinds = kinds;
        s.guarded_upper = guarded;
    }
    // A funkind copy's candidates read the definition's binders as the bounds do.
    let kinds: Vec<Rc<FunKindVar>> = cache.copies::<Rc<FunKindVar>>().map(|(_, k)| k).collect();
    for k in kinds {
        k.map_edge_kinds(solver, |solver, kind| match kind {
            FunKind::Data(Some(ws)) => FunKind::Data(Some(Rc::new(
                ws.iter()
                    .map(|w| w.map_types(|t| instance_type(solver, t, &renames)))
                    .collect(),
            ))),
            other => other.clone(),
        });
    }
    // An obligation's copy builds what it deposits from its refinement operands and its
    // associated types, which read the definition's binders as the bounds do.
    let obligations: Vec<Rc<TraitObligation>> = cache
        .copies::<Rc<TraitObligation>>()
        .map(|(_, o)| o)
        .collect();
    for o in obligations {
        o.map_assumption_rows(|r| instance_requirement(solver, r, &renames));
        o.map_frames(|frame| frame.rename_names(&renames, crate::ccl::Ids::Fresh));
        o.map_held_apps(|app| {
            match instance_type(solver, &Type::FamilyApp(app.clone()), &renames) {
                Type::FamilyApp(renamed) => renamed,
                other => unreachable!("renaming names keeps a family application one: {other}"),
            }
        });
        let assoc = o
            .assoc_types()
            .iter()
            .map(|t| instance_type(solver, t, &renames))
            .collect();
        o.set_assoc_types(assoc);
        if let Some(operands) = o.refinement_operands() {
            o.set_refinement_operands(
                operands
                    .into_iter()
                    .map(|mut expr| {
                        crate::ccl::scope::rename_names_in_term(
                            &mut expr,
                            &renames,
                            crate::ccl::Ids::Fresh,
                        );
                        expr
                    })
                    .collect(),
            );
        }
    }
}

fn map_bound_lists(
    lower: &Rc<Vec<Bound>>,
    upper: &Rc<Vec<Bound>>,
    mut f: impl FnMut(&Bound) -> Bound,
) -> (Rc<Vec<Bound>>, Rc<Vec<Bound>>) {
    let mapped_lower = Rc::new(lower.iter().map(&mut f).collect());
    let mapped_upper = if Rc::ptr_eq(lower, upper) {
        Rc::clone(&mapped_lower)
    } else {
        Rc::new(upper.iter().map(f).collect())
    };
    (mapped_lower, mapped_upper)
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
fn instance_bound(solver: &mut Solver, b: &Bound, renames: &crate::ccl::scope::Renames) -> Bound {
    let ids = crate::ccl::Ids::Fresh;
    Bound {
        origin: b.origin,
        self_subst: b.self_subst.rename_names(renames, ids),
        ty: instance_type(solver, &b.ty, renames),
        ty_subst: b.ty_subst.rename_names(renames, ids),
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
    crate::ccl::scope::rename_names_in_type(&mut ty, renames, crate::ccl::Ids::Fresh);
    read_shared_under(solver, &mut ty, renames);
    ty
}

/// Replace each variable in `ty` whose telescope holds a binder `renames` maps by its suspension
/// under those renames ([`instance_type`]).
pub(crate) fn read_shared_under(
    vars: &mut dyn crate::ccl::infer::solver::Vars,
    value: &mut impl crate::ccl::infer::solver::held::HoldsSolverState,
    renames: &crate::ccl::scope::Renames,
) {
    use crate::ccl::infer::solver::held::{HeldRewriter, HoldsSolverState};
    struct SharedUnder<'a> {
        vars: &'a mut dyn crate::ccl::infer::solver::Vars,
        renames: &'a crate::ccl::scope::Renames,
        memo: &'a crate::ccl::ccl_utils::PredMemo,
        /// The rename for each set of renamed binders a variable's telescope holds. Every
        /// suspension under one set stores the same substitution, so they share its map.
        unders: std::collections::BTreeMap<Vec<crate::ccl::Name>, Subst>,
    }

    impl HeldRewriter for SharedUnder<'_> {
        fn type_variable(&mut self, ty: &Type) -> Option<Type> {
            let Type::Infer(v) = ty else { return None };
            let mut binders: Vec<crate::ccl::Name> = v
                .telescope
                .iter()
                .filter(|n| self.renames.contains_key(*n))
                .cloned()
                .collect();
            if binders.is_empty() {
                return None;
            }
            binders.sort();
            binders.dedup();
            let renames = self.renames;
            let under = self.unders.entry(binders).or_insert_with_key(|binders| {
                Subst::renaming(binders.iter().map(|n| (n.clone(), renames[n].clone())))
            });
            Some(under.apply_type_in(self.vars, ty))
        }

        fn held_term(&mut self, held: &mut dyn crate::ccl::ty::HeldTerm) -> bool {
            let memo = self.memo;
            crate::ccl::infer::solver::held::rewrite_held_term(memo, held, |term| {
                term.rewrite_held(self)
            })
        }
    }

    let memo = crate::ccl::ccl_utils::PredMemo::new();
    value.rewrite_held(&mut SharedUnder {
        vars,
        renames,
        memo: &memo,
        unders: std::collections::BTreeMap::new(),
    });
}

/// A copy of a type variable carries its funkind variable's copy, made before the copy is
/// minted, and its bounds, kinding constraints, watches and suspended memberships, copied once
/// it is registered.
impl Copied for Type {
    const INSTALL_IMMEDIATELY: bool = false;

    fn copy_fixed(
        solver: &mut Solver,
        lim: Level,
        original: &Rc<InferVar>,
        _level: Level,
        telescope: &Telescope,
        target: FreshenLevel,
        cache: &mut FreshenCache,
    ) -> crate::ccl::infer_var::TypeVarFixed {
        debug_assert!(
            original.fun_kind().level(solver) > lim,
            "a quantified type variable's own funkind is quantified at the same cutoff"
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
            // A copy of the original's funkind variable, minted below and recorded on in
            // `copy_recorded`.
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
        // **The copy stands over a copy of the original's kind**, registered in the same cache
        // as the bounds. A variable's kind carries the edges to the kinds of the function types
        // that reached it; over a kind the cache does not know, the copied bounds arrive spelled
        // in *their* copies' binders with nothing relating those to the copy's own, and a Σ then
        // materializes declaring one name and referencing another.
        let fun_kind = mint_dependency(solver, lim, original.fun_kind(), target, cache);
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

    fn copy_recorded(
        solver: &mut Solver,
        lim: Level,
        original: &Rc<InferVar>,
        copy: &Rc<InferVar>,
        target: FreshenLevel,
        cache: &mut FreshenCache,
    ) {
        // The kinds the original sits under are this copy's kinds, whichever this walk
        // reaches first: a variable copied before the function it is a part of would
        // otherwise sit under the definition's kind, which nothing at the use relates to.
        for k in original.witness_scope_kinds(solver) {
            freshen_handle(solver, lim, &k, target, cache);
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

        // Snapshot bounds before recursing — the recursion may touch
        // other variables but must not see partially-mutated state.
        let (lows, ups, kinds) = {
            let s = original.bounds(solver);
            (
                Rc::clone(s.lower()),
                Rc::clone(s.upper()),
                s.type_kinds.clone(),
            )
        };
        // Freshen the bound's type *and* its edge substitutions' discharge
        // payloads: a payload is a captured argument *term* whose type
        // slots still reference the source graph's variables, so it is
        // freshened through the same `cache`.
        let (new_lows, new_ups) = map_bound_lists(&lows, &ups, |b| Bound {
            origin: b.origin,
            self_subst: freshen_subst_payloads(solver, lim, &b.self_subst, target, cache),
            ty: freshen_above(solver, lim, &b.ty, target, cache),
            ty_subst: freshen_subst_payloads(solver, lim, &b.ty_subst, target, cache),
            rendered: Default::default(),
        });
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
        let guarded = original.bounds(solver).guarded_upper.clone();
        let new_guarded: Vec<_> = guarded
            .iter()
            .map(|g| {
                let guarded_ty = freshen_above(
                    solver,
                    lim,
                    &Type::refined(Type::Infer(Rc::clone(original)), g.guard.clone()),
                    target,
                    cache,
                );
                crate::ccl::infer_var::GuardedBound {
                    guard: guarded_ty.refinements().iter().cloned().collect(),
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
                        ty_subst: freshen_subst_payloads(
                            solver,
                            lim,
                            &g.bound.ty_subst,
                            target,
                            cache,
                        ),
                        rendered: Default::default(),
                    },
                }
            })
            .collect();
        let s = copy.bounds_mut(solver);
        s.set_bound_lists(new_lows, new_ups);
        s.type_kinds = new_kinds;
        s.guarded_upper = new_guarded;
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
                &|solver, _, obligation, pos| {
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
                &|solver, from, obligation, pos| {
                    obligation.copy_watch(solver, from, pos, original.uid, copy)
                },
                target,
                cache,
            );
        }
    }
}

/// How [`freshen_watches`] records a copy's watch on the freshened variable: given the original
/// obligation, its copy and the watched position.
type AttachWatch<'a> = dyn Fn(&mut Solver, &TraitObligation, &Rc<TraitObligation>, u8) + 'a;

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
        attach(solver, &obligation, &copy, pos);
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
    {
        // Phase 1: a copy carrying the original's candidate set, with the output
        // position still pointing at the definition's — enough to be reachable.
        let copy = TraitObligation::new_from(solver, obligation);
        cache.record_copy(obligation, Rc::clone(&copy));
        // A specialization clone turns the binding's own type parameters, the ones
        // one level above the cutoff, into variables; an assumption about one of
        // them no longer describes the copy. The parameters are told apart by identity:
        // a sibling definition's parameters can sit at the same level.
        let mut reset = false;
        if let Some(own) = cache.own_params.clone() {
            reset = copy.reset_for_specialization(&own);
            if reset {
                cache.reset_obligations.push(Rc::clone(&copy));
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
        let _f = crate::ccl::provenance::copy_frame("infer.freshen_obligation_inputs");
        if let Some(proof) = obligation.membership_proof.borrow().clone() {
            let mut key = proof.key.duplicate();
            freshen_expr_type_slots(solver, &mut key, lim, target, cache);
            let facts = proof
                .facts
                .iter()
                .map(|fact| {
                    let mut fact = fact.duplicate();
                    freshen_expr_type_slots(solver, &mut fact, lim, target, cache);
                    fact
                })
                .collect();
            let binders = proof
                .binders
                .iter()
                .map(|(name, ty)| (name.clone(), freshen_above(solver, lim, ty, target, cache)))
                .collect();
            *copy.membership_proof.borrow_mut() = Some(Rc::new(super::smt::MembershipProof {
                key,
                facts,
                binders,
                // Literal recovery reads the definitions' value syntax.
                literals: proof.literals.clone(),
                definitions: proof.definitions.clone(),
                skip_smt: proof.skip_smt,
            }));
        }
        if let Some(operands) = copy.refinement_operands() {
            copy.set_refinement_operands(
                operands
                    .into_iter()
                    .map(|mut expr| {
                        freshen_expr_type_slots(solver, &mut expr, lim, target, cache);
                        expr
                    })
                    .collect(),
            );
        }
        copy
    }
}

/// Clone a refinement predicate and freshen its type slots through `cache`, once per
/// allocation: occurrences that share a predicate before instantiation share its copy after it.
/// The copy depends on the predicate and on the copies `cache` records, and the cache maps each
/// original handle and binder to one copy for the whole freshening, so a second occurrence would
/// rebuild an equal term. Sharing the rebuilt term keeps one node-id set per term
/// (`ccl/design/type-inference.md`, "Generic instantiation shares a predicate's copy").
fn freshen_refinement_predicate(
    solver: &mut Solver,
    lim: Level,
    r: &Refinement,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Refinement {
    // A pure duplication with nothing being rewritten: the scheme's predicate
    // stays where it is and this is a second term with the same shape. A
    // recording that names no node is the shape for that, and each captured copy
    // carries its own origin from the hook, so every freshened node descends
    // from the scheme node it was copied from.
    cache.enter_term_copy(lim, target);
    let key = Rc::as_ptr(&r.predicate);
    if let Some((_, copy)) = cache.predicates.get(&key) {
        return Refinement::born(Rc::clone(copy));
    }
    let _f = crate::ccl::provenance::copy_frame("infer.freshen_predicate");
    let mut pred = (*r.predicate).duplicate();
    freshen_expr_type_slots(solver, &mut pred, lim, target, cache);
    let copy = Rc::new(pred);
    cache
        .predicates
        .insert(key, (Rc::clone(&r.predicate), Rc::clone(&copy)));
    Refinement::born(copy)
}

/// Freshen every type slot reachable from an expression, through one shared
/// [`FreshenCache`], recursing into child terms. Slot coverage is
/// [`TypedExpr::walk_type_slots_mut`]'s — `expr.ty`, the user annotation, each
/// binder's declared type, a `Cast`'s target — rather than enumerated here, so a
/// new type-slot-bearing variant cannot leave a clone with a mix of fresh and
/// original variables. Used to freshen a
/// specialization clone's whole subtree (`infer::solve::specialize_use`)
/// and, via [`freshen_refinement_predicate`], a refinement predicate's slots.
///
/// Refinement predicates carried on those types are freshened by
/// [`freshen_above`] (its `Refinement` arm), so this walk reaches *every* type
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
    expr.walk_type_slots_mut(|ty| *ty = freshen_above(solver, lim, ty, target, cache));
    // The node's own capabilities, a variable the definition's emission minted: the clone's are the
    // use's copy of it, as its types are.
    // A union of its children's, built while one of them was a variable, reads the copies too.
    for slot in [&mut expr.capabilities, &mut expr.own_capabilities] {
        *slot = freshen_capabilities(solver, lim, slot, target, cache);
    }
    // The obligation of the call the node makes: the use's copy of it, as its types hold the
    // use's copies of their variables.
    if let Some(slot) = expr.node.call_obligation_mut()
        && let Some(obligation) = slot.get().cloned()
    {
        *slot = crate::ccl::expr::CallObligation::placed(freshen_obligation(
            solver,
            lim,
            &obligation,
            target,
            cache,
        ));
    }
    expr.walk_children_mut(|c| freshen_expr_type_slots(solver, c, lim, target, cache));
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

/// Structurally pair a use site's resolved instantiation type against the
/// definition's type, seeding `out` with def-name → use-name entries for each
/// *quantified* (level > `lim`) channel-domain name. Pass-1 instantiation
/// minted the use side's names ([`freshen_above`]'s `ChanDom` arm); the
/// specialization clone must reuse *those* names — a rigid name, unlike a
/// variable, cannot be identified with its instantiation through the pin's
/// bounds — so `specialize_use` seeds the clone's [`FreshenCache`] with these
/// pairings before freshening.
///
/// Positions are matched constructor-wise through refinements; a position
/// where the sides disagree structurally (an unexercised placeholder, a
/// collapsed union) is skipped — the clone then mints a fresh name there and
/// any stale consumer name surfaces at the post-channelize strict typecheck
/// rather than silently.
pub fn seed_chan_dom_pairings(
    solver: &mut Solver,
    use_ty: &Type,
    def_ty: &Type,
    lim: Level,
    out: &mut HashMap<crate::ccl::Name, crate::ccl::Name>,
) {
    let mut seen = std::collections::HashSet::new();
    seed_pairings_go(solver, use_ty, def_ty, lim, out, &mut seen);
}

/// A type holding bounds that [`seed_pairings_go`] descends through, once each.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum BoundHolder {
    InferVar(InferVarId),
}

fn seed_pairings_go(
    solver: &mut Solver,
    use_ty: &Type,
    def_ty: &Type,
    lim: Level,
    out: &mut HashMap<crate::ccl::Name, crate::ccl::Name>,
    seen: &mut std::collections::HashSet<BoundHolder>,
) {
    fn peel(ty: &Type) -> &Type {
        match ty {
            Type::Refinement(inner, _) => peel(inner),
            _ => ty,
        }
    }
    // The definition side is unresolved — a slot is often a *variable* whose
    // bounds carry the structure (a lambda definition's type is a var bounded
    // by its `Fun`). Descend through the bounds, once per var (`seen` guards
    // the cyclic bound graph). The use side is resolved; a placeholder var
    // there has no bounds and pairs nothing.
    // A barrier variable resolves to the join of its lower bounds, so those carry its
    // structure on either side; its upper bounds are checks against that join and add no
    // position to pair.
    if let Type::Infer(dv) = peel(def_ty) {
        if seen.insert(BoundHolder::InferVar(dv.uid)) {
            let (lows, ups) = {
                let s = dv.bounds(solver);
                let ups = if dv.is_barrier() {
                    Rc::new(Vec::new())
                } else {
                    Rc::clone(s.upper())
                };
                (Rc::clone(s.lower()), ups)
            };
            for b in lows.iter().chain(ups.iter()) {
                seed_pairings_go(solver, use_ty, &b.ty, lim, out, seen);
            }
        }
        return;
    }
    if let Type::Infer(uv) = peel(use_ty) {
        if seen.insert(BoundHolder::InferVar(uv.uid)) {
            let (lows, ups) = {
                let s = uv.bounds(solver);
                let ups = if uv.is_barrier() {
                    Rc::new(Vec::new())
                } else {
                    Rc::clone(s.upper())
                };
                (Rc::clone(s.lower()), ups)
            };
            for b in lows.iter().chain(ups.iter()) {
                seed_pairings_go(solver, &b.ty, def_ty, lim, out, seen);
            }
        }
        return;
    }
    match (peel(use_ty), peel(def_ty)) {
        (Type::ChanDom(u, _), Type::ChanDom(d, dlvl)) if dlvl.0 > lim && u != d => {
            let prev = out.insert(d.clone(), u.clone());
            debug_assert!(
                prev.is_none_or(|p| p == *u),
                "seed_chan_dom_pairings: definition channel `{d}` paired against two \
                 distinct use-site names"
            );
        }
        (Type::ChanDom(..), Type::ChanDom(..)) => {}
        (
            Type::Fun {
                domain: ud,
                codomain: uc,
                ..
            },
            Type::Fun {
                domain: dd,
                codomain: dc,
                ..
            },
        ) => {
            seed_pairings_go(solver, ud, dd, lim, out, seen);
            seed_pairings_go(solver, uc, dc, lim, out, seen);
        }
        (Type::Tuple(us), Type::Tuple(ds)) => {
            for (u, d) in us.iter().zip(ds) {
                seed_pairings_go(solver, u, d, lim, out, seen);
            }
        }
        (Type::Record(us), Type::Record(ds)) => {
            for ((un, u), (dn, d)) in us.iter().zip(ds) {
                if un == dn {
                    seed_pairings_go(solver, u, d, lim, out, seen);
                }
            }
        }
        // Openness plays no part in *pairing* payloads: this walks two structurally
        // corresponding types and matches arms by tag, which is the same work whether
        // either side commits to further arms.
        (Type::Variant(us, _), Type::Variant(ds, _)) => {
            for ((uk, u), (dk, d)) in us.iter().zip(ds) {
                if uk == dk {
                    seed_pairings_go(solver, u, d, lim, out, seen);
                }
            }
        }
        (Type::History { function: uv, .. }, Type::History { function: dv, .. }) => {
            seed_pairings_go(solver, uv, dv, lim, out, seen)
        }
        _ => {}
    }
}

/// Freshen the payloads of a bound edge's substitution: each captured *term* has the instance's
/// binder names and its type slots renamed through `cache`. Renames and an unkeyed join carry no
/// term, so only [`crate::ccl::subst::Mapping::Discharge`] and keyed
/// [`crate::ccl::subst::Mapping::Join`] entries are touched.
fn freshen_subst_payloads(
    solver: &mut Solver,
    lim: Level,
    subst: &Subst,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Subst {
    let renames = cache.instance_renames(subst.mentioned_names());
    let subst = if renames.is_empty() {
        subst.clone()
    } else {
        subst.rename_binders(&renames, crate::ccl::Ids::Fresh)
    };
    freshen_subst_payload_terms_renaming(solver, lim, &subst, !renames.is_empty(), target, cache)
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
    freshen_subst_payload_terms_renaming(solver, lim, subst, false, target, cache)
}

/// A payload's copy: where `rename` holds, the instance's names for the definition's binders it
/// mentions, and its type slots freshened through `cache`. A payload shared by several
/// substitutions is copied once per freshening and per `rename`, as a predicate is
/// ([`freshen_refinement_predicate`]).
///
/// The names are read off the payload itself: each definition binder the payload mentions takes
/// the one name the freshening gives it ([`FreshenCache::instance_renames`]). So the copy is a
/// function of the payload and `rename`, and one copy serves every substitution that holds the
/// payload. [`freshen_subst_payloads`] renames where the substitution mentions a definition
/// binder, and a substitution mentioning none holds no payload mentioning one, so there the copy
/// with and without renames is the same.
fn freshen_payload(
    solver: &mut Solver,
    lim: Level,
    term: &Rc<TypedExpr>,
    rename: bool,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Rc<TypedExpr> {
    cache.enter_term_copy(lim, target);
    let key = (Rc::as_ptr(term), rename);
    if let Some((_, copy)) = cache.payloads.get(&key) {
        return Rc::clone(copy);
    }
    let mut copy = term.clone_preserving_ids();
    if rename {
        let own = cache.instance_renames(payload_names(term));
        if !own.is_empty() {
            crate::ccl::scope::rename_names_in_term(&mut copy, &own, crate::ccl::Ids::Fresh);
        }
    }
    freshen_expr_type_slots(solver, &mut copy, lim, target, cache);
    let copy = Rc::new(copy);
    cache
        .payloads
        .insert(key, (Rc::clone(term), Rc::clone(&copy)));
    copy
}

/// The names a payload mentions, as `Subst::mentioned_names` reads a payload: what it reads free
/// and what it binds.
fn payload_names(term: &TypedExpr) -> std::collections::BTreeSet<crate::ccl::Name> {
    let mut out = crate::ccl::free_names::names(term, crate::ccl::free_names::EVERY_READ);
    out.extend(crate::ccl::scope::bound_names(term));
    out
}

fn freshen_subst_payload_terms_renaming(
    solver: &mut Solver,
    lim: Level,
    subst: &Subst,
    rename: bool,
    target: FreshenLevel,
    cache: &mut FreshenCache,
) -> Subst {
    let mut subst = subst.clone();
    subst.map_payload_terms(&mut |t| freshen_payload(solver, lim, t, rename, target, cache));
    // The witness half comes across too: its binders and the kinds it eliminates are this
    // instantiation's, and a discharge's type is freshened as any other type the bound carries.
    // Each kind an elimination names is freshened first, which also puts its binders' renames
    // in the cache: one the walk has not reached yet would otherwise stay the original's, so a
    // bound reading the copy's binders through `Onto(κ)` would read them in a scope that never
    // binds them.
    let kinds: Vec<_> = subst.eliminated_kinds().cloned().collect();
    for kind in &kinds {
        freshen_handle(solver, lim, kind, target, cache);
    }
    let renames = cache.witnesses.clone();
    let kinds: HashMap<FunKindVarId, Rc<FunKindVar>> = subst
        .eliminated_kinds()
        .filter_map(|k| Some((k.uid, cache.copy_of(k)?)))
        .collect();
    subst.map_witness_half(
        |w| renames.get(w).copied().unwrap_or(*w),
        |k| kinds.get(&k.uid).cloned().unwrap_or_else(|| Rc::clone(k)),
        |t| freshen_above(solver, lim, t, target, cache),
    )
}

#[cfg(test)]
mod tests {
    use super::super::type_level;
    use super::*;
    use crate::ccl::ty::{FunKind, FunKindVar, KindPin};
    use crate::ccl::{BaseType, InferVar};

    /// A payload's copy is a function of the payload and of whether the instance's names apply:
    /// the renamed copy reads the instance's name of each definition binder the payload
    /// mentions, the plain copy reads the original, and each is made once per freshening.
    #[test]
    fn a_payload_is_copied_once_per_freshening_and_renaming() {
        let solver = &mut Solver::new();
        let x = crate::ccl::Name::fresh("x");
        let payload = Rc::new(TypedExpr::var(x.clone()));
        let mut cache = FreshenCache {
            definition_site: Some(Telescope::empty()),
            ..FreshenCache::new()
        };
        let at = FreshenLevel::At(1);
        let plain = freshen_payload(solver, 0, &payload, false, at, &mut cache);
        let renamed = freshen_payload(solver, 0, &payload, true, at, &mut cache);
        let instance = cache.binder_name(&x);
        assert_ne!(instance, x);
        assert!(matches!(&plain.node, crate::ccl::TypedExprNode::Var(n) if *n == x));
        assert!(matches!(&renamed.node, crate::ccl::TypedExprNode::Var(n) if *n == instance));
        assert!(Rc::ptr_eq(
            &plain,
            &freshen_payload(solver, 0, &payload, false, at, &mut cache)
        ));
        assert!(Rc::ptr_eq(
            &renamed,
            &freshen_payload(solver, 0, &payload, true, at, &mut cache)
        ));
    }

    /// A cache's term copies are made at one level bound and one target, so a second of either
    /// is refused rather than answered with a copy made for the first.
    #[test]
    #[should_panic(expected = "one freshening copies its terms at one level bound and one target")]
    fn a_freshening_copies_its_terms_at_one_level() {
        let solver = &mut Solver::new();
        let payload = Rc::new(TypedExpr::var(crate::ccl::Name::fresh("x")));
        let mut cache = FreshenCache::new();
        freshen_payload(solver, 0, &payload, false, FreshenLevel::At(1), &mut cache);
        freshen_payload(solver, 0, &payload, false, FreshenLevel::At(2), &mut cache);
    }

    #[test]
    fn freshening_reference_footprints_shares_the_address_type() {
        use crate::ccl::capabilities::{Capability, Effect, LocatedCapability, Requirement};
        use crate::ccl::place::Footprint;
        let solver = &mut Solver::new();
        let addresses = Type::Infer(InferVar::fresh(solver, 5));
        let region = Footprint::reference(addresses.clone(), None);
        let caps = CapabilityVar::fresh(solver, 5, &Telescope::empty());
        for item in [
            Capability::Requires(Requirement::read_cell_region(region.clone())),
            Capability::Causes(Effect::WriteCell(region)),
        ] {
            caps.record(
                solver,
                LocatedCapability {
                    item,
                    at: None,
                    entered: None,
                },
            );
        }
        let mut cache = FreshenCache::new();
        let fresh = freshen_above(solver, 0, &addresses, FreshenLevel::At(1), &mut cache);
        assert_ne!(fresh, addresses);
        let copy = freshen_handle(solver, 0, &caps, FreshenLevel::At(1), &mut cache);
        let region = Footprint::reference(fresh.clone(), None);
        let set = copy.resolved_set(solver);
        assert_eq!(
            set.requires,
            [Requirement::read_cell_region(region.clone())].into()
        );
        assert_eq!(set.causes, [Effect::WriteCell(region)].into());
        let concrete = crate::ccl::place::address_type(
            &crate::ccl::Label::new("site"),
            Type::Base(BaseType::Unit),
        );
        crate::ccl::infer::solver::constrain_subtype(
            solver,
            &concrete,
            &fresh,
            &mut crate::ccl::infer::solver::ConstrainCache::new(),
        )
        .unwrap();
        let resolved = copy.resolved_set(solver).with_types_resolved(solver);
        let expected = Footprint::reference(concrete, None);
        assert_eq!(
            resolved.requires,
            [Requirement::read_cell_region(expected.clone())].into()
        );
        assert_eq!(resolved.causes, [Effect::WriteCell(expected)].into());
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
                entered: None,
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
        use crate::ccl::capabilities::{Effect, Filter, LocatedCapability};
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
            entered: None,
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
    fn an_instance_suspends_shared_variables_in_held_terms() {
        let solver = &mut Solver::new();
        let x = crate::ccl::Name::raw("x");
        let y = crate::ccl::Name::raw("y");
        let telescope = Telescope::empty().extended(x.clone());
        let v = InferVar::fresh_in(solver, 0, &telescope);
        let term = Rc::new(TypedExpr::var(x.clone()).with_ty(Type::Infer(Rc::clone(&v))));
        let ty = Type::WitnessProjection(crate::ccl::ty::WitnessProjection::new(term, 0));
        let renamed = instance_type(solver, &ty, &[(x.clone(), y.clone())].into_iter().collect());
        let Type::WitnessProjection(p) = renamed else {
            panic!("expected a projection")
        };
        let Type::Infer(held) = &p.term.ty else {
            panic!("expected a suspended variable")
        };
        assert!(!Rc::ptr_eq(held, &v));
        assert!(held.telescope.contains(&y));
        assert!(!held.telescope.contains(&x));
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
            definition_site: Some(definition.clone()),
            use_telescope: Some(Telescope::empty().extended(use_binder.clone())),
            ..FreshenCache::new()
        };
        let copied = cache.copied_telescope(&original);
        assert!(copied.contains(&captured));
        assert!(!cache.binders.contains_key(&captured));
        assert!(copied.contains(&use_binder));
        assert!(!copied.contains(&local));
        assert!(copied.contains(&cache.binders[&local]));
        let mut second = FreshenCache {
            definition_site: Some(definition),
            use_telescope: Some(Telescope::empty()),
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
        use crate::ccl::capabilities::{Effect, Every, Filter, Raised, Requirement};
        let solver = &mut Solver::new();
        let place = Name::fresh("place");
        let ty = Type::Infer(InferVar::fresh(solver, 1));
        let mut cache = FreshenCache {
            definition_site: Some(Telescope::empty()),
            ..FreshenCache::new()
        };
        let copied = freshen_filter(
            solver,
            0,
            Filter {
                discharges: [Requirement::read(place.clone())].into_iter().collect(),
                stated: [Capability::Causes(Effect::Raise(Raised::at(
                    crate::ccl::provenance::NodeId::fresh(),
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

    /// A quantified variable reachable *only* through a refinement predicate must
    /// still be freshened.
    ///
    /// The shape is the one a comprehension produces: a `Fun` whose every
    /// structural position is concrete (`[0,2] ⇒ Int`), carrying a refinement whose
    /// base is also concrete — so `type_level` reports 0 for the whole thing — while
    /// the predicate holds a level-5 variable. Short-circuiting on `type_level`
    /// returns the type verbatim and the clone keeps pointing at the definition's
    /// live variable, which shows up downstream as a *duplicate* specialization:
    /// the clone reaches one generalized `let` through both the freshened variable
    /// and the original.
    ///
    /// Guarding a top-level `Refinement` is not enough — one level of nesting is
    /// what the real shape has, and what this pins.
    #[test]
    fn a_variable_reachable_only_through_a_predicate_is_freshened() {
        let solver = &mut Solver::new();
        let quantified = InferVar::fresh(solver, 5);
        // A predicate term whose *type slot* holds the quantified variable.
        let predicate = Rc::new(
            TypedExpr::lit(crate::ccl::Lit::Bool(true))
                .with_ty(Type::Infer(Rc::clone(&quantified))),
        );
        let refined_domain = Type::refined_one(
            Type::UIntRange(3), // concrete base: hides the predicate's level
            Refinement::sharing(&predicate),
        );
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(refined_domain),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: Capabilities::none(),
        };
        assert_eq!(
            type_level(solver, &ty),
            0,
            "precondition: `type_level` cannot see the predicate's variable"
        );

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
            v.incoming(solver).iter().map(|(s, _)| s.uid).collect()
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
        assert!(cache.pending_installation.is_empty());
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
    use crate::ccl::{BaseType, Expr, InferVar, Name};

    #[test]
    fn the_copy_audit_enters_every_held_term() {
        let solver = &mut Solver::new();
        let variable = super::super::fresh_var(solver, 1);
        let held = Rc::new(Expr::var("condition").with_ty(variable));
        let roots = [
            Type::refined_one(
                Type::Base(BaseType::Int),
                Refinement::born(Rc::clone(&held)),
            ),
            Type::FamilyApp(crate::ccl::ty::FamilyApp::new(
                crate::ccl::TypeParam::declared_family("V", 1),
                vec![Rc::clone(&held)],
            )),
            Type::WitnessProjection(crate::ccl::ty::WitnessProjection::new(held, 0)),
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
