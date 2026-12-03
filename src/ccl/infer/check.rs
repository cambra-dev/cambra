// ---------------------------------------------------------------------------
// Check pass: post-inference structural re-validation
// ---------------------------------------------------------------------------

use crate::ccl::ccl_utils::{TermMemo, strip_refinements_in};
use crate::ccl::expr::CallObligation;
use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::smt::ScopeEnv;
use crate::ccl::infer::solver::{
    ConstrainCache, Derivation, PolyScheme,
    constrain::admits_in_context,
    constrain_subtype_under_in, constrain_subtype_under_lets_in, fresh_var, prim,
    traits::{product_components, product_fields},
};
use crate::ccl::infer::{InferError, LocatedInferError};
use crate::ccl::infer_var::{Telescope, TelescopeWalk};
use crate::ccl::provenance;
use crate::ccl::provenance::NodeId;
use crate::ccl::symbolic::symbolic;

use crate::ccl::{
    BaseType, BindingTransparency, Builtin, Expr, FieldKey, Level, Name, Type, TypedBinding,
    TypedExpr, TypedExprNode,
};

use super::emit::{
    emit_aggregate, emit_apply, emit_begin, emit_binop, emit_case, emit_cast, emit_compose,
    emit_copair, emit_disjoint_join, emit_expr_stmt, emit_for, emit_lambda, emit_let, emit_letrec,
    emit_list, emit_mut_decl, emit_nominal_ctor, emit_proj, emit_record, emit_transact, emit_tuple,
    emit_unary, emit_variant_ctor, paths_are_canonical, projected_source_type,
};
use super::schemes::OperatorSchemes;
use super::typing::{LetScheme, Typing};
use super::{lit_base, map_constrain_err};
use crate::ccl::Duplicate;
use crate::ccl::infer::solver::traits::{
    Assoc, InstanceHead, InstanceTable, StdTrait, Trait, compares_by_value, offered_head,
};
use crate::util::ScopeStack;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// Post-inference structural type-check state.
///
/// Runs the *same* per-node rules as inference (the `emit_*` family) over a
/// tree whose `Type`s are already resolved, verifying that each node's typing
/// rule still holds. Where Emit ([`InferCtx`](super::context::InferCtx))
/// mints fresh vars and fails fast, Check reads the recorded `Type`s and
/// *accumulates* every error:
/// [`Typing::require_sub`] records a mismatch and returns `Ok` (so a rule never
/// short-circuits), and [`Typing::subexpr`] recurses to collect a child's
/// errors then hands back the child's *recorded* type. Eliminators
/// *destructure* the resolved function/product directly ([`Typing::as_function`])
/// rather than constraining throwaway vars, so Check compares concrete types
/// and stays cheap.
///
/// Refinement handling: Check is refinement-*aware* — it constrains the real
/// (un-stripped) types via [`Typing::require_sub`], so the lattice's
/// restriction-refinement subsetting (`unrefined ⊀ refined`) is enforced. Every edge it
/// draws carries [`CheckCtx::scopes`], so a deficit between two predicates that state
/// one restriction differently is decided by entailment rather than by structural
/// matching. The check runs both after inference and after join planning (`context.rs`).
///
/// There is no cast escape in the adjacency rule: a producer must already
/// carry the refinement its consumer demands. Join planning makes this hold by
/// surfacing each iterated/join-satisfying extent on the *producing* morphism
/// (`planning`'s `refine_extent` / iteration-source `set_extent`),
/// so a `… ≫ (id ≫ cast({D | r} ⇒ V))` chain composes because the upstream
/// genuinely supplies `{D | r}`. Because planning re-mints a fresh refinement
/// `Rc` at every marker, the producer's `{D | r}` and the consumer's contract
/// rarely share an `Rc`; [`crate::ccl::infer::solver`]'s subset check matches them
/// by *structural predicate equality* (not just `Rc` identity) so the re-minted
/// refinements still chain.
pub(super) struct CheckCtx {
    /// The check's solver: Check draws edges between the recorded types, which can mint
    /// variables of their own.
    solver: Solver,
    /// The types of the registered data sources, where the caller states them. A projected
    /// source's recorded type is verified against its registered one; without a registry the
    /// recorded type is trusted, as every other leaf's is.
    sources: Option<HashMap<String, Type>>,
    root_cells: HashSet<Name>,
    schemes: OperatorSchemes,
    level: Level,
    /// Accumulated errors, each blamed on the node whose rule raised it. Check
    /// blames per error rather than through a single cursor because it never
    /// short-circuits — the same discipline the coalesce walk uses, and the
    /// reason [`Typing::raise`] attributes at the raise site.
    errors: Vec<LocatedInferError>,
    pred_memo: TermMemo,
    /// **Γ — what the witnesses in scope range over** at the current position
    /// (`src/ccl/design/type-inference.md`, "The witness context").
    ///
    /// A reference is a name, so an edge this walk draws is judged under the binders of the
    /// functions enclosing it. Extended where the walk enters a Σ-typed function's body,
    /// which is the only construct that binds one.
    witness_ctx: crate::ccl::ty::WitnessContext,
    /// The node whose rule is running, maintained by [`check_node`] exactly as
    /// `emit_node` maintains Emit's. Seeded with the tree's root at
    /// construction, so a rule always has a node to blame.
    current_node: NodeId,
    /// The binders in lexical scope at the current position. Check resolves
    /// no names through it — recorded types are trusted — but the variables
    /// it mints sit at lexical positions like Emit's, so they carry the live
    /// telescope and the record-time closure observation stays meaningful in
    /// both modes.
    telescope: Telescope,
    /// **Γ — the type each name in lexical scope is bound at**, built from the
    /// tree as the walk enters each binder and read by one rule: the refinement
    /// deficit's semantic fallback, which decides `Γ ⊢ ⋀S₁ ⇒ ⋀S₂` against what Γ
    /// says about the free names the two sides' predicates read
    /// (`src/ccl/design/type-inference.md`, "The scope a query runs in").
    ///
    /// A binder is bound at the type its own rule hands [`Typing::scoped`] —
    /// what emission bound it at, resolved. That is a fact about every value
    /// reaching the binder, which is what makes it an assumption: the binding
    /// site is held to it by the edge its own rule draws (a `let`'s definiens
    /// against the binder, an application's argument against the domain).
    ///
    /// Not the same environment as name *resolution*, which Check still does
    /// not do — a `Var` node's recorded type is trusted, and a name this scope
    /// does not bind is a query with one fewer assumption rather than an error.
    scopes: ScopeStack<Name, Type>,
    /// What each [opaque](crate::ccl::BindingTransparency::Opaque) binder was
    /// bound at, kept past the binder's scope, exactly as
    /// [`InferCtx`](super::context::InferCtx) keeps it: a type lifted past such a
    /// binder keeps the name ([`Typing::close_let_type`]), so a query about that
    /// type outside the scope needs the binder's own refinements to decide it.
    /// Entries accumulate and are never removed — a uniquified name denotes one
    /// binding, so the fact it records stays true.
    opaque_binders: HashMap<Name, Type>,
    /// The facts in scope at the current position ([`Typing::assuming`]).
    facts: Vec<Expr>,
    /// The refinement predicates already typed by [`check_slot_predicates`], by address. A
    /// predicate shared across type slots is one term and is typed once.
    checked_predicates: HashSet<crate::ccl::ty::PredicateId>,
    /// The opened copies [`check_slot_predicates`] walked, kept alive for the rest of the
    /// check: `checked_predicates` keys by address, and a copy freed mid-walk lends its
    /// address to a later predicate, which would then be skipped as already checked.
    opened_types: Vec<Type>,
    /// The `let`s around the position being checked, outermost first: the held ones
    /// ([`crate::ccl::ty::TypeLet`]) around a type position [`check_slot_predicates`] checks,
    /// and the tree's transparent ones in scope. A type there can read a binder where one a
    /// rule derives has the definition discharged, so [`Self::require_sub`] draws its edge
    /// under these `let`s.
    scope_lets: Vec<crate::ccl::ty::TypeLet>,
    /// The names some type slot in the checked tree reads. A comparison meets a transparent
    /// binder's read only where it is one of these, so only these are recorded in
    /// [`Self::scope_lets`].
    type_read_names: std::collections::HashSet<Name>,
    /// The scratch lambdas [`check_slot_predicates`] checked, kept alive for the rest of the
    /// check for the reason `opened_types` is: renaming a predicate's element rebuilds the
    /// nested predicates that read it, and `checked_predicates` holds their addresses.
    scratch_lambdas: Vec<Expr>,
    /// The program's instances, which say what a nominal type's comparisons are.
    instances: Rc<InstanceTable>,
    /// The generalized parameters a chain left generic ([`Typing::open_generic`]), which a chain's
    /// type is quantified over where it reads them. Parameters are unique, so the list only
    /// grows.
    opened_params: Vec<crate::ccl::ty::PolyParam>,
    /// Which refinements every edge this check draws compares.
    mode: CheckMode,
}

/// Which refinements a check compares, chosen by the phase whose output it checks.
///
/// [`crate::ccl::erase_refinements`] keeps refinements on data function domains only, so from
/// that phase on a node's recorded type no longer carries the refinement its rule derives.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CheckMode {
    /// Every refinement, under [`Derivation::PostPass`]: the tree's types carry every
    /// refinement their rules derive.
    Full,
    /// Refinements only between the domains of two data functions, under
    /// [`Derivation::RefinementBlind`]: the tree is past refinement erasure.
    RefinementBlind,
}

impl CheckMode {
    fn derivation(self) -> Derivation {
        match self {
            CheckMode::Full => Derivation::PostPass,
            CheckMode::RefinementBlind => Derivation::RefinementBlind,
        }
    }
}

/// The environment a Check query runs in: the lexical scope at the query, plus
/// every opaque binder recorded so far.
///
/// Built per query from [`CheckCtx`]'s two fields so the borrow stays disjoint from
/// the errors the same rule pushes, mirroring emission's `SolverScope`.
struct CheckScope<'a> {
    scopes: &'a ScopeStack<Name, Type>,
    opaque_binders: &'a HashMap<Name, Type>,
    facts: &'a [Expr],
}

impl ScopeEnv for CheckScope<'_> {
    fn binder_type(&self, _solver: &mut Solver, name: &Name) -> Option<Type> {
        self.scopes
            .lookup(name)
            .or_else(|| self.opaque_binders.get(name))
            .cloned()
    }
    fn facts(&self) -> Vec<Expr> {
        self.facts.iter().map(Expr::clone_preserving_ids).collect()
    }
    fn is_skip_smt(&self) -> bool {
        false
    }
}

impl CheckCtx {
    /// The `let` exits of the `let`s around the position ([`CheckCtx::scope_lets`]) that `sub` or
    /// `sup` reads, directly or through another's definition, composed outermost first as
    /// constrain composes the exit of a type `let` around a side: the morphism both sides of an
    /// edge drawn here are read under. The identity where neither reads one.
    fn scope_exits(&mut self, sub: &Type, sup: &Type) -> crate::ccl::subst::Subst {
        use crate::ccl::subst::Subst;
        if self.scope_lets.is_empty() {
            return Subst::id();
        }
        let lets: Vec<&crate::ccl::ty::TypeLet> = self.scope_lets.iter().collect();
        let mut reads = crate::ccl::subst::type_free_vars(sub);
        reads.extend(crate::ccl::subst::type_free_vars(sup));
        let read = crate::ccl::ty::TypeLet::read_by(&lets, reads);
        lets.iter()
            .zip(read)
            .filter(|(_, read)| *read)
            .fold(Subst::id(), |outer, (l, _)| {
                let exit = Subst::let_exit(l.name.clone(), Rc::clone(&l.definition));
                Subst::then(&mut self.solver, &exit, &outer)
            })
    }

    fn new(
        mut solver: Solver,
        root: NodeId,
        instances: Rc<InstanceTable>,
        mode: CheckMode,
    ) -> Self {
        // Level 0 matches inference (Stage 1 holds the level at 0) and the
        // scheme quantification level, so instantiated schemes mint vars at
        // the same level Check's `fresh` does.
        let schemes = OperatorSchemes::new(&mut solver);
        Self {
            solver,
            sources: None,
            root_cells: HashSet::new(),
            schemes,
            level: 0,
            errors: Vec::new(),
            pred_memo: Default::default(),
            witness_ctx: Default::default(),
            current_node: root,
            telescope: Telescope::empty(),
            scopes: ScopeStack::default(),
            opaque_binders: HashMap::new(),
            facts: Vec::new(),
            checked_predicates: Default::default(),
            opened_types: Vec::new(),
            scope_lets: Vec::new(),
            type_read_names: Default::default(),
            scratch_lambdas: Vec::new(),
            instances,
            opened_params: Vec::new(),
            mode,
        }
    }

    /// The constraint cache every Check edge draws against, with both sides' Γ seeded
    /// from the walk's witness context.
    ///
    /// Check re-derives at a pass boundary, reconciling types two passes spelled in
    /// different forms, so the derivation is the one the check's [`CheckMode`] names.
    fn cache(&self) -> ConstrainCache {
        let mut cache = ConstrainCache::for_derivation(self.mode.derivation());
        cache.seed_context(&self.witness_ctx);
        let origin = Some(crate::ccl::infer_var::Origin::Node(self.current_node));
        cache.at(origin, origin);
        cache
    }

    /// [`Typing::require_trait`], deciding at once on concrete types.
    fn require_trait_now(
        &mut self,
        trait_: Trait,
        // Check mints no obligation, so nothing records the node; a product's components are
        // required under the same one.
        _operator_node_id: NodeId,
        operand_types: &[&Type],
        assoc: Option<Assoc>,
        at: &dyn Fn() -> String,
    ) -> Result<Option<Type>, LocatedInferError> {
        // A declared trait is required only by a trait function's call and by a `requires`
        // clause, and inference replaces the one and monomorphizes the other away.
        if !trait_.is_compiler() {
            unreachable!(
                "the declared trait `{}` is required after inference",
                trait_.name()
            )
        }
        // A nominal type compares by value where the program declares the instance.
        if trait_.is_structural()
            && let [one, other] = operand_types
            && let Type::Nominal(..) = strip_refinements_in(&mut self.solver, one)
        {
            let one_base = strip_refinements_in(&mut self.solver, one);
            let other_base = strip_refinements_in(&mut self.solver, other);
            // Inference compares at the common nominal instance. Covariant arguments
            // can carry different subtypes at the two operands.
            let common = if one_base == other_base {
                Some(one_base)
            } else if !crate::ccl::subst::type_contains_infer(&one_base)
                && !crate::ccl::subst::type_contains_infer(&other_base)
            {
                super::join_resolved_types([&one_base, &other_base]).ok()
            } else {
                None
            };
            if common.is_some_and(|ty| {
                compares_by_value(&mut self.solver, &trait_, &ty, &[], &self.instances)
            }) {
                return Ok(None);
            }
            let located = self.raise(InferError::NoTraitInstance {
                trait_: trait_.to_string(),
                position: 0,
                found: Box::new((*one).clone()),
                accepted: Vec::new(),
                at: at(),
            });
            self.errors.push(located);
            return Ok(assoc.map(|_| fresh_var(&mut self.solver, self.level)));
        }
        // No obligation is created here: types are already concrete, so there is nothing
        // to discharge incrementally.
        //
        // What this rule is *for* is supplying the node's type so the reconcile below
        // has something to compare against — the common path, taken 3,812 times across
        // the pipeline suite.
        //
        // The rejection branch is not a user-error backstop. Catching user type errors
        // is entirely inference's job; Check exists to catch **compiler bugs that
        // corrupt types**, which is why a Check error that is not `UnresolvedInfer`
        // panics at the wall rather than being reported. So this firing means
        // inference has a hole or a later pass rewrote the tree into something
        // ill-typed — and it reuses `NoTraitInstance` for the same reason
        // [`Typing::require_sub`] reuses `TypeMismatch` here: the error vocabulary
        // describes the inconsistency, the wall supplies the interpretation. Measured
        // across the suite: it never fires.
        let heads: Option<Vec<InstanceHead>> =
            operand_types.iter().map(|t| offered_head(t)).collect();
        let Some(heads) = heads else {
            if trait_.admits_variant()
                && let [a, b] = operand_types
                && let Some(pairs) = crate::ccl::infer::solver::traits::variant_payload_pairs(a, b)
            {
                for pair in pairs {
                    self.require_trait(trait_.clone(), _operator_node_id, &pair, None, at)?;
                }
                return Ok(assoc.map(|_| self.fresh()));
            }
            // **A product is determined, so it is not residue.** A structural trait is
            // answered componentwise, so the operands' components pair and each pair has to
            // answer the trait in turn. Checked here rather than excused: this rule is what
            // catches a later pass rewriting the tree into something ill-typed, and a
            // product is the shape inference answers structurally rather than through the
            // candidate set (`traits::narrow_product`), so nothing else downstream would.
            if operand_types.iter().all(|t| {
                let t = strip_refinements_in(&mut self.solver, t);
                matches!(t, Type::Tuple(_) | Type::Record(_)) && trait_.admits_product(&t)
            }) {
                let shapes: Vec<Vec<FieldKey>> = operand_types
                    .iter()
                    .map(|t| product_fields(&strip_refinements_in(&mut self.solver, t)))
                    .collect();
                let components: Vec<Vec<Type>> = operand_types
                    .iter()
                    .map(|t| product_components(&strip_refinements_in(&mut self.solver, t)))
                    .collect();
                // The narrowest operand is the product the comparison reads: products are
                // width-subtyped, so an operand wider than the position's type carries
                // fields that are not part of the value there, and `compare_records` reads
                // the same intersection at run time. Two shapes that are not nested pair
                // nothing — a tuple and a record share no field at all — so without this
                // the loop below would run zero times and answer `Ok` for a comparison
                // inference refuses (`traits::narrow_product`). Inference settles one shape
                // here; the shapes differ only after inlining drops a narrowing annotation
                // (the vault issue `type-checker-inlining-drops-a-narrowing-annotation`).
                let narrowest = shapes
                    .iter()
                    .enumerate()
                    .min_by_key(|(_, s)| s.len())
                    .map(|(i, _)| i)
                    .expect("a trait has at least one operand");
                if let Some(position) = shapes
                    .iter()
                    .position(|s| !shapes[narrowest].iter().all(|f| s.contains(f)))
                {
                    let located = self.raise(InferError::NoTraitInstance {
                        trait_: trait_.to_string(),
                        position: position as u8,
                        found: Box::new((*operand_types[position]).clone()),
                        accepted: vec![(*operand_types[narrowest]).clone()],
                        at: at(),
                    });
                    self.errors.push(located);
                    return Ok(assoc.map(|_| fresh_var(&mut self.solver, self.level)));
                }
                for field in &shapes[narrowest] {
                    let at_field: Vec<&Type> = shapes
                        .iter()
                        .zip(&components)
                        .map(|(s, c)| {
                            let at = s.iter().position(|g| g == field).expect("nested shapes");
                            &c[at]
                        })
                        .collect();
                    self.require_trait_now(trait_.clone(), _operator_node_id, &at_field, None, at)?;
                }
                return Ok(assoc.map(|_| self.fresh()));
            }
            // Pre-channelize residue (a `Feed` place type, an un-eliminated `Mut`, a
            // still-`Infer` position under `Strictness::PreChannelize`) is not something
            // this rule can judge — the strictness wall decides whether a residual
            // type is tolerable at this point in the pipeline.
            return Ok(assoc.map(|_| self.fresh()));
        };
        let instances = self.instances.instances(&trait_);
        let matched = instances.iter().find(|i| i.heads() == heads.as_slice());
        match matched {
            Some(matched) => Ok(assoc.map(|name| {
                matched
                    .assoc_ty(&name)
                    .unwrap_or_else(|| fresh_var(&mut self.solver, self.level))
            })),
            None => {
                // Blame the last position: with the earlier ones fixed, it is the one
                // whose type ruled the instance out.
                let position = heads.len().saturating_sub(1);
                let accepted: Vec<Type> = instances
                    .iter()
                    .filter(|i| {
                        i.heads().len() == heads.len() && i.heads()[..position] == heads[..position]
                    })
                    .filter_map(|i| i.heads().get(position).map(InstanceHead::as_type))
                    .collect();
                let located = self.raise(InferError::NoTraitInstance {
                    trait_: trait_.to_string(),
                    position: position as u8,
                    found: Box::new(heads[position].as_type()),
                    accepted,
                    at: at(),
                });
                self.errors.push(located);
                Ok(assoc.map(|_| fresh_var(&mut self.solver, self.level)))
            }
        }
    }
}

impl TelescopeWalk for CheckCtx {
    fn telescope_mut(&mut self) -> &mut Telescope {
        &mut self.telescope
    }
}

/// `ty` with each written clause stating nothing: Check reads no capabilities off an annotation.
fn without_written_clauses(ty: &mut Type) {
    if let Type::Fun { capabilities, .. } = ty
        && matches!(
            capabilities.repr(),
            crate::ccl::capabilities::Repr::Written(_)
        )
    {
        *capabilities = crate::ccl::capabilities::Capabilities::none();
    }
    ty.walk_children_mut(without_written_clauses);
}

impl Typing for CheckCtx {
    fn std_trait(&self, named: StdTrait) -> Trait {
        self.instances.std_trait(named)
    }

    fn reads_argument_lists(&self) -> bool {
        false
    }

    fn solver(&mut self) -> &mut Solver {
        &mut self.solver
    }

    fn pred_memo(&self) -> TermMemo {
        self.pred_memo.clone()
    }

    fn current_node(&self) -> NodeId {
        self.current_node
    }

    fn recover(
        &mut self,
        error: LocatedInferError,
        _reads_before: usize,
    ) -> Result<(), LocatedInferError> {
        Err(error)
    }

    fn stand_in(&mut self) {
        crate::unexpected_error_node!()
    }

    fn poisoned_reads(&self) -> usize {
        0
    }

    fn binds(&self, _: &Name) -> bool {
        false
    }

    fn is_root_cell(&self, name: &Name) -> bool {
        self.root_cells.contains(name)
    }

    fn binds_place(&self, _: &Name) -> bool {
        false
    }

    fn recoveries(&self) -> usize {
        0
    }

    fn subexpr(&mut self, child: &mut Expr) -> Result<Type, LocatedInferError> {
        // Recurse to collect the child's own errors, then hand back its
        // *recorded* type (not the rule-derived, throwaway-laden one) so the
        // parent rule reasons about what was actually inferred. `check_node`
        // never returns `Err` in Check mode (errors accumulate in `self`).
        check_node(child, self)?;
        Ok(child.ty.clone())
    }

    fn fresh(&mut self) -> Type {
        Type::Infer(crate::ccl::InferVar::fresh_in(
            &mut self.solver,
            self.level,
            &self.telescope,
        ))
    }

    fn instantiate(&mut self, scheme: &PolyScheme) -> Type {
        // `Typing::instantiate` is the operator-scheme path: the template's
        // variables stand nowhere, so the instantiation takes this position's
        // telescope. (A let-generalized binding instantiates directly via
        // `PolyScheme::instantiate` and keeps its definition-site telescopes.)
        scheme.instantiate_in(&mut self.solver, self.level, &self.telescope)
    }

    /// A fully-typed tree's kinds are the run's that typed it, so normalization is the
    /// identity, as [`Self::normalize`] is.
    fn normalize_fun_kind(
        &mut self,
        fun_kind: &crate::ccl::ty::FunKind,
    ) -> crate::ccl::ty::FunKind {
        fun_kind.clone()
    }

    fn normalize(&mut self, ann: &Type) -> Type {
        // A fully-typed tree carries no `Hole`s, so normalization is the
        // identity; refinements are kept (as everywhere else). Check reads no capabilities, so
        // an annotation's written clauses state none here.
        let mut ann = ann.clone();
        without_written_clauses(&mut ann);
        ann
    }

    fn require_trait_refined(
        &mut self,
        trait_: Trait,
        operator_node_id: NodeId,
        operand_types: &[&Type],
        operand_exprs: &[&Expr],
        assoc: Assoc,
        refinement: crate::ccl::RefinementTemplate,
        at: &dyn Fn() -> String,
    ) -> Result<(Type, CallObligation), LocatedInferError> {
        let base = self
            .require_trait_now(trait_, operator_node_id, operand_types, Some(assoc), at)?
            .expect("an operator asking for an association gets its position back");
        // A position the rows did not settle is the residue the walls judge, unrefined.
        if matches!(base, Type::Infer(_)) {
            return Ok((base, CallObligation::default()));
        }
        let _f = provenance::enter(
            operator_node_id,
            "check.require_trait",
            provenance::Nature::Machinery,
        );
        let args: Vec<TypedExpr> = operand_exprs.iter().map(|e| (*e).duplicate()).collect();
        let ty = refinement.refine(&mut self.solver, base, &args);
        Ok((ty, CallObligation::default()))
    }

    fn require_trait(
        &mut self,
        trait_: Trait,
        operator_node_id: NodeId,
        operand_types: &[&Type],
        assoc: Option<Assoc>,
        at: &dyn Fn() -> String,
    ) -> Result<(Option<Type>, CallObligation), LocatedInferError> {
        self.require_trait_now(trait_, operator_node_id, operand_types, assoc, at)
            .map(|ty| (ty, CallObligation::default()))
    }

    fn refinement_domain(&self, base: &Type) -> Type {
        // No `Poly` survives inference, so a checked tree holds no declared parameter.
        base.clone()
    }

    fn type_annotation_predicates(&mut self, _ty: &mut Type) -> Result<(), LocatedInferError> {
        // Check trusts already-resolved refinement predicates; re-emitting would
        // duplicate work and mistype planning's *function* predicates (`D ⇒ Bool`)
        // as bare `__elem`-Bool ones. See the trait method's doc.
        Ok(())
    }

    fn require_sub(
        &mut self,
        sub: &Type,
        sup: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        // Delegate to the solver's `constrain_subtype_in` — the single source of
        // truth for width/variance and (since refinements ride the lattice as
        // restriction refinements) refinement subsetting. A failure is recorded (not
        // propagated) so the walk continues and reports every error.
        //
        // **In the scope the edge is drawn in**, so a refinement deficit reaches the
        // deficit rule's semantic fallback with the program's own binders as
        // assumptions. A write of `{Int | __elem == __read + 1}` to a variable declared
        // `{Int | __elem >= 0}` is the shape that needs it: the two predicates match
        // nowhere structurally, and the entailment holds given the type `__read` is
        // bound at.
        //
        // **Under the `let`s around the position**: a side reading a `let`'s binder and one with
        // its definition discharged are one type there ([`CheckCtx::scope_exits`]).
        let lets = self.scope_exits(sub, sup);
        let edge = |ctx: &mut Self, sub: &Type, sup: &Type| {
            let (sub, sup) = crate::ccl::generalize::align(sub, sup);
            let mut cache = ctx.cache();
            constrain_subtype_under_lets_in(
                &mut ctx.solver,
                &sub,
                &sup,
                &lets,
                &mut cache,
                &CheckScope {
                    scopes: &ctx.scopes,
                    opaque_binders: &ctx.opaque_binders,
                    facts: &ctx.facts,
                },
            )
        };
        if let Err(e) = edge(self, sub, sup) {
            let located = {
                let error = map_constrain_err(&mut self.solver, e, &at());
                self.raise(error)
            };
            self.errors.push(located);
        }
        Ok(())
    }

    fn scoped_type_let<R>(
        &mut self,
        held: &crate::ccl::ty::TypeLet,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        self.scope_lets.push(held.clone());
        let r = self.scoped(&held.name, &held.definition.ty, f);
        self.scope_lets.pop();
        r
    }

    fn scoped<R>(&mut self, name: &Name, ty: &Type, f: impl FnOnce(&mut Self) -> R) -> R {
        // Check trusts each `Var`/binder node's recorded `Type` rather than resolving
        // names, so the scope entry is not here to answer a use — it is the assumption
        // a query under this binder runs with ([`CheckCtx::scopes`]).
        self.scopes.push_scope();
        self.scopes.bind(name, ty.clone());
        let r = self.under_binder(name, f);
        self.scopes.pop_scope();
        r
    }

    fn assuming<R>(&mut self, facts: Vec<Expr>, f: impl FnOnce(&mut Self) -> R) -> R {
        let depth = self.facts.len();
        self.facts.extend(facts);
        let r = f(self);
        self.facts.truncate(depth);
        r
    }

    fn refutes(&mut self, facts: Vec<Expr>, recorded: bool) -> bool {
        // Refinement-blind checking decides no refinement, so it takes the proof inference
        // recorded on the `Case`.
        if matches!(self.mode, CheckMode::RefinementBlind) {
            return recorded;
        }
        let scope = CheckScope {
            scopes: &self.scopes,
            opaque_binders: &self.opaque_binders,
            facts: &self.facts,
        };
        let scope = crate::ccl::infer::solver::smt::WithFacts {
            inner: &scope,
            facts: &facts,
        };
        crate::ccl::infer::solver::smt::refuted(&mut self.solver, &scope).proven()
    }

    fn instantiate_generalized(&mut self, ty: &Type, incoming: &Type) -> Type {
        crate::ccl::generalize::instantiate(ty, incoming)
    }

    fn open_generic(&mut self, ty: Type) -> Type {
        match ty {
            Type::Poly(p) if p.is_generalized() => {
                self.opened_params.extend(p.params.iter().cloned());
                p.body.clone()
            }
            other => other,
        }
    }

    fn requantify_opened(&mut self, ty: Type) -> Type {
        if self.opened_params.is_empty() {
            return ty;
        }
        crate::ccl::generalize::requantify(&self.opened_params, ty)
    }

    fn in_let_rhs<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        // No generalization in Check (recorded types are trusted), so no level
        // bump is needed.
        f(self)
    }

    fn open_poly(
        &mut self,
        _poly: &crate::ccl::ty::PolyType,
    ) -> Result<crate::ccl::ty::PolyType, LocatedInferError> {
        unreachable!("a polymorphic annotation survived inference into Check");
    }

    fn close_poly(
        &mut self,
        _poly: &crate::ccl::ty::PolyType,
        _complete: bool,
    ) -> Result<(), LocatedInferError> {
        unreachable!("a polymorphic annotation survived inference into Check");
    }

    fn with_assumptions<R>(
        &mut self,
        _assumptions: &[Rc<crate::ccl::ty::TraitRequirement>],
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        f(self)
    }

    fn is_generalizable(&mut self, _def: &Expr) -> bool {
        // Check never generalizes — by the time it runs, polymorphic `let`s
        // have been monomorphized into concrete per-type specializations.
        false
    }

    fn definition_alone_error(&mut self, _name: &Name) -> Option<LocatedInferError> {
        None
    }

    fn scoped_let<R>(
        &mut self,
        binding: &TypedBinding,
        definition: Option<&Expr>,
        _scheme: LetScheme,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        // The opaque binder's type, recorded as emission records it (`InferCtx::scoped_let`).
        if binding.transparency == BindingTransparency::Opaque {
            self.opaque_binders
                .insert(binding.name.clone(), binding.ty.clone());
        }
        // See `scoped`. No generalization either: Check never generalizes
        // (`is_generalizable` is `false`), so the binder stands for the one type its
        // definiens has, which is the fact the body's queries assume. A transparent
        // binder also equals its definiens there, as emission's scope states it.
        let assumed = match definition {
            Some(definition) if binding.transparency == BindingTransparency::Transparent => {
                crate::ccl::infer::solver::smt::defined_as(
                    &mut self.solver,
                    binding.ty.clone(),
                    definition,
                )
            }
            _ => binding.ty.clone(),
        };
        // A transparent binder stands for its definition, as a type `let`'s does, so a
        // comparison in its scope is drawn under the `let` ([`CheckCtx::scope_lets`]). A type
        // holds no iteration marker, so the definition is read without the ones planning puts
        // on a source. A definition a pass made a statement, as mutability elimination makes a
        // generator's call a `letrec`, is no term a type holds: a type reads its binder by name.
        let held = match definition {
            Some(definition)
                if binding.transparency == BindingTransparency::Transparent
                    && self.type_read_names.contains(&binding.name)
                    && crate::ccl::ty::statement_shape(definition).is_none() =>
            {
                self.scope_lets.push(crate::ccl::ty::TypeLet::new(
                    binding.name.clone(),
                    crate::ccl::ty::HeldTerm::new(crate::ccl::ccl_utils::strip_iterate_markers(
                        definition,
                        crate::ccl::Ids::Kept,
                    )),
                    Type::Hole,
                ));
                true
            }
            _ => false,
        };
        let r = self.scoped(&binding.name, &assumed, f);
        if held {
            self.scope_lets.pop();
        }
        r
    }

    fn close_let_type(&mut self, binding: &TypedBinding, bound_expr: &Expr, body_ty: Type) -> Type {
        // Mirror the let-closing in `coalesce_node`'s Let arm
        // (`src/ccl/design/type-inference.md`, "`let` binders and scope exit"): the recorded
        // node type has the binding discharged, so the reconstruction re-runs the same
        // substitution to reconcile under structural predicate equality. An opaque binder's
        // name stays in the lifted type, and what it means there, the type it was bound at,
        // outlives the scope ([`CheckCtx::opaque_binders`], recorded by `scoped_let` on the
        // way in).
        crate::ccl::ccl_utils::closed_let_type(&mut self.solver, binding, bound_expr, body_ty)
    }

    fn close_pattern_type(&mut self, binder: &Name, body_ty: Type) -> Type {
        if !crate::ccl::subst::type_free_vars(&body_ty).contains(binder) {
            return body_ty;
        }
        crate::ccl::subst::Subst::join_arm(binder.clone()).apply_type_in(&mut self.solver, &body_ty)
    }

    fn bind_annotation(&mut self, _inferred: &Type, ann: &Type) -> Result<Type, LocatedInferError> {
        // The annotation was already folded into the binder's type during
        // inference; nothing to re-check here. Check's `normalize` is the
        // identity, so handing the annotation straight back matches what Emit
        // returns for an annotation with nothing left to normalize. (In practice
        // Check never sees one: `infer` clears every annotation on success.)
        Ok(ann.clone())
    }

    fn with_value_at<R>(
        &mut self,
        _origin: crate::ccl::infer_var::Origin,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        f(self)
    }

    fn with_demand_at<R>(
        &mut self,
        _origin: Option<crate::ccl::infer_var::Origin>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        f(self)
    }

    fn bind_poly_annotation(
        &mut self,
        inferred: &Type,
        declared: &Type,
        _annotation: &Type,
    ) -> Result<Type, LocatedInferError> {
        self.bind_annotation(inferred, declared)
    }

    fn binding_slot(&mut self, slot: &mut Type) -> Type {
        // Read the already-resolved binder type back, untouched.
        slot.clone()
    }

    fn as_function(
        &mut self,
        t: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(Type, Type), LocatedInferError> {
        // A type `let` at the root holds the function: each part keeps the `let`s it reads.
        let (lets, under) = crate::ccl::ty::TypeLet::peel(t);
        if !lets.is_empty() {
            let (d, c) = self.as_function(under, at)?;
            return Ok((
                crate::ccl::ty::TypeLet::rewrap(&lets, d),
                crate::ccl::ty::TypeLet::rewrap(&lets, c),
            ));
        }
        // Destructure the resolved type directly (no inference vars), through its read
        // view ([`Type::read_view`]) — a `Mut`-typed collection used as a for-loop source
        // reads as the collection, a defer's channel as the collection it accumulates.
        // That mirrors the solver's transparent-read rule Emit applies when it
        // destructures the same position, so Check and Emit agree at the consistency
        // wall; post-channelize/-erasure trees carry neither place type.
        match t.read_view().as_ref() {
            // A sum destructures like the function it is: the consumer's domain is a name
            // for whichever domain the witness picked — the sum's own domain, which its
            // slot binds — paired with the shared element type. One arm serves both
            // because the slot rides the kind, so Check and Emit agree at the wall about
            // what a consumed collection destructures to.
            Type::Fun {
                domain: d,
                codomain: c,
                ..
            } => Ok(((**d).clone(), (**c).clone())),
            _ => {
                let located = self.raise(InferError::ExpectedFunction {
                    found: t.clone(),
                    at: at(),
                });
                self.errors.push(located);
                // Continue with throwaways so the rest of the rule still runs
                // (Check accumulates every error rather than failing fast).
                Ok((self.fresh(), self.fresh()))
            }
        }
    }

    fn as_function_at(
        &mut self,
        t: &Type,
        binder: &Name,
        at: &dyn Fn() -> String,
    ) -> Result<(Type, Type), LocatedInferError> {
        let fun_binder = match crate::ccl::ty::TypeLet::peel(t).1.read_view().as_ref() {
            Type::Fun { binder, .. } => binder.clone(),
            _ => crate::ccl::FunBinder::None,
        };
        let (d, c) = self.as_function(t, at)?;
        let c = crate::ccl::subst::codomain_renamed(&mut self.solver, &fun_binder, &d, binder, &c);
        Ok((d, c))
    }

    fn provide_function(
        &mut self,
        t: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(Type, Type), LocatedInferError> {
        // The recorded type already carries the shape; destructure it,
        // identically to `as_function` in Check.
        self.as_function(t, at)
    }

    fn require_sub_under(
        &mut self,
        sub: &Type,
        sub_binders: &[crate::ccl::ty::Witness],
        sup: &Type,
        sup_binders: &[crate::ccl::ty::Witness],
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        // Under the `let`s around the position, as in `require_sub`.
        let lets = self.scope_exits(sub, sup);
        let edge = |ctx: &mut Self, sub: &Type, sup: &Type| {
            let (sub, sup) = crate::ccl::generalize::align(sub, sup);
            let mut cache = ctx.cache();
            constrain_subtype_under_in(
                &mut ctx.solver,
                &sub,
                &sup,
                (sub_binders, sup_binders),
                &lets,
                &mut cache,
                &CheckScope {
                    scopes: &ctx.scopes,
                    opaque_binders: &ctx.opaque_binders,
                    facts: &ctx.facts,
                },
            )
        };
        if let Err(e) = edge(self, sub, sup) {
            let located = {
                let error = map_constrain_err(&mut self.solver, e, &at());
                self.raise(error)
            };
            self.errors.push(located);
        }
        Ok(())
    }

    fn constrain_argument(
        &mut self,
        arg: &Type,
        function: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        // Sound one-way only: a refined argument may flow into an unrefined
        // parameter (dropping a restriction is admissible). Emit's reverse
        // direction (domain coalescing) is not the sound subtyping rule and so
        // does not apply to the post-inference check.
        //
        // **The function, not its domain.** A domain taken out of its function is a
        // reference stripped of the Σ that classifies it, and nothing downstream can say
        // what it ranges over. Passing the function keeps its binders in Γ for the edge
        // (`src/ccl/design/type-inference.md`, "The witness context").
        let Some(domain) = function.peel_refinements().domain() else {
            // An unresolved function has no domain to relate against; the shape edge
            // ([`Typing::as_function`]) is what reports that. Asserted rather than passed
            // over silently, because a caller handing this its *domain* lands in exactly
            // this arm and its argument then goes unchecked.
            assert!(
                matches!(
                    function.peel_refinements(),
                    Type::Hole | Type::Infer(_) | Type::BoundedHole(_)
                ),
                "constrain_argument takes the applied function, got {function}"
            );
            return Ok(());
        };
        // The **domain** is what the function's binders classify. The argument is written
        // where the application is, and what binds it there is the ambient context.
        let binders = function.sum_binders();
        self.require_sub_under(arg, &[], &domain, &binders, at)
    }

    fn apply(
        &mut self,
        fn_ty: &Type,
        arg_ty: &Type,
        argument: &Expr,
        _kind: Option<&crate::ccl::ty::FunKind>,
        // The function's type settled its parameter list, which the arguments met at emission.
        _list: Option<usize>,
        at: &dyn Fn() -> String,
    ) -> Result<Type, LocatedInferError> {
        // **One read view for the whole rule.** An application consumes the function's
        // shape three times — the shape edge, the argument edge, and the discharge — and a
        // place type looked through at one and not another leaves them disagreeing about
        // whether a channel is a function ([`Type::read_view`]). A comprehension over a
        // channel applies it, so the disagreement is reachable.
        let function = fn_ty.read_view();
        // A generalized type is instantiated by the argument it is applied to
        // (`src/ccl/design/type-parameters.md`, "Generalized types").
        let function = crate::ccl::generalize::instantiate(&function, arg_ty);
        // An argument that leaves a parameter unfixed, itself generic in that part, makes the
        // application generic in it: the function is read at its body, the parameter standing
        // for any type, and the result keeps it quantified.
        let (function, generic) = match function {
            Type::Poly(p) if p.is_generalized() => (
                std::borrow::Cow::Owned(p.body.clone()),
                Some(p.params.clone()),
            ),
            other => (std::borrow::Cow::Owned(other), None),
        };
        let (_domain, codomain) = self.as_function(&function, at)?;
        // A function of a dependent parameter list takes each argument at its parameter's
        // type with the earlier parameters at the earlier arguments, as emission related them
        // (`Typing::apply`); any other takes its argument whole.
        match parameters_at_arguments(&mut self.solver, &function, argument) {
            Some(parameters) => {
                let arg_shape = arg_ty.lets_distributed();
                let arguments: &[Type] = match arg_shape.peel_refinements() {
                    Type::Tuple(ts) if ts.len() == parameters.len() => ts,
                    other => unreachable!(
                        "a call's argument list is the tuple of its {} arguments, got {other}",
                        parameters.len()
                    ),
                };
                let binders = function.sum_binders();
                for (argument, parameter) in arguments.iter().zip(&parameters) {
                    self.require_sub_under(argument, &[], parameter, &binders, at)?;
                }
            }
            None => self.constrain_argument(arg_ty, &function, at)?,
        }

        // Re-run the discharge on the resolved codomain so the reconstructed
        // type matches the recorded (discharged) one. A named Pi discharges its
        // binder to the argument; an ordinary function's codomain is unchanged.
        // The binder's references are indices when the function is closed (the
        // usual case — application opens the function at the argument, β) and
        // free names when a name-spelled form survived; both discharge to
        // the same argument term. A function under type `let`s binds as the function does.
        let result = match crate::ccl::ty::TypeLet::peel(function.as_ref()).1 {
            Type::Fun { binder, .. } => crate::ccl::subst::discharge_at_binder_in(
                &mut self.solver,
                binder,
                argument,
                &codomain,
            ),
            _ => codomain,
        };
        let result = match generic {
            Some(params) => crate::ccl::generalize::requantify(&params, result),
            None => result,
        };
        Ok(result)
    }

    /// Read the payload emission recorded rather than discharging again.
    ///
    /// `emit_lookup_checked` stamps the operator with `(collection, key) ⇒ Option(payload)`,
    /// so every check after inference has the answer in hand. Asserted rather than falling
    /// back to the discharge: a missing stamp means emission did not run this rule, and
    /// re-deriving would paper over that while building a term against a predicate
    /// planning may already have compiled.
    fn keyed_value_at(
        &mut self,
        _codomain: &Type,
        _key_binder: Option<&Name>,
        _key: &Expr,
        stamped: &Type,
    ) -> Type {
        let payload = stamped
            .codomain()
            .and_then(|answer| answer.option_payload().cloned());
        payload.unwrap_or_else(|| {
            panic!("emit_lookup_checked stamps `lookup?` with `(pair) ⇒ Option(payload)`, got {stamped}")
        })
    }
}

/// Run one node's typing rule in Check mode: dispatch to the shared rule,
/// then reconcile the rule-derived type against the node's recorded `Type`.
fn check_node(expr: &mut Expr, ctx: &mut CheckCtx) -> Result<Type, LocatedInferError> {
    // Mark this node as the one whose rule is running, so every error the rule
    // records or raises is blamed on it (`Typing::raise`); restored on exit,
    // error path included. Mirrors `emit_node`'s wrapper.
    let prev = std::mem::replace(&mut ctx.current_node, expr.node_id());
    // One stack frame per node over the whole tree, sized for the union
    // of `check_node_rule`'s arms, so a deep tree can outrun a test thread's stack.
    // Same guard, and same reason, as `lambda_elim`'s recursion entries.
    // **A generic node is checked at its body**, its generalized parameters standing for any
    // type, and its derived type is generalized over them again
    // (`src/ccl/design/type-parameters.md`, "Generalized types"). A builtin's type is trusted
    // whole, generic or not.
    let generic = match &expr.ty {
        Type::Poly(p) if p.is_generalized() && !matches!(expr.node, TypedExprNode::Builtin(_)) => {
            let p = Rc::clone(p);
            expr.ty = p.body.clone();
            Some(p)
        }
        _ => None,
    };
    let out = crate::util::ensure_sufficient_stack(|| {
        check_slot_predicates(expr, ctx);
        check_node_rule(expr, ctx)
    });
    let out = match generic {
        Some(p) => {
            expr.ty = Type::Poly(Rc::clone(&p));
            out.map(|body| crate::ccl::generalize::requantify(&p.params, body))
        }
        None => out,
    };
    ctx.current_node = prev;
    out
}

/// The body of [`check_node`]: one node's typing rule in Check mode — dispatch
/// to the shared rule, then reconcile the rule-derived type against the node's
/// recorded `Type`.
fn check_node_rule(expr: &mut Expr, ctx: &mut CheckCtx) -> Result<Type, LocatedInferError> {
    // Only the rules that read the label pay for it: a label spells the node's whole subtree,
    // so one per node is quadratic in the tree. The reconcile below renders its own on failure.
    let label = match &expr.node {
        TypedExprNode::Case { .. } | TypedExprNode::Lit(_) | TypedExprNode::Builtin(_) => {
            symbolic(expr)
        }
        _ => String::new(),
    };
    let node_id = expr.node_id();
    // The `Lambda` rule reads the node's own type for its kind (see
    // `emit_lambda`), taken before the walk borrows the node.
    let recorded_ty = expr.ty.clone();
    let ty = match &mut expr.node {
        TypedExprNode::Borrow(place) => {
            let root_ty = place.root_ty.as_deref().unwrap_or(&recorded_ty).clone();
            let mut root = Expr::preserve(
                place.occurrence.id(),
                TypedExprNode::Var(place.root.clone()),
            )
            .with_ty(root_ty);
            let root_ty = ctx.subexpr(&mut root)?;
            super::emit::loan_type(place, &root_ty, ctx)?
        }
        TypedExprNode::Comprehension { .. } => {
            unreachable!("a Comprehension reached inference; the comprehension phase eliminates it")
        }
        TypedExprNode::DefGroup { .. } => {
            unreachable!("a DefGroup reached the check; inference rewrites it into `Let`s")
        }
        TypedExprNode::Raise { value } => {
            super::emit::emit_raise(value, node_id, &recorded_ty, ctx)?
        }
        TypedExprNode::Try { body, handlers } => {
            super::emit::emit_try(body, handlers, node_id, ctx)?
        }
        TypedExprNode::Method { .. } => {
            unreachable!("a Method reached the check; inference resolves every method")
        }
        TypedExprNode::TraitFn { .. } => {
            unreachable!("a TraitFn reached the check; coalescing chooses every instance")
        }
        // Verify the **base**, trust the refinement. A literal's singleton predicate
        // (`{Int | __elem == 5}`) is a resolved predicate like any other, and by the
        // time this mode runs post-planning it has been compiled to point-free form.
        // Reconstructing the pointful predicate here and requiring it to match would
        // contradict this mode's own contract (see `type_annotation_predicates`):
        // a rebuilt predicate can never equal a compiled one, though the two denote
        // the same restriction. Every other node here trusts its recorded type or
        // derives it from children; a literal is the one that could rebuild it, and
        // must not.
        TypedExprNode::Lit(lit) => {
            // Reported through `require_sub`, which *accumulates* into `ctx.errors`
            // and returns `Ok` — that is how a rule reports without short-circuiting
            // the walk (`check` collects a propagated `Err` too, but only a rule with
            // nothing to accumulate into should use one).
            let base = lit_base(lit);
            let recorded = strip_refinements_in(ctx.solver(), &expr.ty);
            if recorded != base {
                ctx.require_sub(&base, &recorded, &|| format!("literal {label}"))?;
            }
            expr.ty.clone()
        }

        // `strength_over` is minted after inference with a type stamped by hand
        // (`simplify::try_compose_with_strength`), so nothing resolved it: its rule is
        // checked rather than trusted.
        TypedExprNode::Builtin(Builtin::StrengthOver) => {
            check_strength_over(&expr.ty, &label, ctx);
            expr.ty.clone()
        }
        // `unbox` is minted after inference with a type stamped by hand
        // (`crate::ccl::ty::unbox_type`), so its rule is checked rather than trusted.
        TypedExprNode::Builtin(Builtin::Unbox) => {
            check_unbox(&expr.ty, &label, ctx);
            expr.ty.clone()
        }

        // Leaves whose type carries the full load and was resolved during
        // inference — trust the recorded type.
        TypedExprNode::Var(_)
        | TypedExprNode::Builtin(_)
        | TypedExprNode::LoadFrom(_)
        | TypedExprNode::Reading(_) => expr.ty.clone(),

        // A projected source is minted by projection pruning, after planning, with the type
        // of its leaves stamped on it. The registered source type states what that type must
        // be, so a path with no field is reported here, where projected sources exist.
        TypedExprNode::Source(name, paths) => match (&ctx.sources, paths.is_empty()) {
            (Some(sources), false) => {
                debug_assert!(
                    paths_are_canonical(paths),
                    "the paths of a projected source are non-empty, sorted, and none inside \
                     another, got {paths:?}"
                );
                let Some(registered) = sources.get(name).cloned() else {
                    return Err(ctx.raise(InferError::UnboundVariable(name.to_string())));
                };
                match projected_source_type(ctx.solver(), &registered, paths) {
                    Ok(ty) => ty,
                    Err((key, found)) => {
                        return Err(ctx.raise(InferError::MissingField {
                            key,
                            found: Box::new(found),
                            at: format!("source({name})"),
                        }));
                    }
                }
            }
            _ => expr.ty.clone(),
        },

        TypedExprNode::Lambda { params, body } => {
            emit_lambda(params, body, &recorded_ty, None, ctx)?
        }

        TypedExprNode::Cast { value, target } => emit_cast(value, target, ctx)?,
        TypedExprNode::Apply { function, argument } => emit_apply(function, argument, ctx)?,

        TypedExprNode::BinOp {
            left, op, right, ..
        } => {
            let sig = ctx.schemes.binop(*op);
            emit_binop(node_id, *op, left, right, &sig, ctx)?.0
        }

        TypedExprNode::UnaryOp(op, inner, _) => {
            let sig = ctx.schemes.unary(*op);
            emit_unary(*op, inner, node_id, &sig, ctx)?.0
        }

        TypedExprNode::Aggregate { input, kind } => {
            let scheme = ctx.schemes.aggregate(*kind).clone();
            emit_aggregate(input, node_id, &scheme, *kind, ctx)?
        }

        // Check never generalizes (`is_generalizable` is `false`), so every
        // `let` it sees is treated monomorphically.
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => emit_let(binding, bound_expr, body, false, ctx)?,

        TypedExprNode::LetType { .. } => {
            unreachable!("uniquify removes every `LetType`")
        }
        TypedExprNode::Run { .. } => unreachable!("linking expands every `Run`"),
        TypedExprNode::MutDecl {
            storage,
            binding,
            init,
            body,
        } => emit_mut_decl(*storage, binding, init, body, ctx)?,

        TypedExprNode::Tuple(elts) => emit_tuple(elts, ctx)?,

        // A call's argument list passes the tuple of its arguments, and the empty one unit;
        // the call checks it against the callee's parameter list (`emit_apply`).
        TypedExprNode::Arguments(elts) if elts.is_empty() => Type::Base(BaseType::Unit),
        TypedExprNode::Arguments(elts) => emit_tuple(elts, ctx)?,

        TypedExprNode::Record(fs) => emit_record(fs, ctx)?,

        // The projection's function type is already recorded; decompose it.
        TypedExprNode::Proj(key) => emit_proj(key, &expr.ty, expr.node_id, ctx)?,

        TypedExprNode::List(elts) => emit_list(elts, &recorded_ty, ctx)?,

        TypedExprNode::Case {
            scrutinee,
            branches,
            refuted,
        } => emit_case(scrutinee.as_deref_mut(), branches, refuted, &label, ctx)?,

        TypedExprNode::VariantCtor {
            tag_occurrence: _,
            tag,
            payload,
        } => emit_variant_ctor(tag, payload, ctx)?,

        TypedExprNode::NominalCtor {
            decl,
            ctor,
            payload,
        } => emit_nominal_ctor(decl, ctor, payload, ctx)?,

        TypedExprNode::Compose(elts) => emit_compose(elts, &recorded_ty, node_id, None, ctx)?,

        TypedExprNode::ExprStmt { expr: e, body } => emit_expr_stmt(e, body, node_id, ctx)?,

        TypedExprNode::Copair(exprs) => emit_copair(exprs, &recorded_ty, ctx)?,
        TypedExprNode::DisjointJoin(exprs) => emit_disjoint_join(exprs, &recorded_ty, ctx)?,
        TypedExprNode::Realized { legs, .. } => check_realized(legs, &recorded_ty, ctx)?,

        TypedExprNode::Transact {
            keys,
            writers,
            domain,
            parameter,
        } => emit_transact(keys, writers, domain, parameter.as_ref(), node_id, ctx)?,

        TypedExprNode::LetRec { bindings, body } => emit_letrec(bindings, body, ctx)?,

        TypedExprNode::For {
            position,
            target,
            iter,
            body,
        } => emit_for(node_id, position, target, iter, body, ctx)?,

        // A `Defer` leaf's type was minted during inference (`Feed(ρ)`);
        // like `Var`, the recorded type carries the full load — trust it.
        TypedExprNode::Defer => expr.ty.clone(),
        // An `Abstract` leaf's type was minted during inference, a fresh variable.
        TypedExprNode::Abstract => expr.ty.clone(),

        // The feed/define/mut-write target lives in the scope Check doesn't
        // maintain (it trusts recorded types), and the contribution/write
        // edge was already recorded during inference. Check the value
        // subtree; the node itself is `Unit`.
        TypedExprNode::Feed { value, .. } | TypedExprNode::Define { value, .. } => {
            ctx.subexpr(value)?;
            prim(BaseType::Unit)
        }
        // A write checks its value subtree and, for a keyed write, its key: both are
        // ordinary value positions, and the key's type reaches no other slot.
        TypedExprNode::MutWrite { place, value } => {
            for key in place.indices_mut() {
                ctx.subexpr(key)?;
            }
            ctx.subexpr(value)?;
            prim(BaseType::Unit)
        }

        TypedExprNode::Begin { domain, body, .. } => emit_begin(domain, body, ctx)?,

        TypedExprNode::Error => crate::unexpected_error_node!(),
    };

    // Reconcile: the rule-derived type must agree with the node's recorded
    // type. In Emit this is the writeback `expr.ty = ty`; here it is the
    // subtype check `ty <: expr.ty` (the recorded type may be a width-wider
    // supertype — e.g. an annotation).
    //
    // Fast path: when the rule reproduced the recorded type exactly (the common
    // case — eliminators that destructure return the function's own codomain,
    // constructors rebuild the same product), the subtype check is reflexive
    // and trivially holds, so skip the (deeper, allocating) `constrain_subtype`.
    if ty != expr.ty {
        // Refinements included: this is the plain strict relation, like every other
        // check here. A rule that rebuilds a node's type from its children rebuilds
        // its refinements too, so a recorded refinement the reconstruction lacks is a
        // real disagreement about the node — usually a **merge point that took one
        // input's refinement** instead of the join of all of them, which is what makes
        // an unrefined reconstruction meet a refined recorded type (`{Int | __elem == 0}`
        // recorded on a `__txp.0 + 1`, say). Comparing modulo refinements here would
        // hide exactly that class of bug, and it is the one this check is best placed
        // to catch: every merge point in the pipeline — a `Case`'s arms, a list's
        // elements, a mutable variable's seed and writes, a channel's contributions — joins,
        // and the wall is what holds them to it.
        // **Both sides are closed**, so the comparison is made in the empty witness
        // context. A rule that reads a part out of a child's sum binds it again in the type
        // it builds — a Σ-headed chain is a Σ, a predicate over a witness-domained
        // collection is a collection over that witness — so neither side names an index its
        // own type does not bind.
        ctx.require_sub(&ty, &expr.ty, &|| format!("type of {}", symbolic(expr)))?;
        // A generic derivation meets the type the node states as an instance of it, and the
        // node is that instance to what reads it (`src/ccl/design/type-parameters.md`, "Generalized
        // types").
        if matches!(&ty, Type::Poly(p) if p.is_generalized()) && !matches!(&expr.ty, Type::Poly(_))
        {
            return Ok(expr.ty.clone());
        }
    }
    Ok(ty)
}

/// A realized conditional: its gated legs, typed as the sum it realizes
/// (`src/ccl/design/collections.md`, "Compiling a conditional collection").
///
/// Each leg is the sum's body at one of its candidates, its domain further refined by the
/// leg's gate. Several legs can share a candidate, since arms over one domain make one
/// candidate. The gates are first-match path conditions, so at most one leg holds rows; no
/// type records that, and `flat_merge` checks it where it merges.
fn check_realized(
    legs: &mut [Expr],
    recorded: &Type,
    ctx: &mut CheckCtx,
) -> Result<Type, LocatedInferError> {
    let bug = |what: String| InferError::Unsupported(format!("{what}; this is a compiler bug"));
    let recorded_shape = recorded.lets_distributed();
    let Some(bodies) = candidate_bodies(ctx.solver(), recorded_shape.peel_refinements()) else {
        return check_realized_domain_membership(legs, recorded, ctx);
    };
    if legs.is_empty() {
        return Err(ctx.raise(bug(format!(
            "a realized conditional typed `{recorded}` has no leg"
        ))));
    }
    let mut realized = vec![false; bodies.len()];
    for leg in legs.iter_mut() {
        let leg_ty = ctx.subexpr(leg)?;
        // Candidates can share a base, `0..3` and `{0..3 | 𝑝}`, and a leg over the narrower one
        // refines both; it realizes the one whose refinements it carries most of. The two compare
        // equal under the definitions of the `let`s around the position
        // ([`CheckCtx::scope_lets`]), so a side reading a binder and one with its definition
        // discharged match.
        let scope_lets = &ctx.scope_lets;
        let realizes = |leg_dom: &Type, d: &Type| {
            let definitions = |n: &Name| {
                scope_lets
                    .iter()
                    .rev()
                    .find(|l| l.name == *n)
                    .map(|l| l.definition.term())
            };
            let (written, carried) = (d.standalone_refinements(), leg_dom.standalone_refinements());
            (crate::ccl::ty::type_eq_under_definitions(
                leg_dom.peel_refinements(),
                d.peel_refinements(),
                &definitions,
            ) && written.iter().all(|r| {
                carried
                    .iter()
                    .any(|c| crate::ccl::ty::refinement_eq_under_definitions(c, r, &definitions))
            }))
            .then_some(written.len())
        };
        let found = leg_ty.domain().and_then(|leg_dom| {
            bodies
                .iter()
                .enumerate()
                .filter_map(|(i, body)| {
                    let d = body.domain()?;
                    Some((realizes(&leg_dom, &d)?, i))
                })
                .max()
                .map(|(_, i)| i)
        });
        let Some(i) = found else {
            return Err(ctx.raise(bug(format!(
                "a realized leg `{leg_ty}` is the body of none of `{recorded}`'s candidates"
            ))));
        };
        realized[i] = true;
        let body = &bodies[i];
        // Keep the branch condition in the leg's domain for the subtype check.
        let (Some(leg_dom), Some(codomain)) = (leg_ty.domain(), body.codomain()) else {
            unreachable!("a leg matched a body by its domain, and both are collections")
        };
        let expected = Type::fun_like_in(ctx.solver(), body, leg_dom, codomain);
        ctx.require_sub(&leg_ty, &expected, &|| "realized leg".to_string())?;
    }
    // A candidate with no leg is a domain the program can choose whose rows nothing holds.
    if let Some(i) = realized.iter().position(|r| !r) {
        return Err(ctx.raise(bug(format!(
            "the candidate body `{}` of `{recorded}` has no realized leg",
            bodies[i]
        ))));
    }
    Ok(recorded.clone())
}

/// Check each leg's domain for membership in the result sum's type kind. A branch condition
/// is constant in the element, so membership is checked on the domain before that refinement.
fn check_realized_domain_membership(
    legs: &mut [Expr],
    recorded: &Type,
    ctx: &mut CheckCtx,
) -> Result<Type, LocatedInferError> {
    let bug = |what: String| InferError::Unsupported(format!("{what}; this is a compiler bug"));
    let head = recorded.peel_refinements();
    let Some([binder]) = head.sum() else {
        return Err(ctx.raise(bug(format!(
            "a realized conditional is typed `{recorded}`, not a sum over one kind"
        ))));
    };
    let kind = binder.type_kind();
    if legs.is_empty() {
        return Err(ctx.raise(bug(format!(
            "a realized conditional typed `{recorded}` has no leg"
        ))));
    }
    for leg in legs.iter_mut() {
        let leg_ty = ctx.subexpr(leg)?;
        let Some(leg_dom) = leg_ty.domain() else {
            return Err(ctx.raise(bug(format!(
                "a realized leg `{leg_ty}` of `{recorded}` is not a collection"
            ))));
        };
        let mut domain_refinements = crate::ccl::RefinementSet::new();
        for r in leg_dom.refinements() {
            if !crate::ccl::ccl_utils::is_element_constant_bare_predicate(&r.predicate) {
                domain_refinements.insert(r.clone());
            }
        }
        let candidate = Type::refined(leg_dom.peel_refinements().clone(), domain_refinements);
        let scope = CheckScope {
            scopes: &ctx.scopes,
            opaque_binders: &ctx.opaque_binders,
            facts: &ctx.facts,
        };
        if !admits_in_context(&mut ctx.solver, &candidate, &kind, &ctx.witness_ctx, &scope) {
            return Err(ctx.raise(bug(format!(
                "a realized leg's domain `{candidate}` is not in `{recorded}`'s kind"
            ))));
        }
        let body = head.instantiate_sum_in(&mut ctx.solver, &candidate);
        let Some(codomain) = body.codomain() else {
            unreachable!("a sum's body is a collection")
        };
        // Keep the branch condition in the leg's domain for the subtype check.
        let expected = Type::fun_like_in(&mut ctx.solver, &body, leg_dom, codomain);
        ctx.require_sub(&leg_ty, &expected, &|| "realized leg".to_string())?;
    }
    Ok(recorded.clone())
}

/// `ty`'s body at every combination of its candidates, its binders outermost first; `None`
/// where `ty` is not a sum whose witnesses list their candidates.
fn candidate_bodies(solver: &mut Solver, ty: &Type) -> Option<Vec<Type>> {
    let Some([first, ..]) = ty.sum() else {
        return None;
    };
    let crate::ccl::ty::TypeKind::Enumerated(candidates) = first.type_kind() else {
        return None;
    };
    Some(
        candidates
            .iter()
            .flat_map(|d| {
                let body = ty.instantiate_sum_in(solver, d);
                match candidate_bodies(solver, &body) {
                    Some(bodies) => bodies,
                    None => vec![body],
                }
            })
            .collect(),
    )
}

/// Type every refinement predicate `expr`'s own type slots carry, as the function it denotes.
///
/// A predicate is a term, and the rules cannot reach it: it hangs off a `Type`, so a check
/// comparing types compares it whole and never asks whether it type-checks. A projection
/// inside it naming a witness the enclosing type does not is one defect only this catches.
///
/// Checked in the form it denotes and the form planning will compile,
/// `λ 𝑒 : base → predicate[__elem ↦ 𝑒]` with `𝑒` fresh
/// ([`crate::ccl::planning::predicates::fn_of_bare_predicate`]), because a bare predicate is
/// open in `__elem` and would report an unbound variable on its own. The rename reaches a
/// nested refinement's `__elem^1`, so a query under that refinement assumes what `𝑒` ranges
/// over.
///
/// Run from [`check_node`], at the node whose slot holds the type, so the predicate is
/// typed in the scope it is written in: its free names are the binders enclosing that node,
/// and a variable its rules mint carries their telescope. A walk of its own over the tree's
/// type slots would type every predicate at the root, where the binder of an enclosing
/// lambda a nested filter reads is out of scope. The predicate's own subterms — a filter
/// nested inside it, say — are then reached by the rules walking the scratch lambda, under
/// `𝑒` and the predicate's own binders.
fn check_slot_predicates(expr: &Expr, ctx: &mut CheckCtx) {
    fn in_type(ty: &Type, ctx: &mut CheckCtx) {
        // **A Σ binds its witnesses over everything below it**, the predicate on its domain
        // included, so Γ gains them here and loses them on the way out. This walk reaches a
        // predicate through types rather than through the tree, so nothing else has put
        // them there (`src/ccl/design/type-inference.md`, "The witness context").
        let binders = ty.sum().unwrap_or(&[]).to_vec();
        let outer = (!binders.is_empty()).then(|| {
            let inner = ctx.witness_ctx.extended(&binders);
            std::mem::replace(&mut ctx.witness_ctx, inner)
        });
        in_type_go(ty, ctx);
        if let Some(outer) = outer {
            ctx.witness_ctx = outer;
        }
    }
    fn in_type_go(ty: &Type, ctx: &mut CheckCtx) {
        // A type `let`'s definition is a term standing where the `let` does, typed there once
        // per shared definition. A copy is checked, as a predicate's scratch lambda is, so the
        // check consumes no identity and leaves the shared term as it was.
        if let Type::Let(l) = ty
            && ctx.checked_predicates.insert(Rc::as_ptr(&l.definition))
        {
            let mut definition = l.definition.as_ref().clone_preserving_ids();
            if let Err(e) = check_node(&mut definition, ctx) {
                ctx.errors.push(e);
            }
            ctx.scratch_lambdas.push(definition);
        }
        if let Type::Refinement(base, refinements) = ty {
            for r in refinements {
                if !ctx.checked_predicates.insert(Rc::as_ptr(&r.predicate)) {
                    continue;
                }
                // **The scratch lambda never enters a tree, so it consumes no identity.**
                // It exists only to give the predicate the binder it is open in — a bare
                // predicate would report `__elem` unbound. Minting it would put a birth with
                // no recording open into the record a phase scope is auditing, and duplicating
                // its body or renaming its element with duplicating copies would put copies
                // there too. A check reads, and must not perturb the record it may be
                // reporting on ([`TypedExpr::throwaway`]), so both copies keep their ids.
                let param = Name::fresh("elem");
                let mut body = r.predicate.as_ref().clone_preserving_ids();
                crate::ccl::subst::Subst::rename(Name::elem(), param.clone())
                    .copying(crate::ccl::Ids::Kept)
                    .rewrite_expr_in(ctx.solver(), &mut body);
                let bound_ty = Type::fun((**base).clone(), body.ty.clone());
                let mut bound = Expr::throwaway(TypedExprNode::Lambda {
                    params: vec![TypedBinding {
                        parameter_mode: Default::default(),
                        name: param,
                        occurrence: crate::ccl::Occurrence::PLACEHOLDER,
                        ty: (**base).clone(),
                        user_annotation: None,
                        transparency: BindingTransparency::Transparent,
                        site: None,
                    }],
                    body: Box::new(body),
                })
                .with_ty(bound_ty);
                let before = ctx.errors.len();
                if let Err(e) = check_node(&mut bound, ctx) {
                    ctx.errors.push(e);
                }
                if ctx.errors.len() > before && std::env::var_os("CCL_BAD").is_some() {
                    eprintln!(
                        "BADPRED base={base}\n  {}",
                        crate::ccl::symbolic::symbolic_typed(&r.predicate)
                    );
                }
                ctx.scratch_lambdas.push(bound);
            }
        }
        // Under each binder the predicates read it by name, as a term does, and it is in
        // scope for them as a term's binder is. An opened child is a copy, kept alive in
        // `opened_types` for the rest of the check (see the field); a child visited as stored
        // lives in the tree and needs no keeping.
        let mut children = Vec::new();
        crate::ccl::subst::walk_children_opened(ctx.solver(), ty, |binders, child| {
            children.push((binders.to_vec(), child));
        });
        // A type `let`'s body is checked with the `let` around it ([`CheckCtx::scope_lets`]).
        let held = if let Type::Let(l) = ty {
            ctx.scope_lets.push((**l).clone());
            true
        } else {
            false
        };
        for (binders, child) in children {
            in_type_under(&binders, &child, ctx);
            if let std::borrow::Cow::Owned(child) = child {
                ctx.opened_types.push(child);
            }
        }
        if held {
            ctx.scope_lets.pop();
        }
    }
    fn in_type_under(binders: &[(Name, Type)], ty: &Type, ctx: &mut CheckCtx) {
        match binders.split_first() {
            None => in_type(ty, ctx),
            Some(((name, bound_at), rest)) => {
                ctx.scoped(name, bound_at, |ctx| in_type_under(rest, ty, ctx))
            }
        }
    }
    expr.walk_type_slots(|ty| in_type(ty, ctx));
}

/// The rule for [`Builtin::StrengthOver`]: `(𝐴 ⇒ 𝐶) ⇒ (𝐴 ⇒ 𝐶′)`, where `𝐶′` is `𝐶` over the same
/// keys, and the same witness for a sum, holding `(𝑎, 𝑣)` for each value `𝑣` of `𝐶`. With a part,
/// `(𝐴 ⇒ 𝐶, 𝐴 ⇒ 𝐵) ⇒ (𝐴 ⇒ 𝐶′)` holds `(𝑏, 𝑣)` instead. Recorded into `ctx.errors`, as
/// `require_sub` records.
fn check_strength_over(ty: &Type, label: &str, ctx: &mut CheckCtx) {
    let expected = (|| {
        let operand = ty.domain()?;
        // The operands of a strength with a part are the collection's function and the part of
        // the input each value is paired with. Both read the strength's own input.
        let (row, collection, inputs) = match operand.peel_refinements() {
            Type::Tuple(operands) => {
                let [source, part] = operands.as_slice() else {
                    return None;
                };
                let inputs = [source.domain()?, part.domain()?, ty.codomain()?.domain()?];
                (part.codomain()?, source.codomain()?, Some(inputs))
            }
            _ => (operand.domain()?, operand.codomain()?, None),
        };
        let (keys, values) = (collection.domain()?, collection.codomain()?);
        let expected = Type::fun_like_in(
            ctx.solver(),
            &collection,
            keys,
            Type::Tuple(vec![row, values]),
        );
        let recorded = ty.codomain()?.codomain()?;
        Some((expected, recorded, inputs))
    })();
    let Some((expected, recorded, inputs)) = expected else {
        let error = ctx.raise(InferError::TypeMismatch {
            found: Box::new(ty.clone()),
            expected: None,
            ctx: format!("{label}: strength_over takes a function to a collection"),
        });
        ctx.errors.push(error);
        return;
    };
    if let Some([source, part, input]) = inputs {
        let at = || {
            format!("{label}: a strength_over with a part reads one input through both operands")
        };
        for other in [&part, &input] {
            let _ = ctx.require_sub(&source, other, &at);
            let _ = ctx.require_sub(other, &source, &at);
        }
    }
    let at = || format!("{label}: strength_over pairs each value of its collection");
    // Both directions: the result is the collection's own shape, not a sub- or supertype.
    let _ = ctx.require_sub(&expected, &recorded, &at);
    let _ = ctx.require_sub(&recorded, &expected, &at);
}

/// The rule for [`Builtin::Unbox`]: `(𝑐 : Σ (σ : 𝐾). 𝐷[σ] ⤇ 𝑉) ⇒ 𝐷[σ ↦ σ₁(𝑐)] ⤇ 𝑉`, the sum's
/// body with each witness projected through the binder. Recorded into `ctx.errors`, as
/// `require_sub` records.
fn check_unbox(ty: &Type, label: &str, ctx: &mut CheckCtx) {
    // A generalized type is checked at its body, its parameters standing for any type.
    let ty = crate::ccl::generalize::body(ty);
    // A type `let` at the root holds the function, and one at the domain holds the sum: each
    // part is read under them and keeps the ones it reads.
    let (lets, ty) = crate::ccl::ty::TypeLet::peel(ty);
    let expected = (|| {
        let Type::Fun {
            binder,
            domain,
            codomain,
            ..
        } = ty.peel_refinements()
        else {
            return None;
        };
        let (domain_lets, sum) = crate::ccl::ty::TypeLet::peel(domain);
        // A plain collection has no witness, so `unbox` of it is the identity, and its
        // result does not depend on the argument.
        if sum.peel_refinements().sum().is_none() {
            return Some(((**domain).clone(), (**codomain).clone()));
        }
        let (boxed, recorded) = match binder.whole() {
            Some(boxed) => (
                boxed,
                crate::ccl::subst::open_codomain_in(ctx.solver(), ty, codomain),
            ),
            // A sum whose every witness is determined projects each to its one candidate, which
            // reads no argument, so the result names no binder (`ty::unbox_type`) and the term
            // below is never read.
            None if sum
                .peel_refinements()
                .sum()?
                .iter()
                .all(|w| w.sole_candidate().is_some()) =>
            {
                (&Name::elem(), (**codomain).clone())
            }
            None => return None,
        };
        // A reference compared against and rendered, never placed in a tree.
        let term = crate::ccl::ty::HeldTerm::new(
            Expr::throwaway(TypedExprNode::Var(boxed.clone())).with_ty((**domain).clone()),
        );
        Some((
            crate::ccl::ty::TypeLet::rewrap(
                &domain_lets,
                crate::ccl::ty::unboxed_type_in(ctx.solver(), sum, &term)?,
            ),
            recorded,
        ))
    })()
    .map(|(expected, recorded)| {
        (
            crate::ccl::ty::TypeLet::rewrap(&lets, expected),
            crate::ccl::ty::TypeLet::rewrap(&lets, recorded),
        )
    });
    let Some((expected, recorded)) = expected else {
        let error = ctx.raise(InferError::TypeMismatch {
            found: Box::new(ty.clone()),
            expected: None,
            ctx: format!("{label}: unbox takes a sum to its collection"),
        });
        ctx.errors.push(error);
        return;
    };
    let at = || format!("{label}: unbox projects the sum's witness through its argument");
    // Both directions: the result is the sum's own body, not a sub- or supertype.
    let _ = ctx.require_sub(&expected, &recorded, &at);
    let _ = ctx.require_sub(&recorded, &expected, &at);
}

/// Run the post-inference structural type-check over `expr`, a tree of a program declaring
/// `instances`, in `mode`, keeping the node each error was raised at.
///
/// Drives the shared per-node typing rules in Check mode over a throwaway
/// clone — the rules need `&mut Expr` for inference's in-place type writes, but
/// Check reads the recorded types and discards the clone, so callers keep their
/// `&Expr`. Returns every discovered error.
///
/// The scratch copy **preserves ids**: it is never installed anywhere, so
/// nothing can observe two nodes at one identity, and the blame ids the rules
/// record name the caller's real nodes rather than scratch ones nobody can
/// resolve.
///
/// Cost note: the full-tree clone makes each call O(tree), the order of the walk it
/// feeds, and every pipeline check (`typecheck`, `typecheck_planned`,
/// `check_pre_channelize`) runs once per pipeline stage. The clone exists because
/// the shared per-node rules take `&mut Expr` for inference's in-place type writes
/// while Check needs nothing but reads; splitting the rules' slot access — a `&mut`
/// writer in Infer mode, a reader in Check mode — removes it rather than making it
/// cheaper.
pub(crate) fn check(
    expr: &Expr,
    instances: &Rc<InstanceTable>,
    mode: CheckMode,
) -> Result<(), Vec<LocatedInferError>> {
    check_against(expr, None, instances, mode)
}

/// [`check`] of a tree declaring no instance of its own, against `std`'s instances lowered afresh
/// ([`crate::ccl::lower::std_instances`]), in [`CheckMode::Full`].
#[cfg(test)]
pub(crate) fn check_against_std(expr: &Expr) -> Result<(), Vec<LocatedInferError>> {
    check(
        expr,
        &Rc::new(crate::ccl::lower::std_instances()),
        CheckMode::Full,
    )
}

/// [`check`] against the types of the registered data sources, which verifies each
/// projected source's recorded type and raises `MissingField` where a path has no field.
pub(crate) fn check_against(
    expr: &Expr,
    sources: Option<&HashMap<String, Type>>,
    instances: &Rc<InstanceTable>,
    mode: CheckMode,
) -> Result<(), Vec<LocatedInferError>> {
    check_under(expr, sources, &BTreeSet::new(), instances, mode)
}

/// [`check`] of a term that stands under binders outside it: every name the term reads
/// free, in a type slot or as a value, is in scope for the whole term.
///
/// A variable a rule mints carries the scope's telescope, and a bound recorded on it may name
/// only that telescope's binders (`enforce_bound_scope`). A term that reads a binder of the
/// program around it records such bounds: a key function filtering a collection `ys` bound
/// outside it gives its comprehension the type `{0..𝑛 | __elem ▷ ys ▷ 𝑝}`. This check does not
/// verify the fragment's placement: the closed post-planning check does, `typecheck_planned` at
/// the "post-planning" `settle` in `context.rs`, where a name that escaped its binder into a type
/// trips `enforce_bound_scope` (a panic in release builds too), and `assert_well_scoped` does in
/// debug builds. The names extend only the telescope, not the refinement check's assumptions: the
/// rule for a variable reads its recorded type.
pub(crate) fn check_fragment(
    expr: &Expr,
    instances: &Rc<InstanceTable>,
    mode: CheckMode,
) -> Result<(), Vec<LocatedInferError>> {
    let outer = crate::ccl::free_names::names(expr, crate::ccl::free_names::EVERY_READ);
    check_under(expr, None, &outer, instances, mode)
}

/// [`check_against`] with the binders `outer` in scope around `expr`.
fn check_under(
    expr: &Expr,
    sources: Option<&HashMap<String, Type>>,
    outer: &BTreeSet<Name>,
    instances: &Rc<InstanceTable>,
    mode: CheckMode,
) -> Result<(), Vec<LocatedInferError>> {
    // The walk opens a type's binders to reach the predicates beneath them, once per node
    // that carries the type, so one memo keeps each opened predicate one allocation and
    // `checked_predicates` checks it once.
    crate::ccl::subst::with_conversion_memo(|| {
        check_memoized(expr, sources, outer, instances, mode)
    })
}

/// The names the type slots of `expr` and of the terms below it read free, and the names the
/// definitions of the transparent `let`s binding those read, in turn: a type with a binder's
/// definition discharged reads what the definition reads. The binders of `expr`'s root `let`
/// chain are among them: planning binds there the definitions types hold, whose terms read the
/// binder where the types hold the definition (`planning::held::bind_reads`), so a type a term
/// derives reads it.
fn type_read_names(expr: &Expr) -> std::collections::HashSet<Name> {
    fn go<'e>(
        e: &'e Expr,
        out: &mut std::collections::HashSet<Name>,
        lets: &mut HashMap<Name, &'e Expr>,
    ) {
        e.walk_type_slots(|t| out.extend(crate::ccl::subst::type_free_vars(t)));
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &e.node
            && binding.transparency == BindingTransparency::Transparent
        {
            lets.insert(binding.name.clone(), bound_expr);
        }
        e.walk_children(|c| go(c, out, lets));
    }
    let mut out = std::collections::HashSet::new();
    let mut lets = HashMap::new();
    go(expr, &mut out, &mut lets);
    let mut root = expr;
    while let TypedExprNode::Let { binding, body, .. } = &root.node {
        out.insert(binding.name.clone());
        root = body;
    }
    let mut pending: Vec<Name> = out.iter().cloned().collect();
    while let Some(n) = pending.pop() {
        if let Some(definition) = lets.get(&n) {
            for read in crate::ccl::ccl_utils::free_names(definition) {
                if out.insert(read.clone()) {
                    pending.push(read);
                }
            }
        }
    }
    out
}

fn check_memoized(
    expr: &Expr,
    sources: Option<&HashMap<String, Type>>,
    outer: &BTreeSet<Name>,
    instances: &Rc<InstanceTable>,
    mode: CheckMode,
) -> Result<(), Vec<LocatedInferError>> {
    let mut cloned = expr.clone_preserving_ids();
    let mut ctx = CheckCtx::new(Solver::new(), cloned.node_id(), Rc::clone(instances), mode);
    ctx.sources = sources.cloned();
    ctx.root_cells = crate::ccl::place::root_cells(expr);
    for name in outer {
        ctx.telescope = ctx.telescope.extended(name.clone());
    }
    ctx.type_read_names = type_read_names(&cloned);
    // Most rules *accumulate* into `ctx.errors` (see `require_sub`) so the walk keeps
    // going and reports everything it can. But a few propagate instead —
    // `emit_case`'s `EmptyCase`, `emit_node`'s `UnboundVariable` — so the returned
    // `Err` is collected rather than dropped. Discarding it meant a rule that
    // reported the only way it could was reporting into the void: an empty `Case`
    // reaching here was silently accepted, and any future rule that returns instead
    // of accumulating would join it.
    let opaque = crate::ccl::infer_var::body_opaque_binders(&cloned);
    let checked =
        Typing::under_opaque_binders(&mut ctx, &opaque, |ctx| check_node(&mut cloned, ctx));
    if let Err(e) = checked {
        ctx.errors.push(e);
    }
    if ctx.errors.is_empty() {
        Ok(())
    } else {
        // Check is a run of its own, and closes what it hands back as every run does.
        let memo = crate::ccl::ccl_utils::PredMemo::replacing();
        let mut closer = super::solve::Closer::new(&memo);
        for error in &mut ctx.errors {
            closer.error(error);
        }
        Err(ctx.errors)
    }
}

/// The parameter types of `function`, a function of a dependent parameter list, at the arguments
/// of `argument`, its call's argument list: each parameter's type with the parameters before it
/// at the arguments before it. `None` for any other function.
fn parameters_at_arguments(
    solver: &mut Solver,
    function: &Type,
    argument: &Expr,
) -> Option<Vec<Type>> {
    let Type::Fun {
        binder: crate::ccl::FunBinder::Parameters(_),
        domain,
        ..
    } = function.peel_refinements()
    else {
        return None;
    };
    let domain = domain.lets_distributed();
    let Type::DepTuple(components) = domain.peel_refinements() else {
        return None;
    };
    let _mint = provenance::enter(
        argument.node_id(),
        "check.argument_list_parameters",
        provenance::Nature::Machinery,
    );
    let passed = crate::ccl::ccl_utils::predicate_term(solver, argument);
    Some(
        (0..components.len())
            .map(|k| {
                domain
                    .component_type_in(solver, k, |j, _| super::context::list_component(&passed, j))
                    .expect("a component of the parameter list")
            })
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::Occurrence;
    use crate::ccl::{BinOpKind, CompareKind, Lit, Refinement, TypedExpr};
    use std::rc::Rc;

    /// `{Int | p}` over the predicate `__elem <op> rhs`.
    fn refined(op: CompareKind, rhs: TypedExpr) -> Type {
        let predicate = TypedExpr::binop(
            TypedExpr::var(Name::elem()).with_ty(prim(BaseType::Int)),
            BinOpKind::Compare(op),
            rhs,
        )
        .with_ty(prim(BaseType::Bool));
        Type::refined_one(
            prim(BaseType::Int),
            Refinement::born(crate::ccl::ty::HeldTerm::new(predicate)),
        )
    }

    /// `(a : Int) × {Int | __elem == a}`: component 1 reads component 0.
    fn reads_its_first_component(solver: &mut Solver) -> Type {
        let a = Name::fresh("a");
        Type::dep_tuple_in(
            solver,
            vec![
                (Some(a.clone()), prim(BaseType::Int)),
                (
                    None,
                    refined(
                        CompareKind::Equals,
                        TypedExpr::var(a).with_ty(prim(BaseType::Int)),
                    ),
                ),
            ],
        )
    }

    /// `.1 : (p : (a : Int) × {Int | __elem == a}) ⇒ {Int | __elem op p.0}`.
    fn dependent_projection(solver: &mut Solver, op: CompareKind) -> TypedExpr {
        let pair = reads_its_first_component(solver);
        let p = Name::fresh("p");
        let p_0 = TypedExpr::apply(
            TypedExpr::var(p.clone()).with_ty(pair.clone()),
            TypedExpr::proj_index(0).with_ty(Type::fun(pair.clone(), prim(BaseType::Int))),
        )
        .with_ty(prim(BaseType::Int));
        TypedExpr::proj_index(1).with_ty(Type::pi_in(solver, p, pair, refined(op, p_0)))
    }

    /// A dependent tuple's component is typed opened at the projected value's earlier
    /// components (`src/ccl/design/type-inference.md`, "Projection"): `.1` out of
    /// `(a : Int) × {Int | __elem == a}` is `{Int | __elem == p.0}`, which is not
    /// `{Int | __elem > p.0}`.
    #[test]
    fn a_dependent_projection_opens_its_component_at_the_earlier_ones() {
        let solver = &mut Solver::new();
        assert_eq!(
            check_against_std(&dependent_projection(solver, CompareKind::Equals)),
            Ok(())
        );
        assert!(
            check_against_std(&dependent_projection(solver, CompareKind::Greater)).is_err(),
            "`.1` equals `p.0`, so it is not greater than it"
        );
    }

    /// A realized conditional is typed as the sum it realizes, each leg the sum's body at one of
    /// its candidates and each candidate a leg's ([`check_realized`]). A leg over a domain no
    /// candidate is, no leg, a candidate with none, and a type that is not a sum are errors.
    #[test]
    fn a_realized_conditional_holds_legs_over_its_sums_candidates() {
        let int = prim(BaseType::Int);
        let sum = Type::sum_over(
            crate::ccl::ty::TypeKind::Enumerated(vec![Type::UIntRange(2), Type::UIntRange(3)]),
            None,
            int.clone(),
        );
        let leg = |n| {
            TypedExpr::var(Name::fresh("xs"))
                .with_ty(Type::data_fun(Type::UIntRange(n), int.clone()))
        };
        let join = |legs| {
            TypedExpr::new(TypedExprNode::Realized {
                legs,
                staged: Rc::new(TypedExpr::var(Name::fresh("c")).with_ty(sum.clone())),
            })
            .with_ty(sum.clone())
        };
        assert_eq!(check_against_std(&join(vec![leg(2), leg(3)])), Ok(()));
        assert!(
            check_against_std(&join(vec![leg(2), leg(4)])).is_err(),
            "`0..4` is not a candidate of the sum"
        );
        assert!(
            check_against_std(&join(vec![])).is_err(),
            "a realized conditional has a leg"
        );
        assert!(
            check_against_std(&join(vec![leg(2)])).is_err(),
            "the candidate `0..3` has no leg, so its rows would be missing"
        );
        let plain = TypedExpr::new(TypedExprNode::Realized {
            legs: vec![leg(2)],
            staged: Rc::new(leg(2)),
        })
        .with_ty(Type::data_fun(Type::UIntRange(2), int.clone()));
        assert!(
            check_against_std(&plain).is_err(),
            "a realized conditional is typed as a sum"
        );
    }

    /// An index past a dependent tuple's last component is reported as one past a plain
    /// tuple's end is, not a panic.
    #[test]
    fn a_projection_past_a_dependent_tuples_end_is_an_error() {
        let solver = &mut Solver::new();
        let pair = reads_its_first_component(solver);
        let past = TypedExpr::proj_index(2).with_ty(Type::fun(pair, prim(BaseType::Int)));
        assert!(check_against_std(&past).is_err());
    }

    /// A refinement deficit is decided in the Γ the walk builds from the tree.
    ///
    /// The argument's `{Int | __elem == a}` matches nothing the parameter demands —
    /// `{Int | __elem >= 0}` is a different predicate — so the structural rule reports a
    /// deficit and the entailment is what admits the call. It holds only given `a >= 0`,
    /// which is the type the enclosing lambda binds `a` at, and reaches the query because
    /// the walk records each binder it enters (`src/ccl/design/type-inference.md`, "The
    /// scope a query runs in").
    #[test]
    fn a_deficit_is_decided_under_the_binders_in_scope() {
        let a = Name::from("a");
        let non_negative = refined(
            CompareKind::GreaterOrEq,
            TypedExpr::lit(Lit::int(0)).with_ty(prim(BaseType::Int)),
        );
        let equals_a = refined(
            CompareKind::Equals,
            TypedExpr::var(a.clone()).with_ty(non_negative.clone()),
        );
        let f = TypedExpr::var(Name::from("f"))
            .with_ty(Type::fun(non_negative.clone(), prim(BaseType::Int)));
        let call = TypedExpr::apply(TypedExpr::var(a.clone()).with_ty(equals_a), f)
            .with_ty(prim(BaseType::Int));
        let tree = TypedExpr::lambda(a, Occurrence::mint(), non_negative, call);

        assert_eq!(
            check_against_std(&tree),
            Ok(()),
            "`__elem == a` entails `__elem >= 0`"
        );
    }

    /// `xs ▷ g`, where `xs` is a function `over` `{Int | __elem > 0}` and `g` takes one `over`
    /// `{Int | __elem < 0}`: neither domain refinement entails the other.
    fn applied_across_unequal_domains(over: fn(Type, Type) -> Type) -> TypedExpr {
        let int = prim(BaseType::Int);
        let zero = || TypedExpr::lit(Lit::int(0)).with_ty(int.clone());
        let xs = TypedExpr::var(Name::fresh("xs"))
            .with_ty(over(refined(CompareKind::Greater, zero()), int.clone()));
        let g = TypedExpr::var(Name::fresh("g")).with_ty(Type::fun(
            over(refined(CompareKind::Less, zero()), int.clone()),
            int.clone(),
        ));
        TypedExpr::apply(xs, g).with_ty(int)
    }

    /// A data function's domain is its data, so after refinement erasure
    /// ([`CheckMode::RefinementBlind`]) a check still compares the filtered domains of two data
    /// functions and rejects unequal ones. The same mismatch between compute function domains
    /// relates by base there, and only [`CheckMode::Full`] rejects it.
    #[test]
    fn a_refinement_blind_check_rejects_unequal_data_function_domains() {
        let check_in = |tree: &TypedExpr, mode| {
            check(
                tree,
                &std::rc::Rc::new(crate::ccl::lower::std_instances()),
                mode,
            )
            .map_err(|errs| errs.len())
        };
        let data = applied_across_unequal_domains(Type::data_fun);
        assert!(check_in(&data, CheckMode::Full).is_err());
        assert!(
            check_in(&data, CheckMode::RefinementBlind).is_err(),
            "the data domains `{{Int | __elem > 0}}` and `{{Int | __elem < 0}}` differ after erasure"
        );
        let compute = applied_across_unequal_domains(Type::fun);
        assert!(check_in(&compute, CheckMode::Full).is_err());
        assert_eq!(
            check_in(&compute, CheckMode::RefinementBlind),
            Ok(()),
            "erasure leaves a compute function's domain unrefined"
        );
    }

    /// Check mode accumulates: it records every failing rule instead of
    /// returning at the first, and each recorded error is blamed on the node
    /// whose rule raised it.
    ///
    /// Two independently ill-typed applications must produce two errors on two
    /// distinct nodes, not one error and an early return.
    #[test]
    fn check_accumulates_one_error_per_failing_node() {
        // Applying a literal is an `ExpectedFunction` failure. Two of them,
        // siblings, so neither can mask the other.
        let bad_a = TypedExpr::apply(TypedExpr::lit(Lit::int(1)), TypedExpr::lit(Lit::int(2)));
        let bad_b = TypedExpr::apply(
            TypedExpr::lit(Lit::String("s".into())),
            TypedExpr::lit(Lit::int(3)),
        );
        let (a_id, b_id) = (bad_a.node_id(), bad_b.node_id());
        let mut tree = TypedExpr::tuple(vec![bad_a, bad_b]);

        let mut ctx = CheckCtx::new(
            Solver::new(),
            tree.node_id(),
            Rc::new(crate::ccl::lower::std_instances()),
            CheckMode::Full,
        );
        let _ = check_node(&mut tree, &mut ctx);

        let blamed: Vec<_> = ctx.errors.iter().map(|e| e.node_id).collect();
        assert!(
            blamed.contains(&a_id) && blamed.contains(&b_id),
            "both failing applications are blamed, got {:?} for errors {:?}",
            blamed,
            ctx.errors
        );
        assert!(
            ctx.errors
                .iter()
                .any(|e| matches!(e.error, InferError::ExpectedFunction { .. })),
            "expected an ExpectedFunction, got {:?}",
            ctx.errors
        );
    }

    /// `strength_over`'s stamped type is checked rather than trusted: its result must be the
    /// operand's collection shape, the same witness included, holding pairs. A result holding
    /// the collection's values alone is reported.
    #[test]
    fn strength_over_is_checked_against_its_collection() {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let collection = Type::sum_over(
            crate::ccl::TypeKind::Enumerated(vec![Type::UIntRange(2)]),
            None,
            int.clone(),
        );
        let keys = collection.domain().expect("a sum is a collection");
        let pairs = Type::fun_like_in(
            solver,
            &collection,
            keys.clone(),
            Type::Tuple(vec![int.clone(), int.clone()]),
        );
        let operand = Type::fun(int.clone(), collection.clone());
        let errors_for = |result: Type| {
            let mut node = Expr::builtin(Builtin::StrengthOver)
                .with_ty(Type::fun(operand.clone(), Type::fun(int.clone(), result)));
            let mut ctx = CheckCtx::new(
                Solver::new(),
                node.node_id(),
                Rc::new(crate::ccl::lower::std_instances()),
                CheckMode::Full,
            );
            let _ = check_node(&mut node, &mut ctx);
            ctx.errors
        };
        let right = errors_for(pairs);
        assert!(
            right.is_empty(),
            "the stamped type is the rule's: {right:?}"
        );
        assert!(
            !errors_for(collection.clone()).is_empty(),
            "a result holding the values alone is reported"
        );
    }

    /// A `strength_over` with a part, `(𝐹, 𝑝)`, pairs each value with `𝑝`'s result, and both
    /// operands read the strength's own input. A result pairing the input whole, or a part
    /// reading another input, is reported.
    #[test]
    fn a_strength_over_with_a_part_pairs_it() {
        let int = Type::Base(BaseType::Int);
        let boolean = Type::Base(BaseType::Bool);
        let input = Type::Tuple(vec![int.clone(), boolean.clone()]);
        let collection = Type::data_fun(Type::UIntRange(2), int.clone());
        let source = Type::fun(input.clone(), collection.clone());
        let pairs_with = |paired: Type| {
            Type::data_fun(Type::UIntRange(2), Type::Tuple(vec![paired, int.clone()]))
        };
        let errors_for = |part: Type, result: Type| {
            let operands = Type::Tuple(vec![source.clone(), part]);
            let mut node = Expr::builtin(Builtin::StrengthOver)
                .with_ty(Type::fun(operands, Type::fun(input.clone(), result)));
            let mut ctx = CheckCtx::new(
                Solver::new(),
                node.node_id(),
                Rc::new(crate::ccl::lower::std_instances()),
                CheckMode::Full,
            );
            let _ = check_node(&mut node, &mut ctx);
            ctx.errors
        };
        let part = Type::fun(input.clone(), boolean.clone());
        let right = errors_for(part.clone(), pairs_with(boolean.clone()));
        assert!(
            right.is_empty(),
            "the stamped type is the rule's: {right:?}"
        );
        assert!(
            !errors_for(part, pairs_with(input.clone())).is_empty(),
            "a result pairing the input whole is reported"
        );
        assert!(
            !errors_for(Type::fun(int.clone(), boolean.clone()), pairs_with(boolean)).is_empty(),
            "a part reading another input is reported"
        );
    }
}
