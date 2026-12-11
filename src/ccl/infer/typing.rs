// ---------------------------------------------------------------------------
// Typing: the structural typing-rule interface
// ---------------------------------------------------------------------------

use crate::ccl::ccl_utils::TermMemo;
use crate::ccl::expr::CallObligation;
use crate::ccl::infer::solver::PolyScheme;
use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::traits::{Assoc, StdTrait, Trait};
use crate::ccl::infer::{InferError, LocatedInferError};
use crate::ccl::provenance::NodeId;
use crate::ccl::{Expr, Name, Type, TypedBinding};

/// How a `let` binds its name over the body ([`Typing::scoped_let`]).
#[derive(Debug)]
pub(super) enum LetScheme {
    /// At its type verbatim, shared by every use.
    Monomorphic,
    /// Generalized: each use instantiates its own copy.
    Generalized {
        /// A declaration whose signature was complete before checking its definition.
        written: Option<PolyScheme>,
        /// Constraints of the definition that depend on a use's types.
        joins: Vec<crate::ccl::ty::TraitRequirement>,
        subtypes: Vec<crate::ccl::ty::SubtypeRequirement>,
    },
    /// Generalized, at a type its failed definition left unconstrained
    /// ([`emit_let`](super::emit::emit_let)). A statement that reads it reports
    /// nothing ([`Typing::recover`]).
    Poisoned,
}

/// What the end of a statement does with the method calls it deferred
/// ([`Typing::close_method_calls`]).
#[derive(Clone, Debug)]
pub(super) enum MethodCallsEnd {
    /// The statement is a generalized definition. An unresolved method whose
    /// receiver is independent of the enclosing scope cannot wait for a use to select it.
    Generalized,
    /// The statement binds nothing generalized, so the program after it may still settle
    /// its receivers: its calls wait with the enclosing definition's.
    Monomorphic,
    /// The statement failed, and its calls report nothing.
    Failed,
}

/// The operations a typing rule needs from its surrounding pass.
///
/// Each per-node rule (`emit_apply`, `emit_let`, …) is written once against
/// this interface and run in two modes: **Emit** (type inference proper —
/// mints fresh inference vars and accumulates `constrain_subtype` bounds that
/// a later coalesce pass solves) and, in a later step, **Check** (a
/// post-inference structural re-validation over fully-resolved types). Sharing
/// the rule body keeps each node's typing rule in exactly one place rather
/// than duplicated across the two passes.
///
/// Implemented by [`InferCtx`](super::context::InferCtx) (Emit)
/// and [`CheckCtx`](super::check::CheckCtx) (Check).
pub(super) trait Typing: crate::ccl::infer_var::TelescopeWalk + Sized {
    /// The node whose typing rule is currently running — the blame for any error
    /// raised under it. Emit maintains it in
    /// [`emit_node`](super::emit::emit_node), Check in `check_node`; both set it
    /// on entry to a node's rule and restore it on exit, error path included.
    fn current_node(&self) -> NodeId;

    /// Emit one statement's definition or initializer under its ownership. Check retains
    /// the already typed tree and does not collect recovery ownership.
    fn in_statement<R>(&mut self, _statement: NodeId, f: impl FnOnce(&mut Self) -> R) -> R {
        f(self)
    }

    fn check_definition_requirements(
        &mut self,
        emit: impl FnOnce(&mut Self) -> Result<(LetScheme, bool), LocatedInferError>,
    ) -> Result<(LetScheme, bool), LocatedInferError> {
        emit(self)
    }

    /// Raise `error`, blamed on the node whose rule is running.
    ///
    /// Inference's way to build a [`LocatedInferError`], which has no unlocated
    /// state to represent: an inference error cannot be constructed without the
    /// node it belongs to. Attribution happens at the
    /// raise site rather than on the unwind, so it does not depend on a pass
    /// being fail-fast — an accumulating pass gets the same per-error blame for
    /// free (this is how the coalesce walk and Check mode both get theirs).
    fn raise(&self, error: InferError) -> LocatedInferError {
        LocatedInferError::new(error, self.current_node())
    }

    /// Record `error` and continue past the statement that raised it, or return
    /// it to stop.
    ///
    /// A statement is a `let` definition, a `:=` initializer or an expression
    /// statement, and the rule that types its continuation is the one that
    /// recovers ([`emit_let`](super::emit::emit_let),
    /// [`emit_mut_decl`](super::emit::emit_mut_decl),
    /// [`emit_expr_stmt`](super::emit::emit_expr_stmt)). Emit records the error,
    /// so a program's statements are typed and reported independently. Check
    /// returns it: Check's own rules already record and continue (its
    /// `require_sub`), and an error one of them returns ends the walk, as it did
    /// before statements recovered.
    ///
    /// `reads_before` is [`Self::poisoned_reads`] taken as the statement began.
    /// Emit drops the error of a statement that has read a
    /// [poisoned](LetScheme::Poisoned) binding since: such a statement fails
    /// because the binding's definition did, which has already been reported.
    /// Emit records the failure node even when its diagnostic is suppressed. Its owner
    /// is the statement being emitted when that node was visited or the error recovered.
    fn recover(
        &mut self,
        error: LocatedInferError,
        reads_before: usize,
    ) -> Result<(), LocatedInferError>;

    /// Pass over a statement whose expression is the [`Error`](crate::ccl::TypedExprNode::Error)
    /// stand-in for one that failed in an earlier run ([`super::run_with_params`]): it is
    /// typed as a failed statement is, reporting nothing, and counts toward
    /// [`Self::recoveries`]. Check runs only on a tree that typed, which holds no stand-in.
    fn stand_in(&mut self);

    /// How many uses of a [poisoned](LetScheme::Poisoned) binding emission has
    /// resolved so far. Check resolves no names, so it answers `0`.
    fn poisoned_reads(&self) -> usize;

    /// Whether `name` is bound where the current node stands, which a method call asks of
    /// each candidate's binding before it takes one ([`crate::ccl::MethodCandidate`]). Check
    /// resolves no method calls, so it answers `false`.
    fn binds(&self, name: &Name) -> bool;

    /// Whether `name` is a place variable, a declared `Mut` or `Feed` or a parameter that
    /// borrows, which a borrow of a path from it asks before the path is typed. Check meets no
    /// such borrow, since emission refuses it, so it answers `false`.
    fn binds_place(&self, name: &Name) -> bool;

    fn is_root_cell(&self, name: &Name) -> bool;

    /// How many errors emission has recovered from so far ([`Self::recover`]), reported
    /// or not. A statement recovered from leaves its nodes untyped. Check returns the
    /// error rather than recovering, so it answers `0`.
    fn recoveries(&self) -> usize;

    /// Obtain the type of a child sub-expression. In Emit mode this recurses
    /// via [`emit_node`](super::emit::emit_node), emitting the child's
    /// constraints and writing its inferred type onto the child node.
    fn subexpr(&mut self, child: &mut Expr) -> Result<Type, LocatedInferError>;

    /// [`Self::subexpr`] in a position that reads `child`'s value where `reads` holds. A `let`
    /// passes the read on to its body ([`emit_let`](super::emit::emit_let)), so it reaches the
    /// mention whose value the position reads, which records the read while it is under emission
    /// ([`Self::record_read`]). Check records no read.
    fn subexpr_reading(
        &mut self,
        child: &mut Expr,
        _reads: bool,
    ) -> Result<Type, LocatedInferError> {
        self.subexpr(child)
    }

    fn subexpr_ascribed(
        &mut self,
        child: &mut Expr,
        reads: bool,
        _annotation: &Type,
    ) -> Result<Type, LocatedInferError> {
        self.subexpr_reading(child, reads)
    }

    /// A referenced scheme's premises can fail at the use or when all its
    /// operand types have arrived. Report either failure at the annotation.
    fn ascription_error(
        &self,
        _rhs: &Expr,
        _binding: &TypedBinding,
        error: LocatedInferError,
    ) -> LocatedInferError {
        error
    }

    fn requirements_read_argument(&self, _function: &Expr) -> bool {
        false
    }

    fn subexpr_callee(
        &mut self,
        function: &mut Expr,
        _argument: &Expr,
    ) -> Result<Type, LocatedInferError> {
        let ty = self.subexpr_reading(function, true)?;
        Ok(self.read_value_type(&ty))
    }

    fn read_value_type(&self, ty: &Type) -> Type {
        ty.read_value_type().clone()
    }

    /// Type an applied `unbox` at the argument's known collection type.
    fn unbox_at(&mut self, _function: &mut Expr, _argument: &Expr, _ty: &Type) -> Option<Type> {
        None
    }

    /// Whether a collection's own type answers an implicit `Iterable::elements` call.
    fn iterates_itself(&self, _ty: &Type) -> bool {
        false
    }

    fn prepare_place_read(
        &mut self,
        _parameter: &TypedBinding,
        _ty: &Type,
    ) -> Result<(), LocatedInferError> {
        Ok(())
    }

    /// The solver of this typing run: what is recorded on the variables it mints.
    fn solver(&mut self) -> &mut Solver;

    /// A fresh existential type variable at the current level.
    fn fresh(&mut self) -> Type;

    fn fresh_join(&mut self) -> Type {
        self.fresh()
    }

    fn record_join_operand(&mut self, _join: &Type, _operand: &Type, _scoped: bool) {}

    fn join_result(&mut self, join: Type) -> Type {
        join
    }

    /// The active argument for a declared ordinary type parameter. A fully typed
    /// tree has already substituted its parameters.
    fn type_parameter_argument(&self, _id: crate::ccl::ty::TypeParamId) -> Option<Type> {
        None
    }

    /// A fresh variable for a **part** of a function of kind `kind`, placed under the witness
    /// binders that kind may have ([`crate::ccl::InferVar::may_name_witness`]).
    fn fresh_part(&mut self, kind: &crate::ccl::ty::FunKind) -> Type {
        let t = self.fresh();
        crate::ccl::InferVar::place_parts_under(self.solver(), &t, kind);
        t
    }

    /// The memo that keeps refinement-predicate `Rc` sharing across this whole
    /// emit/check walk. Both modes rebuild every predicate they type
    /// ([`emit_bare_predicate`](super::emit)), so both need it; it lives on the
    /// ctx because that is the only thing scoped to the pass rather than a node.
    fn pred_memo(&self) -> TermMemo;

    /// Instantiate a polymorphic operator scheme at the current level.
    fn instantiate(&mut self, scheme: &PolyScheme) -> Type;

    /// Type an operator whose signature is a **trait** rather than a fixed scheme —
    /// arithmetic, comparison, and negation. Returns the operator's result type.
    ///
    /// Arity is whatever `operands` says, so this serves the unary and binary
    /// operators alike. The operand types enter *verbatim*, refinements included:
    /// the rule mints one unrelated variable per operand, records `operandᵢ <: 𝐴ᵢ`,
    /// and states the obligation. Refinements therefore cannot leak onto the result
    /// the way they do through a shared variable — not because they are stripped, but
    /// because nothing the result depends on is shared with an operand.
    ///
    /// `assoc` is the association the caller wants back, if any. `None` records a
    /// pure requirement and yields nothing — which is what an operator whose result
    /// is fixed (`==`) or supplied by its own scheme (`max`) needs.
    ///
    /// The two modes differ in *when* the requirement can be decided, which is the
    /// whole reason this is a `Typing` method rather than a shared rule body. Emit's
    /// operands are usually still unresolved variables, so it records an obligation
    /// that discharges as bounds arrive. Check runs after inference on concrete
    /// types, so it decides immediately.
    ///
    /// Also gives back the obligation recorded, for the operator's node to hold; Check
    /// records none.
    fn require_trait(
        &mut self,
        trait_: Trait,
        operator_node_id: NodeId,
        operand_types: &[&Type],
        assoc: Option<Assoc>,
        at: &dyn Fn() -> String,
    ) -> Result<(Option<Type>, CallObligation), LocatedInferError>;

    /// The trait `std` declares as `named`, in the program being typed.
    fn std_trait(&self, named: StdTrait) -> Trait;

    /// Require `std::txn::Realm(realm)` of a cell's or a block's realm, the default realm's
    /// included. `at` names the cell or the block, the subject of a failed obligation's message.
    /// Check reads the realm inference already established.
    fn require_realm(
        &mut self,
        _realm: &Type,
        _node: NodeId,
        _at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        Ok(())
    }

    /// [`require_trait`](Self::require_trait) for an operator whose result is the associated
    /// type `assoc` refined by a predicate built from its operands: the type deposited there
    /// is refined by `refinement` applied to `operand_exprs`, as `^+`'s result is.
    #[allow(clippy::too_many_arguments)]
    fn require_trait_refined(
        &mut self,
        trait_: Trait,
        operator_node_id: NodeId,
        operand_types: &[&Type],
        operand_exprs: &[&Expr],
        assoc: Assoc,
        refinement: crate::ccl::RefinementTemplate,
        at: &dyn Fn() -> String,
    ) -> Result<(Type, CallObligation), LocatedInferError>;

    /// Normalize a user annotation / binder type into a solver-ready `Type`
    /// (holes → fresh vars; refinements kept). See
    /// [`InferCtx::normalize_annotation`](super::context::InferCtx::normalize_annotation).
    fn normalize(&mut self, ann: &Type) -> Type;

    /// Normalize a function kind lowering wrote, as [`Self::normalize`] normalizes a function
    /// annotation's: what a cast's target states.
    fn normalize_fun_kind(&mut self, fun_kind: &crate::ccl::ty::FunKind)
    -> crate::ccl::ty::FunKind;

    /// Prepare the term binders of a source annotation before making its types live.
    /// Emission gives a copy of a written type its own binders. Check retains the
    /// binders of an already checked annotation.
    fn freshen_written_binders(&mut self, _ty: &mut Type) {}

    /// Emit constraints for any refinement predicate carried on a binder/param
    /// annotation, so a **fresh bare** predicate (`{D | __elem …}` from lowering —
    /// e.g. `groupby`'s `{K | __elem ∈ (c ≫ key)}`) gets its sub-terms typed in
    /// the enclosing scope. **Emit** does the work; **Check** is a no-op — it
    /// trusts the already-resolved predicate, and re-emitting would both duplicate
    /// work and mistype planning-produced *function* predicates (`D ⇒ Bool`, from
    /// `restrict`/`iterate`) as bare `__elem`-Bool ones. Mirrors the Emit-only
    /// node-annotation predicate handling in [`emit_node`](super::emit::emit_node).
    fn type_annotation_predicates(&mut self, ty: &mut Type) -> Result<(), LocatedInferError>;

    /// Check a term held by a type before its local binders leave scope.
    fn type_term(&mut self, term: &mut Expr) -> Result<Type, LocatedInferError> {
        self.subexpr(term)
    }

    /// Check each argument against its index domain while the binders are in scope.
    /// Only an inferred family replaces the application with its value.
    fn apply_written_family(
        &mut self,
        _app: &crate::ccl::ty::FamilyApp,
    ) -> Result<Option<Type>, LocatedInferError> {
        Ok(None)
    }

    /// Check a predicate held by a type. A written predicate can require capabilities
    /// and must cause nothing. Check records no capabilities.
    fn in_type_predicate<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R
    where
        Self: Sized,
    {
        f(self)
    }

    /// The type a refinement's element is bound at while its predicate is typed:
    /// `base` with each declared type parameter replaced by the one the open `Poly`
    /// minted for it, since only an opened parameter may reach the solver
    /// (`src/ccl/design/type-parameters.md`, "Representation").
    fn refinement_domain(&self, base: &Type) -> Type;

    /// Open a `let`'s polymorphic annotation before its right-hand side is
    /// emitted: mint an opened [`Type::Param`] for each parameter the `Poly`
    /// declares, at the current level and over its normalized bound, which
    /// normalization then puts in place of the declared one until
    /// [`close_poly`](Self::close_poly) (`src/ccl/design/type-parameters.md`,
    /// "Checking a binding against a polymorphic type"). Returns the `Poly` opened:
    /// its parameters the opened ones, and its `requires` clause normalized, the
    /// assumptions the right-hand side is emitted under. Called inside
    /// [`in_let_rhs`](Self::in_let_rhs), so a parameter sits at the level of the
    /// right-hand side's own variables. Check never meets a `Poly`: none survives
    /// inference.
    ///
    /// Each bound's refinement predicates are typed here, before it is normalized
    /// into its parameter, as [`type_annotation_predicates`](Self::type_annotation_predicates)
    /// types any annotation's: a use instantiates the bound, and an untyped predicate
    /// would reach the post-inference wall with its variables unresolved. Every
    /// parameter is opened even when a predicate fails, so
    /// [`close_poly`](Self::close_poly) closes what this opened.
    fn open_poly(
        &mut self,
        poly: &crate::ccl::ty::PolyType,
    ) -> Result<crate::ccl::ty::PolyType, LocatedInferError>;

    /// Prepare a complete declaration before constraints from the initializer can
    /// enter it. A partial annotation generalizes after completion. Both use
    /// `bind_poly_annotation` to check the initializer.
    fn written_scheme(
        &mut self,
        _poly: &mut crate::ccl::ty::PolyType,
        _rhs: &Expr,
    ) -> Option<PolyScheme> {
        None
    }

    /// Run `f` with `assumptions` in scope: every trait obligation minted meanwhile
    /// takes those about its trait as rows beside its instances. Check mints none.
    fn with_assumptions<R>(
        &mut self,
        assumptions: &[std::rc::Rc<crate::ccl::ty::TraitRequirement>],
        f: impl FnOnce(&mut Self) -> R,
    ) -> R
    where
        Self: Sized;

    fn require_lookup_key(
        &mut self,
        app: &crate::ccl::ty::FamilyApp,
        key_type: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError> {
        let Some((collection, _)) = app.lookup_arguments() else {
            return Ok(());
        };
        if super::solver::constrain::scoped_family_bound_at(self.solver(), app).is_some() {
            return Ok(());
        }
        let keys = Type::CollectionProjection(crate::ccl::ty::CollectionProjection::keys(
            std::rc::Rc::clone(collection),
        ));
        self.require_sub(key_type, &keys, at)
    }

    fn with_signature<R>(
        &mut self,
        poly: Option<&crate::ccl::ty::PolyType>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R
    where
        Self: Sized,
    {
        self.with_assumptions(poly.map_or(&[][..], |p| &p.requires), f)
    }

    fn with_argument_assumptions<R>(
        &mut self,
        _binder: &crate::ccl::FunBinder,
        _domain: impl FnOnce() -> Type,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        f(self)
    }

    /// Close the innermost `Poly` after checking its definition. A complete definition
    /// settles its deferred trait answers. A failed definition discards them
    /// (`src/ccl/design/type-parameters.md`, "Obligations under assumptions").
    fn close_poly(
        &mut self,
        poly: &crate::ccl::ty::PolyType,
        complete: bool,
    ) -> Result<(), LocatedInferError>;

    /// Run `f` with the demand of every edge it draws stated at `origin`, when there is
    /// one, rather than at the node under emission: a type parameter's bound or a
    /// requirement, written in a `Poly` and checked at a use
    /// (`src/ccl/design/diagnostics.md`, "Secondary labels"). Check draws no edge a label
    /// is read from, and runs `f` unchanged.
    fn with_demand_at<R>(
        &mut self,
        origin: Option<crate::ccl::infer_var::Origin>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R;

    /// Run `f` with the value side of its edges attributed to `origin`.
    fn with_value_at<R>(
        &mut self,
        origin: crate::ccl::infer_var::Origin,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R;

    /// Require `sub <: sup`. `at` lazily produces an error-context label,
    /// invoked only on failure.
    fn require_sub(
        &mut self,
        sub: &Type,
        sup: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError>;

    /// Run `f` with `name: ty` bound *monomorphically* in the lexical scope
    /// (lambda params, pattern/loop binders), restoring the scope afterward on
    /// both the success and error paths.
    ///
    /// Emit resolves a name against this scope; Check does not — its entry is
    /// what a refinement query under the binder assumes about the name
    /// (`src/ccl/design/type-inference.md`, "The scope a query runs in").
    fn scoped<R>(&mut self, name: &Name, ty: &Type, f: impl FnOnce(&mut Self) -> R) -> R
    where
        Self: Sized;

    /// Check a body for every value supplied to it. A constraint can
    /// leave this input's scope before the body's own result does.
    fn scoped_input<R>(&mut self, name: &Name, ty: &Type, f: impl FnOnce(&mut Self) -> R) -> R
    where
        Self: Sized,
    {
        self.scoped(name, ty, f)
    }

    /// Run `f` with the binder of the type `let` `held` in scope, at its definition's type: a term
    /// the `let` is around reads it as it reads a term's binder. Check also compares under the
    /// definition, as it does in the `let`'s body.
    fn scoped_type_let<R>(
        &mut self,
        held: &crate::ccl::ty::TypeLet,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R
    where
        Self: Sized,
    {
        self.scoped(&held.name, &held.definition.ty, f)
    }

    /// Run `f` over a function body, or a run's top level, with the opaque binders it binds
    /// entered ([`crate::ccl::infer_var::body_opaque_binders`]). A type crossing one of them keeps
    /// its name, as it crosses the opaque binder's own `let`.
    fn under_opaque_binders<R>(&mut self, names: &[Name], f: impl FnOnce(&mut Self) -> R) -> R {
        self.under_binders(names, f)
    }

    /// Run `f` with `facts` holding in the scope, in addition to those already there: what a
    /// refinement query under them assumes ([`ScopeEnv::facts`]). A `match` arm's facts about
    /// the value it matched are the case (`src/ccl/design/type-inference.md`, "Arm facts").
    ///
    /// [`ScopeEnv::facts`]: crate::ccl::infer::solver::smt::ScopeEnv::facts
    fn assuming<R>(&mut self, facts: Vec<Expr>, f: impl FnOnce(&mut Self) -> R) -> R
    where
        Self: Sized;

    /// Run `f` with every read of `name` typed at its type refined by `refinements`: a
    /// `match` arm's narrowing of the value it matched (`src/ccl/design/type-inference.md`,
    /// "Arm facts"). Check reads the type inference recorded on each read, so it narrows
    /// nothing itself.
    fn narrowing<R>(
        &mut self,
        name: &Name,
        refinements: Vec<crate::ccl::Refinement>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R
    where
        Self: Sized,
    {
        let _ = (name, refinements);
        f(self)
    }

    /// Whether the scope's binders and facts, with `facts` added, are contradictory: whether
    /// no value reaches a position where `facts` hold. An arm of a `match` the value's
    /// refinement rules out is such a position (`src/ccl/design/type-inference.md`,
    /// "Unreachable arms").
    ///
    /// `recorded` is whether the `Case` records the arm as refuted. A derivation that decides
    /// no refinement answers it in place of a proof.
    fn refutes(&mut self, facts: Vec<Expr>, recorded: bool) -> bool;

    /// Enter one parameter of the lambda whose parameters `group` names, the first of them:
    /// a contribution through any parameter crosses the whole signature. Ordinary lexical
    /// binders use `scoped` directly.
    fn scoped_parameter<R>(
        &mut self,
        parameter: &TypedBinding,
        _group: &Name,
        ty: &Type,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R
    where
        Self: Sized,
    {
        self.scoped_input(&parameter.name, ty, f)
    }

    /// `ty`, a morphism reached with an input of type `incoming`, instantiated for it where
    /// it is a generalized type (`src/ccl/design/type-parameters.md`, "Generalized types").
    /// Emission runs before any pass lifts a use, so it meets none.
    fn instantiate_generalized(&mut self, ty: &Type, incoming: &Type) -> Type {
        let _ = incoming;
        ty.clone()
    }

    /// `ty`, a generalized type its input left generic, at its body, its parameters standing for
    /// any type; the parameters are kept, for the chain's type to quantify over
    /// ([`Self::requantify_opened`]). Emission meets no generalized type.
    fn open_generic(&mut self, ty: Type) -> Type {
        ty
    }

    /// `ty` quantified over the parameters [`Self::open_generic`] opened that it still reads.
    fn requantify_opened(&mut self, ty: Type) -> Type {
        ty
    }

    /// [`Self::scoped`] for a mutable variable's binder, `name := …`. Emit also records that
    /// a contribution crossing the binder keeps its name: a mutable variable is one variable,
    /// not a binder taking a value per iteration or call, and no type names it
    /// ([`InferCtx::require_contribution`](super::context::InferCtx::require_contribution)).
    fn scoped_mut<R>(&mut self, name: &Name, ty: &Type, f: impl FnOnce(&mut Self) -> R) -> R
    where
        Self: Sized,
    {
        self.scoped(name, ty, f)
    }

    /// Run `f` as a function body, and answer the capabilities its function type states
    /// (`src/ccl/design/type-inference.md`, "Capability variables"). Emit collects them on a
    /// fresh variable. Check reads them off `recorded`, the type inference wrote.
    fn function_body<R>(
        &mut self,
        recorded: &Type,
        _binder: &crate::ccl::FunBinder,
        f: impl FnOnce(&mut Self) -> Result<R, LocatedInferError>,
    ) -> Result<(R, crate::ccl::capabilities::Capabilities), LocatedInferError>
    where
        Self: Sized,
    {
        let capabilities = match recorded {
            Type::Fun { capabilities, .. } => capabilities.clone(),
            _ => crate::ccl::capabilities::Capabilities::none(),
        };
        Ok((f(self)?, capabilities))
    }

    /// The capabilities of the composition of `parts`, a chain whose own type is `recorded`.
    /// Emit collects the parts' on a fresh variable, settled by the chain's kind as a
    /// function body's are; Check reads them off `recorded`.
    fn composed_capabilities(
        &mut self,
        recorded: &Type,
        _parts: &[Type],
    ) -> crate::ccl::capabilities::Capabilities {
        match recorded {
            Type::Fun { capabilities, .. } => capabilities.clone(),
            _ => crate::ccl::capabilities::Capabilities::none(),
        }
    }

    /// Note the type a function body of the node being emitted results in: a function it
    /// returns may not require or cause anything naming a variable the body binds, which it
    /// would outlive. Check notes nothing.
    fn note_result(&mut self, _ty: &Type, _returned: NodeId) {}

    /// Note that a write (or, with `appends`, an append) of the node being emitted hands a
    /// value of type `ty` to `target`: a function the value holds may not require or cause
    /// anything naming a variable whose scope ends before `target`'s. The value's type, not the
    /// target's: a capability naming a variable stops at a capability variable minted outside
    /// its scope, which the target's are. Check notes nothing.
    fn note_handed_out(&mut self, _target: &Name, _ty: &Type, _appends: bool) {}

    /// How many links of associated effect types wait on their obligations
    /// ([`InferCtx::settle_effect_links`](super::context::InferCtx::settle_effect_links)).
    /// Check links none.
    fn pending_effect_links(&self) -> usize {
        0
    }

    /// Settle the links minted since `start` was [`pending_effect_links`]
    /// (Self::pending_effect_links), a definition of type `scheme` generalizing: one whose
    /// obligation is answered is settled, one whose obligation the scheme carries is left to
    /// each use as a member of the requirement the scheme states, and any other takes what
    /// every instance still answering it does.
    fn settle_effect_links_since(&mut self, _start: usize, _scheme: &Type) {}

    /// Note a generalized definition of type `ty`, annotated `written`: a `def` whose
    /// `requires` clause is an upper bound has its inferred trait requirements checked
    /// against the clause once emission is complete. Check notes nothing.
    fn note_definition(&mut self, _ty: &Type, _definition: &Expr) {}

    /// Refuse a written clause naming a variable that is not one of the kind it takes in
    /// scope: a mutable variable for `Write` and `Read`, a feed for `Append`. Check has refused
    /// nothing by then.
    fn check_written(
        &mut self,
        _effects: &crate::ccl::capabilities::Capabilities,
        _binder: &crate::ccl::FunBinder,
    ) -> Result<(), LocatedInferError> {
        Ok(())
    }

    fn check_clause_arguments(
        &mut self,
        _param: &crate::ccl::capabilities::ClauseParam,
        _references: &[(Option<&Name>, Name)],
        _binders: &[(Option<Name>, Type)],
    ) -> Result<(), LocatedInferError> {
        Ok(())
    }

    /// Record that the enclosing function body requires or causes `item`. Emit records it on
    /// the body's capability variable; Check reads capabilities off the recorded types and records
    /// nothing.
    fn record_capability(&mut self, _item: crate::ccl::capabilities::Capability) {}

    /// Record that writing `name` requires `Transaction`, when it is a root
    /// cell. Check records nothing.
    fn record_cell_access(&mut self, _name: &Name) {}

    /// Record what reading the mutable variable `name` as a value requires, on the node under
    /// emission, the variable's mention: `Transaction` for a transactional one, and the region
    /// of `Read(name)` its uses select, once they are emitted ([`super::selection`]). Check
    /// records nothing.
    fn record_read(&mut self, _name: &Name) {}

    /// Take the read selection the node with id `operand` yields as it leaves emission, until
    /// [`Self::taken_selection`] ([`super::selection`]). Check follows no reads.
    fn take_selection_from(&mut self, _operand: NodeId) {}

    /// The selection taken since the matching [`Self::take_selection_from`].
    fn taken_selection(&mut self) -> Option<super::selection::Selection> {
        None
    }

    /// Run `f`, which emits the body of a `let` of `binding`, with `binding` a copy of
    /// `selection`, the read selection its right-hand side yielded. Check follows no reads.
    fn with_read_copy<R>(
        &mut self,
        _binding: &TypedBinding,
        _selection: Option<super::selection::Selection>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R
    where
        Self: Sized,
    {
        f(self)
    }

    /// Record a contribution to the feed `name`: `Append(name)`, or `AffectWorld` when `name`
    /// is bound to a sink (`docs/chl-spec.md`, "Output outside the program"). Check records
    /// nothing.
    fn record_append(&mut self, _name: &Name) {}

    /// Note that the `let` of `name` at `node` binds `ty`, for the check that no public
    /// function's type names a variable of its module's own. Check notes nothing.
    fn note_binding(&mut self, _name: &Name, _ty: &Type, _node: NodeId) {}

    /// Record that `name`, just bound at `ty`, is a mutable variable its scope declares
    /// rather than a parameter, whose history would be its argument's.
    fn declare_mutable(
        &mut self,
        _name: &Name,
        _ty: &Type,
        _storage: Option<crate::ccl::StorageKind>,
    ) {
    }

    /// Record that `name`, just bound at `ty` to the `Defer` `defer`, is a feed its scope
    /// declares, and whether lowering marked it a sink binding.
    fn declare_feed(&mut self, _name: &Name, _ty: &Type, _defer: NodeId) {}

    /// Run `f` as the expression of the statement `node`, whose value is discarded. Emit
    /// collects what the expression causes, the enclosing function's own variables included,
    /// so the statement can be refused as inert once inference has settled it; Check runs
    /// `f`.
    fn statement<R>(&mut self, _node: NodeId, f: impl FnOnce(&mut Self) -> R) -> R
    where
        Self: Sized,
    {
        f(self)
    }

    /// Run `f` as the body of the `for` loop `node`. Emit records whether its iterations
    /// interact from their writes and escaping exceptions (`docs/chl-spec.md`, "Ordered loops").
    fn loop_body<R>(
        &mut self,
        _node: NodeId,
        _declared: &std::collections::HashSet<Name>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R
    where
        Self: Sized,
    {
        f(self)
    }

    fn note_data_loop(&mut self, _node: NodeId, _ty: &Type) {}

    /// Require an order where iterations interact, and record any condition the scheme needs.
    fn note_loop_order(
        &mut self,
        _node: NodeId,
        _source: NodeId,
        _iter: &Type,
        _positions: &Type,
    ) -> Result<(), LocatedInferError> {
        Ok(())
    }

    /// The refusal of the ordered loop `node` over the source at `source`, whose positions
    /// `positions` have no order, or `None` to keep the error inference raised. Check keeps
    /// it.
    fn unordered_loop(
        &mut self,
        _node: NodeId,
        _source: NodeId,
        _positions: &Type,
    ) -> Option<LocatedInferError> {
        None
    }

    /// The type a `raise` stands at, `recorded` being the one inference wrote on it. Emit
    /// answers a fresh variable, which only the position's expectation bounds, so the
    /// `raise` adds nothing to a join; Check reads `recorded`.
    fn raise_type(&mut self, recorded: &Type) -> Type {
        recorded.clone()
    }

    /// Record that the enclosing function body raises the exception of type `ty` raised at
    /// `site`. Check records nothing.
    fn record_raise(&mut self, _site: NodeId, _ty: &Type) {}

    /// Run `f` as the body of the `try` at `node`, whose clauses catch the types `catches`:
    /// Emit collects what the body causes on a variable of its own, and the exceptions a
    /// clause catches stop there once inference decides which those are. Check runs `f`.
    fn try_body<R>(&mut self, _node: NodeId, _catches: &[Type], f: impl FnOnce(&mut Self) -> R) -> R
    where
        Self: Sized,
    {
        f(self)
    }

    /// Run `f` as the body of a `with begin():` block, which supplies `Transaction` to
    /// what it calls. A block in value position (`valued`) is not inert when it causes nothing:
    /// its value is the snapshot it reads.
    fn transaction_body<R>(&mut self, _valued: bool, f: impl FnOnce(&mut Self) -> R) -> R
    where
        Self: Sized,
    {
        f(self)
    }

    /// Emit/check a `let` RHS. Emit bumps the polymorphism level so RHS-local
    /// variables become generalizable at the binding site; Check (which trusts
    /// recorded types) runs `f` unchanged.
    fn in_let_rhs<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R
    where
        Self: Sized;

    /// Whether generalizing a `let` bound to `def` would quantify anything —
    /// i.e. the binding is genuinely polymorphic (see
    /// [`should_generalize`](super::context::should_generalize)).
    /// Emit answers from the definition and level; Check always returns `false`
    /// (it never generalizes).
    fn is_generalizable(&mut self, def: &Expr) -> bool;

    fn retain_definition(&mut self, _binding: &TypedBinding, _definition: &Expr) {}

    /// The error a generalized definition named `name` raises on its own, blamed on the
    /// `let` that binds it: its type does not resolve, whatever any use supplies
    /// (`src/ccl/design/type-inference.md`, "Checking a definition alone"). Asked where a
    /// call of it fails, so the definition's error is reported rather than the call's.
    /// Check has none to report.
    fn definition_alone_error(&mut self, name: &Name) -> Option<LocatedInferError>;

    /// After an application passes its argument to the trait function `function`: where the
    /// call's obligation now selects an instance whose functions are a group being emitted,
    /// emit that function first, so the group binds it before the function calling it
    /// (`src/ccl/design/type-inference.md`, "Trait functions"). Check has no group.
    fn bind_instance_function_called(&mut self, _function: &Expr) -> Result<(), LocatedInferError> {
        Ok(())
    }

    /// Defer the method call whose `Method` placeholder is `function` until the type of its
    /// receiver, `receiver`, is known (`src/ccl/design/nominal-types.md`, "Method calls").
    /// Check meets no method call.
    fn defer_method(
        &mut self,
        _function: &mut Expr,
        _receiver: &Type,
    ) -> Result<(), LocatedInferError> {
        unreachable!("only emission meets a method call")
    }

    /// Start collecting the method calls a statement defers: a `let`'s right-hand side, a
    /// `:=` initializer or an expression statement.
    fn open_method_calls(&mut self) {}

    /// Stop collecting the method calls of the statement [`open_method_calls`] began, and
    /// settle them as `end` says, returning an error for each that `end` refuses.
    ///
    /// [`open_method_calls`]: Typing::open_method_calls
    fn close_method_calls(&mut self, _end: MethodCallsEnd) -> Vec<LocatedInferError> {
        Vec::new()
    }

    /// Run `f` with a `let` binding in scope over the body, at the type
    /// `binding.ty` records. Unless `scheme` is [`LetScheme::Monomorphic`], Emit
    /// generalizes that type at the current level into a polymorphic scheme (so
    /// each use site instantiates fresh quantified variables); otherwise it binds
    /// monomorphically (shared). Check ignores `scheme` and binds the name like
    /// any other binder.
    ///
    /// Entering is also where an
    /// [opaque](crate::ccl::BindingTransparency::Opaque) binder's standing fact
    /// is recorded, which is why this takes the whole binding: the fact is what
    /// a query outside the binder's scope reads, and a bound recorded *inside*
    /// it on a variable minted outside already needs the name accounted for
    /// (see [`Telescope`](crate::ccl::infer_var::Telescope)).
    ///
    /// Emit also records a transparent binding's `definition`, `None` for one that did
    /// not type: a contribution to a history declared outside the binding crosses it,
    /// and discharges it
    /// ([`InferCtx::require_contribution`](super::context::InferCtx::require_contribution)).
    fn scoped_let<R>(
        &mut self,
        binding: &TypedBinding,
        definition: Option<&Expr>,
        scheme: LetScheme,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R
    where
        Self: Sized;

    /// Record that `binder` is a loop's variable, ranging over `source`'s values at type
    /// `item`, one per position of type `position`. Emit keeps it for a feed that crosses the
    /// binder, whose channel is keyed by the loop's position, so the binder is `𝑘 ▷ source`
    /// at the key `𝑘` ([`InferCtx::require_feed`](super::context::InferCtx::require_feed)).
    /// `position_binder` is the loop's position, the binder of `λ 𝑟 → (𝑟 ▷ source) ▷ (λ 𝑥 →
    /// body)` or a `for` loop's `position`, which is `𝑘` there. Check trusts the recorded
    /// types and keeps nothing.
    fn note_loop_source(
        &mut self,
        _binder: &Name,
        _position_binder: &Name,
        _source: &Expr,
        _position: &Type,
        _item: &Type,
    ) {
    }

    /// Run `f` inside a transaction block. A feed inside the block is keyed by the item its
    /// transaction ran for, the position of its block's loop, so Emit marks where the block
    /// begins. Check keeps nothing.
    fn in_transaction<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R
    where
        Self: Sized,
    {
        f(self)
    }

    /// The rigid domain name of a newly declared channel. Re-emission can reuse
    /// the name chosen by the call's instance while the declaration's binder is fresh.
    fn channel_domain_name(&mut self, binding: &Name, _at: NodeId) -> Name {
        binding.clone()
    }

    /// Record the places that feed the channel `defer`: each `<<` naming it, each `<<=`
    /// defining it, and each call it is passed to, which could feed it from another. A
    /// channel fed from one place is keyed by the positions of the loops around that place.
    /// Check keeps nothing.
    fn note_feed_places(&mut self, _defer: &Name, _places: Vec<NodeId>) {}

    /// Close a `let` body's type over its binder when lifting it to the `let`
    /// node: discharge `[name ↦ bound_expr]` into refinement predicates
    /// (design §6.2 move-site rule), so the lifted type stays well-formed
    /// outside the binder's scope.
    ///
    /// Emit records the discharge rather than performing it. The body type is
    /// an unresolved var there, so Emit mints the `let` node's type outside the
    /// binder and suspends the discharge on its lower edge; the substitution
    /// fires on the *resolved* content at coalesce, alongside `coalesce_node`'s
    /// Let arm. Applying it at emission would rebuild refinement predicates out
    /// of any already-concrete body type (e.g. a lambda's `Fun`), and the
    /// rebuilt terms would escape coalesce unresolved. Check re-runs the
    /// discharge so its reconstruction matches the recorded (closed) node type
    /// under structural predicate equality.
    ///
    /// An [opaque](crate::ccl::BindingTransparency::Opaque) binder has no
    /// discharge to record: it carries no definiens, so its type is lifted with
    /// the binder's name still in it, and the binder's own type is what a later
    /// query learns about that name.
    fn close_let_type(&mut self, binding: &TypedBinding, bound_expr: &Expr, body_ty: Type) -> Type;

    /// Lift a `Case` arm's type `body_ty` past the arm's pattern binder `binder`, after
    /// [`Self::scoped`] has restored the enclosing scope.
    ///
    /// The binder takes one value per matched row, so the lifted type is the join over every
    /// value ([`crate::ccl::subst::Mapping::Join`]): a refinement naming the binder is dropped
    /// where it states a value, and is `InferError::NoJoinOverBinder` where it states a
    /// collection's keys or a function's parameter. Emission suspends the join on the lifted
    /// variable's lower edge, as [`Self::close_let_type`] suspends a discharge; Check applies
    /// it to the reconstructed type.
    fn close_pattern_type(&mut self, binder: &Name, body_ty: Type) -> Type;

    /// Reconcile a binder's inferred type with its user annotation. In Emit
    /// mode this records the **one-way** obligation `inferred <: ann` —
    /// an annotation has to *admit* the value, not equal it — surfacing
    /// [`InferError::AnnotationMismatch`] on conflict. See the implementation
    /// for why the reverse direction is wrong, and
    /// `src/ccl/design/type-inference.md`, "Annotation kinds: exact and bounded"
    /// for the two forms this obligation serves.
    ///
    /// **Returns the normalized annotation**, because normalizing is not
    /// idempotent: a `Hole` or a [`Type::BoundedHole`] mints a fresh variable each time,
    /// so a caller that both reconciles against an annotation and binds at it must
    /// use one normalization for both or it relates two unrelated variables.
    fn bind_annotation(&mut self, inferred: &Type, ann: &Type) -> Result<Type, LocatedInferError>;

    /// [`bind_annotation`](Self::bind_annotation) for a polymorphic annotation, called
    /// at the right-hand side's level once the `Poly` is opened: `declared` is its body
    /// with the parameters resolved. A mismatch shows the annotation as `annotation`,
    /// and the inferred type as a polymorphic type over the variables the right-hand
    /// side minted (`src/ccl/design/type-parameters.md`, "Printing an inferred
    /// polymorphic type").
    fn bind_poly_annotation(
        &mut self,
        rhs: &Expr,
        inferred: &Type,
        declared: &Type,
        annotation: &Type,
    ) -> Result<Type, LocatedInferError>;

    /// Check the specialization argument against its parameter. A borrow binds the
    /// caller's storage type so writes in the body use its domain and element type.
    fn seed_parameter(
        &mut self,
        _param: &TypedBinding,
        _ty: &mut Type,
    ) -> Result<(), LocatedInferError> {
        Ok(())
    }

    /// Obtain the type for a binder slot that lives on a
    /// [`TypedBinding`](crate::ccl::TypedBinding) rather than an [`Expr`] (a
    /// `Case` pattern payload, a `Loop` accumulator) — a place the tree walk
    /// wouldn't otherwise reach.
    ///
    /// Emit mints a fresh var and writes it into `slot` so coalesce resolves
    /// the binder in place. Check reads the slot's already-resolved type back,
    /// leaving it untouched.
    fn binding_slot(&mut self, slot: &mut Type) -> Type;

    /// Decompose `t` as a function, yielding `(domain, codomain)` and recording
    /// `t <: domain ⇒ codomain` — the "`t` is at least a function" requirement
    /// every eliminator makes.
    ///
    /// Emit mints fresh domain/codomain vars and constrains `t` to fit. Check
    /// destructures `t`'s already-resolved `Fun` shape directly (no inference
    /// vars), reporting [`InferError::ExpectedFunction`] if `t` isn't a
    /// function. Destructuring rather than constraining-a-throwaway is what
    /// lets the post-inference check compare concrete types directly.
    fn as_function(
        &mut self,
        t: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(Type, Type), LocatedInferError>;

    /// The parts of an operand of `++` and the kind that scopes them. A
    /// position leaves that scope when it becomes a tag of the result.
    fn as_collection(
        &mut self,
        t: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(Option<crate::ccl::ty::FunKind>, Type, Type), LocatedInferError> {
        let (domain, codomain) = self.as_function(t, at)?;
        Ok((t.read_view().fun_kind_of(), domain, codomain))
    }

    /// The kind the operation at the current node demands of the function it applies, where
    /// the operation decides it: a call's is `Compute`, a proven lookup's a collection's
    /// (`src/ccl/design/type-inference.md`, "4.6 Data vs compute functions"). Check decides
    /// none.
    fn kind_by_use(
        &mut self,
        _input: Option<crate::ccl::lower::Mark>,
    ) -> Option<crate::ccl::ty::FunKind> {
        None
    }

    /// Read a loop's collection, binding `binder` to each position. The codomain
    /// uses that name when an element type reads its position.
    fn as_function_at(
        &mut self,
        t: &Type,
        source: &Expr,
        binder: &Name,
        at: &dyn Fn() -> String,
    ) -> Result<(Type, Type), LocatedInferError>;

    /// Relate two **parts** taken out of two types, each judged under the binders of the
    /// type it came from.
    ///
    /// A part cut out of a function leaves its Σ behind, and a witness reference in it then
    /// names a binder nothing in the comparison holds. Ambient scope cannot supply it — the
    /// binder is on a *sibling* type, not an ancestor — so the rule that did the cutting is
    /// the only thing that can (`src/ccl/design/type-inference.md`, "The witness context").
    ///
    /// **The two binder lists are also a correspondence.** `sup` is a shape written over
    /// `sup_binders` and `sub` is what instantiates them, so the implementation reads the
    /// instantiation off the two types and compares under it
    /// (`src/ccl/design/type-inference.md`, "One rule for the solve and the check"). Passing
    /// the binders is therefore not only a scope: it is what lets the comparison ask name
    /// equality instead of relating two spellings nothing has related.
    fn require_sub_under(
        &mut self,
        sub: &Type,
        sub_binders: &[crate::ccl::ty::Witness],
        sup: &Type,
        sup_binders: &[crate::ccl::ty::Witness],
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError>;

    /// Relate an applied argument to the domain of the function it is applied to.
    ///
    /// One-way in both Emit and Check: the sound subtyping rule `arg <: domain`
    /// (the argument must fit the parameter, so a *refined* argument may flow
    /// into an unrefined parameter — dropping a restriction is admissible).
    ///
    /// **Takes the function, not its domain.** The domain is what the edge relates
    /// against, but a domain lifted out of its function is a reference stripped of the Σ
    /// that classifies it, so Check supplies the function's binders alongside it
    /// ([`Typing::require_sub_under`]). Passing a bare domain is a caller bug and
    /// asserted against: a domain that is not a function reads as one whose shape is
    /// unresolved, which is a case this method legitimately passes over.
    ///
    /// This is half of the one-way Apply story; the other half is the shape
    /// edge `fn_ty <: domain ⇒ codomain` ([`Typing::as_function`]). Neither
    /// edge has an emit-time reverse, deliberately:
    ///
    /// - A reverse `domain <: arg` would pre-deposit the argument's shape on
    ///   the domain var's upper edge *and* eagerly propagate it across the
    ///   connected component — load-bearing but over-reaching, and not
    ///   replaceable by a general two-sided `Var <: Var` rule (that corrupts
    ///   mutually-bounded-but-distinct join vars).
    /// - A reverse `domain ⇒ codomain <: fn_ty` would turn every application's
    ///   function shape into an equality, creating var⇄var cycles linked
    ///   across call chains — the mesh that forces the constraint cache to
    ///   dedup on bare `(lhs, rhs)` pairs and blocks a fully one-way solver.
    ///
    /// The price of one-way edges is that a contravariant domain var only ever
    /// receives what the function's *body* demands, so it coalesces
    /// under-determined: a `Proj` constrains just the one field it touches; a
    /// lambda's record param narrows to the fields its body reads, sparsely
    /// touched tuples shorten, untouched params stay `Infer`. The full shape —
    /// the value actually flowing in — is recovered *structurally* in
    /// `coalesce_node` (its `Apply`/`Compose` arms) by monomorphizing the
    /// morphism to its input
    /// ([`specialize_projection_domain`](super::solve::specialize_projection_domain)),
    /// the closed-form case of the same use-site specialization
    /// [`specialize_use`](super::solve::specialize_use) performs for generalized
    /// `let`s.
    fn constrain_argument(
        &mut self,
        arg: &Type,
        function: &Type,
        at: &dyn Fn() -> String,
    ) -> Result<(), LocatedInferError>;

    /// Whether a call's argument list is in hand to check against its function's parameter
    /// list: emission reads it off the call, and a check runs over the tree inference left,
    /// whose lists are tuples by then (`TypedExpr::erase_argument_lists`), against types whose
    /// lists already met their calls.
    fn reads_argument_lists(&self) -> bool;

    /// Type an application `function(argument)`.
    ///
    /// The result is the function's codomain with its Pi binder *discharged* to
    /// the argument — `codomain[binder ↦ argument]` — so a dependent refinement
    /// in the codomain reflects the actual argument (design §5). For an ordinary
    /// (non-dependent) function the discharge is vacuous and this is the plain
    /// codomain.
    ///
    /// For a known unary compute function or plain collection, Emit checks
    /// the argument and uses the function's codomain at that argument.
    /// When the function's shape is still to be inferred, Emit constrains it
    /// against a named expected Pi.
    /// The comparison derives the binder correspondence and the result carries
    /// the suspended discharge. Check instantiates the resolved codomain at the
    /// argument.
    ///
    /// `kind` is the function node's **declared** kind, where lowering put one on its
    /// annotation. An elimination cannot read a kind off the value — the node's type is
    /// still a variable here — so without it the demand mints a kind variable of its own,
    /// and the annotation's and the demand's are then two descriptions of one consumption
    /// that never meet: a collection reaching both mints its own index at each
    /// ([`crate::ccl::ty::FunKindVar::binder_ids`]), every arm renames onto both, and the
    /// two names arrive at one position with nothing relating them.
    ///
    /// `list` is the length of the call's argument list ([`TypedExprNode::Arguments`]), or
    /// `None` for a call passing one argument: the function applied takes a parameter list
    /// exactly that long, or one parameter ([`crate::ccl::ty::FunBinder::Parameters`]).
    ///
    /// [`TypedExprNode::Arguments`]: crate::ccl::TypedExprNode::Arguments
    fn apply(
        &mut self,
        fn_ty: &Type,
        arg_ty: &Type,
        argument: &Expr,
        kind: Option<&crate::ccl::ty::FunKind>,
        list: Option<usize>,
        at: &dyn Fn() -> String,
    ) -> Result<Type, LocatedInferError>;

    /// The value a keyed access `𝑐[𝑘]` reads: `codomain` with the collection's key
    /// binder discharged to the key term, or `codomain` unchanged when the collection's
    /// codomain names no binder.
    ///
    /// **Emission computes it; a check reads it back** from `stamped`, the type emission
    /// left on the operator node. Re-deriving the discharge is only sound while the
    /// predicate is pointful. Planning point-free-compiles a refinement's predicate, and
    /// compilation records the binder's type on the `const` minted to carry it — a place
    /// substituting the binder's occurrence does not reach — so a discharge re-run after
    /// planning yields a term emission never produced, with `const` claiming a domain its
    /// new argument does not inhabit. Decomposing a recorded type instead is what
    /// [`crate::ccl::expr::TypedExprNode::Proj`]'s rule does, for the same reason.
    fn keyed_value_at(
        &mut self,
        codomain: &Type,
        key_binder: Option<&Name>,
        key: &Expr,
        stamped: &Type,
    ) -> Type;
}
