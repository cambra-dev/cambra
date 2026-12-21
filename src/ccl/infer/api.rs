//! CCL type inference and post-inference validation.
//!
//! [`infer`] fills inferred types and clears annotations only on success.
//! Failed trees retain annotations for diagnostics. Pass order and failure stages
//! are specified in `src/ccl/design/type-inference.md`, "2. The Inference Pipeline".
//!
//! [`check_fully_typed`] and [`typecheck`] validate recorded types;
//! [`TypeInferenceContext`] supplies source registrations.

use crate::ccl::infer::solver::Closed;
use crate::ccl::infer::solver::Vars;
use std::collections::{HashMap, HashSet};
use std::ops::{Deref, DerefMut};
use std::rc::Rc;

use crate::ccl::ccl_utils::{PredMemo, walk_refined_predicates, walk_refined_predicates_mut};
use crate::ccl::chl_print::chl_type;
use crate::ccl::infer::CheckMode;
use crate::ccl::infer::solver::compact::JoinedPosition;
use crate::ccl::infer::solver::display::InferredPoly;
use crate::ccl::infer::solver::traits::InstanceTable;
use crate::ccl::provenance::NodeId;
use crate::ccl::subst::{JoinSite, Subst};
use crate::ccl::symbolic::symbolic;
use crate::ccl::{
    Duplicate, Expr, FieldKey, HistoryKind, InferVarId, Name, Type, TypedBinding, TypedExprNode,
};
use crate::util::ScopeStack;

// ---------------------------------------------------------------------------
// TypeInferenceContext
// ---------------------------------------------------------------------------

/// Context for the CCL type-inference pass.
///
/// Combines a lexical scope stack (for lambda parameters and let bindings)
/// and a registry of externally-registered data-source types. Type inference
/// is performed by the inference pass ([`crate::ccl::infer`]).
///
/// Scopes are entered and exited exclusively via [`enter_scope`](TypeInferenceContext::enter_scope);
/// each lambda body and let binding gets its own scope.
///
/// A context holds the instance table of the program it infers, so the only public way to build
/// one is [`with_instances`](TypeInferenceContext::with_instances), which takes the table.
pub struct TypeInferenceContext {
    /// Lexical scopes mapping variable names to their types.
    scopes: ScopeStack<Name, Type>,

    /// Types of known externally-registered data sources.
    pub(crate) source_types: HashMap<String, Type>,

    /// The program's trait instances, which lowering builds.
    pub(crate) instances: Rc<InstanceTable>,

    /// What lowering marks each marked node as: an expression statement or a sink binding
    /// ([`crate::ccl::lower::marked_nodes`]).
    pub(crate) marks: HashMap<NodeId, crate::ccl::lower::Mark>,

    /// The binders of the root's public members, which the linked program's inference holds
    /// to what a public member's type may name, as a module check does its module's.
    pub(crate) root_public: HashSet<Name>,

    /// The expression statements [`infer`] found to cause nothing, which the compile reports
    /// once the checks that diagnose a statement more precisely have run.
    pub(crate) inert: Vec<LocatedInferError>,

    /// The binders of the root's own functions a constant calls, whose schemes [`infer`] notes
    /// in [`Self::root_schemes`], as a module check notes its reported bindings'.
    pub(crate) root_reported: HashSet<Name>,

    /// The scheme each generalized binder in [`Self::root_reported`] is bound at.
    pub(crate) root_schemes: super::NotedSchemes,
}

/// RAII guard returned by [`TypeInferenceContext::enter_scope`].
///
/// Pops the innermost lexical scope when dropped, ensuring every
/// `enter_scope` call is paired with a scope exit regardless of how
/// control leaves the enclosing block.
pub struct TypeInferenceContextGuard<'a> {
    ctx: &'a mut TypeInferenceContext,
}

impl<'a> Deref for TypeInferenceContextGuard<'a> {
    type Target = TypeInferenceContext;
    fn deref(&self) -> &TypeInferenceContext {
        self.ctx
    }
}

impl<'a> DerefMut for TypeInferenceContextGuard<'a> {
    fn deref_mut(&mut self) -> &mut TypeInferenceContext {
        self.ctx
    }
}

impl<'a> Drop for TypeInferenceContextGuard<'a> {
    fn drop(&mut self) {
        self.ctx.scopes.pop_scope();
    }
}

impl TypeInferenceContext {
    /// An empty context with no scopes and no registered sources, for a tree of a program declaring
    /// `instances`.
    pub fn with_instances(instances: impl Into<Rc<InstanceTable>>) -> Self {
        TypeInferenceContext {
            scopes: ScopeStack::default(),
            source_types: HashMap::new(),
            instances: instances.into(),
            marks: HashMap::new(),
            root_public: HashSet::new(),
            inert: Vec::new(),
            root_reported: HashSet::new(),
            root_schemes: Default::default(),
        }
    }

    /// A context for a program, whose compilation sets the instances its lowering found before
    /// inference reads them. Until then its table is empty.
    pub(crate) fn for_program() -> Self {
        Self::with_instances(InstanceTable::default())
    }

    /// Push a fresh lexical scope and return a guard that pops it on drop.
    ///
    /// Use this for every lambda body and let binding to ensure shadowing
    /// is correctly scoped.
    pub fn enter_scope(&mut self) -> TypeInferenceContextGuard<'_> {
        self.scopes.push_scope();
        TypeInferenceContextGuard { ctx: self }
    }

    /// Register an externally-managed data source by its **element type**.
    ///
    /// The source's CCL type is constructed here — a data function
    /// `DataSource(name) ⤇ elem_ty` — rather than accepted from the caller. A
    /// registered source is *definitionally* a data collection, so its
    /// [`FunKind::Data`](crate::ccl::ty::FunKind) is intrinsic provenance
    /// (`DataSource` is minted only for sources), not free information a caller
    /// could stamp wrong: taking only the element type makes a miscategorized
    /// source unrepresentable. Typically called by
    /// [`crate::ccl::context::GlobalContext`] when a source is registered.
    pub fn register_source_type(&mut self, name: &str, elem_ty: Type) {
        // `elem_ty` is the source's *element* type, not the whole source function.
        // A `Fun` over a `DataSource` domain is the source type itself, so seeing
        // one here means a caller passed the constructed source type by mistake
        // (the pre-Option-A signature took the full `Type::Fun`); catch that
        // regression rather than silently nesting `DataSource ⤇ (DataSource ⤇ …)`.
        debug_assert!(
            !matches!(&elem_ty, Type::Fun { domain, .. } if matches!(**domain, Type::DataSource(_))),
            "register_source_type: elem_ty is itself a source data function \
             (`{elem_ty}`) — pass the element type, not the whole source function"
        );
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::ty::FunKind::Data(None),
            domain: Box::new(Type::DataSource(name.into())),
            codomain: Box::new(elem_ty),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        self.source_types.insert(name.to_string(), ty);
    }

    /// The type of every registered source, by name.
    pub fn source_types(&self) -> &HashMap<String, Type> {
        &self.source_types
    }
}

impl Deref for TypeInferenceContext {
    type Target = ScopeStack<Name, Type>;
    fn deref(&self) -> &Self::Target {
        &self.scopes
    }
}

impl DerefMut for TypeInferenceContext {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.scopes
    }
}

// ---------------------------------------------------------------------------
// InferError
// ---------------------------------------------------------------------------

/// One trait requirement on a value, as a diagnostic states it.
///
/// The solver-side [`OperandRequirement`](crate::ccl::infer::solver::traits::OperandRequirement)
/// rendered for display: types instead of bases, and the trait named rather than
/// referenced, so nothing in a message borrows the solver's vocabulary.
#[derive(Clone, PartialEq)]
pub struct StatedRequirement {
    /// The trait that placed the requirement.
    pub trait_: String,
    /// Which of its operand positions the value stands at.
    pub position: u8,
    /// What that position still accepts.
    pub accepted: Vec<Type>,
    /// The trait's other operand positions and what each still accepts — the reason
    /// this position is narrowed the way it is, which is otherwise invisible.
    pub siblings: Vec<(u8, Vec<Type>)>,
}

/// `Addable accepts only String as its operand 1 (its operand 2 is String)`.
///
/// The parenthetical is what makes the line a reason rather than an assertion: a bare
/// "only `String` here" is a *consequence* of what reached the operand beside it, and
/// without naming that the reader is told the conclusion and left to reconstruct the
/// premise. Positions are printed 1-based, as everywhere else in these messages.
/// Omitted for a unary trait, which has no beside.
impl std::fmt::Display for StatedRequirement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.fmt_with(f, &crate::ccl::chl_print::Writer::default())
    }
}

impl StatedRequirement {
    fn fmt_with(
        &self,
        f: &mut std::fmt::Formatter<'_>,
        w: &crate::ccl::chl_print::Writer,
    ) -> std::fmt::Result {
        let or_list = |types: &[Type]| {
            types
                .iter()
                .map(|ty| w.ty(ty))
                .collect::<Vec<_>>()
                .join(" or ")
        };
        write!(
            f,
            "{} accepts only {} as its operand {}",
            self.trait_,
            or_list(&self.accepted),
            self.position + 1,
        )?;
        let because = self
            .siblings
            .iter()
            .map(|(pos, accepted)| format!("its operand {} is {}", pos + 1, or_list(accepted)))
            .collect::<Vec<_>>();
        if !because.is_empty() {
            write!(f, " ({})", because.join(", "))?;
        }
        Ok(())
    }
}

/// Errors that can occur during limited type inference.
///
/// # Labels: a role is printed, a site is not
///
/// Labels hold a role in the program, an operator name, or an expression written in CCL.
/// Each field documents its form and whether the message prints it. Unprinted labels
/// do not distinguish defects in [`Self::same_defect`]. A compiler-bug report
/// (`ScopeViolation` or the consistency check) can print CCL.
/// The location is [`LocatedInferError::node_id`], resolved to a source span by
/// `compile_program`.
#[derive(Clone, PartialEq)]
pub enum InferError {
    /// A variable was referenced but not bound in the current scope.
    UnboundVariable(String),
    /// A statement whose value nothing reads and which causes nothing, so it does nothing
    /// (`docs/chl-spec.md`, "4.8 Expression statement"). `expression` says whether it is an
    /// expression statement, whose value `_ = …` keeps nothing of, or a loop.
    InertStatement { expression: bool },
    /// A program run for its sinks whose top level, with the top levels of the modules it runs,
    /// causes no `AffectWorld`, so running it outputs nothing (`docs/chl-spec.md`, "9.17 No
    /// trailing expressions").
    NoOutput,
    /// A requirement of `Transaction`, by a read or a write of a root cell
    /// made here or by a call, that no `with begin():` block's body encloses, so nothing
    /// supplies it (`docs/chl-spec.md`, "8.2 Transactions: `with begin():`").
    TransactionOutsideBlock { required: String },
    /// A block's transaction and a capability its body requires name different realms.
    WrongTransactionRealm { active: String, required: String },
    /// A `with begin():` block whose body writes no root cell and feeds
    /// nothing, directly or through a call, so it does nothing (`docs/chl-spec.md`, "8.2
    /// Transactions: `with begin():`").
    EmptyTransaction,
    /// A public function whose type names an induction variable its module's top level binds,
    /// which no other module may read or write (`docs/chl-spec.md`, "9.10 Induction variables
    /// stay in their module").
    VariablePastItsScope { member: String, item: String },
    /// A function requiring or causing `item` flowed into a function type whose clauses do
    /// not state it (`docs/chl-spec.md`, "Writing requirements and effects").
    CapabilityNotStated { item: String },
    /// A capability reaching a clause variable, or an instance's associated effect type, whose
    /// bound takes it away: a use passing it, or an instance's function causing it.
    CapabilityBeyondBound { item: String },
    /// A body requiring or causing `item` beyond its definition's `only` clause.
    CapabilityBeyondClause { item: String },
    /// A body requiring or causing `item` through `reference`, read after a write that can
    /// change what it names, where a clause or a written function type bounds it: a path there
    /// names what its reference names when the function starts (`docs/chl-spec.md`, "Discharging
    /// requirements and effects").
    ReadAfterWrite { item: String, reference: String },
    /// A written type's refinement predicate causing `item`: a type causes nothing
    /// (`docs/chl-spec.md`, "6.4 Refinement syntax").
    PredicateCauses { item: String },
    /// An instance's function requiring or causing `item` beyond its trait's signature
    /// (`docs/chl-spec.md`, "Effects in traits"). `compiler` is set for a compiler trait's
    /// signature, which a program writes nowhere and which takes no associated type.
    CapabilityBeyondSignature { item: String, compiler: bool },
    /// A commit inside a `with begin():` block's body, directly or through a call. `through_use`
    /// is set where a use of a polymorphic definition passes what the definition calls in its
    /// block, and `top` where what reaches the block is a top holding `RunTransaction`, such as
    /// `Effect`, rather than a commit.
    NestedTransaction {
        through_use: bool,
        top: Option<String>,
    },
    /// An ordered loop whose source's positions have no order: `why` says what orders the
    /// loop, and `detail` what its positions are (`docs/chl-spec.md`, "Ordered loops").
    /// `at_use` where a call runs the loop at what it passes, which the error is reported at.
    UnorderedLoop {
        why: String,
        detail: String,
        at_use: bool,
    },
    /// An exception a module's top level raises, which nothing catches: no exception escapes
    /// the program (`docs/chl-spec.md`, "Exceptions").
    ExceptionEscapes { ty: String },
    /// An `except` clause around a call that may cause a top raising every type, `Effect` or
    /// `Raise(*)`, or, with `variable`, a clause variable whose bound holds one.
    ExceptAroundEveryRaise {
        clause: String,
        top: String,
        variable: bool,
    },
    /// An `except` clause catching nothing its `try` block raises.
    ExceptCatchesNothing { ty: String },
    /// An `except` clause, the first not to exclude the type of an exception its `try` block
    /// raises, that does not cover that type either.
    ExceptTakesPart { clause: String, raised: String },
    /// A `raise`, an `except` clause or a `Raise(T)` in a clause whose type holds a function that
    /// is not a collection, which the compiler does not carry as an exception yet
    /// ([`crate::ccl::capabilities::uncompiled_exception_part`]).
    ExceptionHoldsAFunction { ty: String },
    /// A function returning a function that has `item`, which names a variable the
    /// returning function binds.
    EscapesItsVariable { item: String, every: bool },
    /// A write (or, with `appends`, an append) handing `target` a function that has `item`,
    /// which names a variable whose scope ends before `target`'s.
    HandsOutItsVariable {
        item: String,
        /// The function has `Effect` or `Context`, which names every variable.
        every: bool,
        target: String,
        appends: bool,
    },
    /// A write (or, with `appends`, an append) handing `target` a function that causes
    /// `effect`, an effect on a place: `target`'s value type would not be well-formed, as
    /// [`Self::PlaceValueActsOnPlace`] says.
    HandsOutAWriter {
        effect: String,
        target: String,
        appends: bool,
    },
    /// A written clause's `item` names no variable of the kind it takes in scope.
    ClauseNamesNoVariable {
        item: String,
        /// The clause, which the error is reported at.
        at: chl_parser::ast::Span,
    },
    /// `error`, found in a written clause: the clause is what it is reported at, as a clause no
    /// node of its own stands for.
    WrittenClause {
        error: Box<InferError>,
        at: chl_parser::ast::Span,
    },
    /// A type mismatch was detected between two solved types.
    ///
    /// Named for the roles rather than positionally: `constrain_subtype(lhs, rhs)`
    /// means `lhs <: rhs`, so the left side is the *value* that flowed in and the
    /// right side is the *demand* it failed. Neutral names (`type_a`/`type_b`) are
    /// what let the two get printed the wrong way round.
    /// Both `Type`s are boxed to keep `InferError` under the `result_large_err`
    /// budget: this is the widest variant, and `Type` grew when
    /// [`crate::ccl::ty::FunKind`] gained an inference variable. Boxing keeps every
    /// `Result<_, InferError>` cheap on the common `Ok` path.
    TypeMismatch {
        /// The type that flowed in — the `lhs` of the failed `lhs <: rhs`.
        found: Box<Type>,
        /// The demand it failed, when there is one. `None` for the mismatches that
        /// name a single offending type instead of relating two (a missing record
        /// field, an unaccepted variant tag): there is no second type to print, and
        /// inventing one is how the message came to read backwards.
        expected: Option<Box<Type>>,
        /// The failing value's role, printed in the message. The consistency check
        /// supplies `type of` followed by the expression written in CCL.
        ctx: String,
    },
    /// A refinement edge `found <: expected` the SMT solver decided neither way: it answered
    /// `unknown`. The edge is not proven, so the program is refused, as a refuted one is, and
    /// the message names the solver's reason.
    NotProven {
        /// The type that flowed in, refinements included.
        found: Box<Type>,
        /// The type demanded at the position.
        expected: Box<Type>,
        /// Why the solver answered `unknown`.
        why: crate::ccl::infer::solver::smt::Undecided,
        /// The failing value's role, printed in the message.
        ctx: String,
    },
    /// A product type lacked a field a structural edge required — the violation of
    /// width subtyping, whose rule is that the required shape's keys all appear in the
    /// one that flows into it.
    ///
    /// Its own variant rather than a [`InferError::TypeMismatch`] because there is no
    /// second *type* worth reporting. What failed is a shape's **field set**, and the
    /// shape that made the demand is typically partial — a projection requires only the
    /// one field it reads — so rendering it opposite the found type describes a type the
    /// program never had.
    ///
    /// `found` is boxed for the reason [`InferError::TypeMismatch`]'s types are:
    /// inline, beside a [`FieldKey`] and the label, this would be the widest
    /// variant, over the `result_large_err` budget.
    MissingField {
        /// The key the required shape demands and `found` does not carry. For a
        /// positional key this is the **widest** position demanded, not the first
        /// absent one: [`Type::Tuple`] is dense, so `.99` on a 3-tuple demands a
        /// 100-wide tuple, and the position that is actually missing is `.99`.
        key: FieldKey,
        /// The product that should have carried `key`.
        found: Box<Type>,
        /// The field access's role, or the CCL expression requiring the field. Omitted
        /// from the message; excluded by [`Self::same_defect`].
        at: String,
    },
    /// A [`Type::Fun`] was required — e.g. in a function-application or
    /// [`TypedExprNode::Compose`] position — but a non-function type was found.
    ExpectedFunction {
        /// The actual type of the non-function expression.
        found: Type,
        /// The required function's role, or a label from the consistency check. Omitted
        /// from the message; excluded by [`Self::same_defect`].
        at: String,
    },
    /// A user-written annotation on a binding site conflicts with the inferred type.
    ///
    /// Distinct from [`InferError::TypeMismatch`] so error messages can say
    /// "you annotated X as T but it has type U" vs. "expected T found U".
    ///
    /// Both types are boxed, as `TypeMismatch`'s are, to keep [`LocatedInferError`]
    /// under `clippy::result_large_err`'s threshold.
    AnnotationMismatch {
        /// The type the user wrote in the annotation.
        annotation: Box<Type>,
        /// The type that inference determined.
        inferred: Box<Type>,
    },
    /// A tuple pattern's width differs from its value's. Reported for the
    /// [`AnnotationMismatch`](Self::AnnotationMismatch) lowering's width annotation raises
    /// on a pattern, which the user did not write as an annotation.
    PatternWidthMismatch {
        /// The number of positions the pattern takes apart.
        positions: usize,
        /// The type that inference determined for the value.
        inferred: Box<Type>,
    },
    /// A binding's right-hand side does not meet its polymorphic annotation: an
    /// [`AnnotationMismatch`](Self::AnnotationMismatch) whose inferred type is shown as
    /// a polymorphic type over the variables the right-hand side quantifies
    /// (`src/ccl/design/type-parameters.md`, "Printing an inferred polymorphic type").
    PolyAnnotationMismatch {
        /// The polymorphic type the user wrote.
        annotation: Box<Type>,
        /// The right-hand side's type.
        inferred: Box<InferredPoly>,
    },
    /// Collections over domains with no common answer met at one position.
    ///
    /// A collection's domain **is** its data, so a join may not narrow it: two collections
    /// over distinct domains have no common type, and there is no sum above them either
    /// unless a term builds one (`src/ccl/design/type-inference.md`, "Only a term builds a
    /// sum").
    DomainJoinConflict {
        /// The domains that have no common answer, in the order they were met.
        domains: Vec<Type>,
        /// A role from constraint emission, or the expression written in CCL at coalesce.
        /// Omitted from the message; excluded by [`Self::same_defect`].
        origin: String,
    },
    /// Two closed tuples of different widths met at one position: neither is a subtype of
    /// the other and they have no join (`docs/chl-spec.md`, "Tuple width").
    TupleWidthConflict {
        /// The widths that have no merge, as `a 2-tuple and a 3-tuple`.
        widths: String,
        /// A role from constraint emission, or the expression written in CCL at coalesce.
        /// Omitted from the message; excluded by [`Self::same_defect`].
        origin: String,
    },
    /// A value whose collection keys or function parameter depend on a binder the value's type
    /// leaves the scope of as the join over every value the binder takes. Collections over
    /// different keys have no join (`docs/chl-spec.md`, "Joining the types of several
    /// values"), and the join of functions over different parameters accepts only what each one
    /// accepts, which inference does not state.
    ///
    /// The [`JoinSite`] says which construct joins. A contribution to a feed or a mutable
    /// variable joins over the binders bound between the target's declaration and the write
    /// (`src/ccl/design/type-inference.md`, "A contribution crosses the binders after its
    /// target"). A `match` arm's result joins over the arm's pattern binder
    /// (`src/ccl/design/type-inference.md`, "Pattern-match arm binder referenced by the result
    /// type").
    NoJoinOverBinder {
        /// The binders the predicate depends on.
        binders: Vec<Name>,
        /// The mutable variables whose reads the predicate depends on, each read taking one
        /// value per iteration or call. Inference reports these among `binders`, as the
        /// binders naming the reads, and [`InferError::respell`] moves them here.
        reads: Vec<Name>,
        /// The predicate stating the keys or the parameter.
        predicate: Rc<Expr>,
        /// Whether `predicate` states a collection's keys or a function's parameter.
        position: JoinedPosition,
        /// The construct whose values the join is of.
        site: JoinSite,
        /// Whether a loop variable among `binders` would key the target's rows, but the target
        /// is fed from more than one place, so a key does not say which place fed a row
        /// ([`LocatedInferError::fed_elsewhere`]).
        fed_elsewhere: bool,
    },
    /// The expression kind is not yet handled by this inference pass.
    Unsupported(String),
    /// A `match` over a value of a nominal type `ty` with no arm for the constructors `ctors`
    /// (`src/ccl/design/type-inference.md`, "Unreachable arms").
    UnhandledConstructors { ty: String, ctors: Vec<String> },
    /// A `match` over a value of a nominal type `ty` whose `unreachable` arms state that the
    /// constructors `ctors` did not build it, where no fact in scope proves it and the type's
    /// values do not state their constructor (`src/ccl/design/type-inference.md`, "Unreachable
    /// arms").
    UnprovenUnreachableArms { ty: String, ctors: Vec<String> },
    /// A [`crate::ccl::TypedExprNode::Case`] with no branches was encountered.
    ///
    /// Lowering never produces a 0-branch `Case`; this indicates a malformed
    /// AST constructed outside the normal lowering path.
    EmptyCase {
        /// The empty case expression written in CCL. Omitted from the message; retained
        /// excluded by [`Self::same_defect`].
        at: String,
    },
    /// A [`Type::Hole`] placeholder survived past inference.
    UnresolvedHole {
        /// The enclosing expression or binder written in CCL. Omitted from the message;
        /// excluded by [`Self::same_defect`].
        at: String,
    },
    /// A [`Type::BoundedHole`] bounded-annotation marker survived past inference.
    ///
    /// Like [`InferError::UnresolvedHole`], a compiler bug rather than a
    /// user-facing error: `normalize_annotation` erases every `BoundedHole` it is handed,
    /// so a survivor means a slot inference never normalized.
    UnresolvedBoundedHole {
        /// The enclosing expression or binder written in CCL. Omitted from the message;
        /// excluded by [`Self::same_defect`].
        at: String,
    },
    /// An unresolved [`Type::Infer`] variable survived past inference.
    UnresolvedInfer {
        /// The unresolved variable's id.
        id: InferVarId,
        /// The enclosing expression or binder written in CCL. Omitted from the message;
        /// excluded by [`Self::same_defect`].
        at: String,
    },
    /// A binding annotated with a polymorphic type whose right-hand side is not
    /// polymorphic: a name of a monomorphic binding (`docs/chl-spec.md`,
    /// "Polymorphic type annotations").
    MonomorphicPolyBinding {
        /// The binding's name.
        name: String,
    },
    /// A method call `x.m(…)` whose receiver's type names no type declaring `m`
    /// (`docs/chl-spec.md`, "Associated functions and methods").
    UnresolvedMethod {
        /// The method's name.
        method: String,
        /// The receiver's type, or `None` where nothing but the uses of a definition polymorphic
        /// over it determines it.
        receiver: Option<Type>,
    },
    /// A record copy whose argument names a label the copy does not accept: one the receiver
    /// lacks, for `replacing`, or one it has, for `appending` (`docs/chl-spec.md`, "Replacing
    /// and appending fields").
    RecordLabel {
        /// The copy the call makes.
        copy: crate::ccl::infer::solver::traits::RecordCopy,
        /// The argument's label that does not fit.
        label: String,
        /// The receiver's record.
        receiver: Box<Type>,
    },
    /// `r.replacing(s)` where a refinement of `r`'s record as a whole is not proven of the copy
    /// with the fields of `s` (`docs/chl-spec.md`, "Replacing and appending fields").
    CopyRefinement {
        /// The receiver's type, which the copy keeps.
        receiver: Box<Type>,
        /// The argument's type.
        argument: Box<Type>,
    },
    /// A trait function's call whose instance a module declares below it: the instance's
    /// functions are in scope after its `instance`, as a `def` is after its own
    /// (`docs/chl-spec.md`, "Declaring an instance").
    InstanceAfterUse {
        /// The trait function called, `Area::area`.
        function: String,
        /// The instance's head, `Area(Circle)`.
        instance: String,
    },
    /// A trait function's call, in a definition another module declares, answered by an
    /// instance of a module the definition's module does not reach. Which such instances a
    /// use may pass is not decided (`docs/chl-spec.md`, "Traits and instances across
    /// modules \[Decided\]").
    InstanceOfAnotherModule {
        /// The trait function called, `Area::area`.
        function: String,
        /// The instance's head, `Area(Square)`.
        instance: String,
        /// The module declaring the definition, as a diagnostic names it.
        definition_module: String,
        /// The module declaring the instance, as a diagnostic names it.
        instance_module: String,
    },
    /// A trait function's call, inside a function of an instance, that the same function
    /// answers at the same types: the call is the one it is in, so it would never end.
    InstanceCallsItself {
        /// The trait function called, `Area::area`.
        function: String,
        /// The types it is called at: the instance's head, or the call's function type.
        at: String,
    },
    /// A call reaching an instance's function inside a specialization of that function, at
    /// types each containing the specialization's at its place: a chain of such calls need
    /// not end (`docs/chl-spec.md`, "Declaring an instance").
    InstanceCallContains {
        /// The trait function called, `Area::area`.
        function: String,
        /// The types the call instantiates the function's type parameters at, each with its
        /// parameter's spelling (empty where the types are the whole function type).
        at: Vec<(smol_str::SmolStr, Type)>,
        /// The same, for the specialization it is inside.
        within: Vec<(smol_str::SmolStr, Type)>,
    },
    /// Functions of an `impl` or `instance` block that reach themselves through the calls
    /// their definitions make: each calls the next, and the last the first
    /// (`docs/chl-spec.md`, "Associated functions and methods").
    DefinitionCycle {
        /// The functions, each calling the next.
        names: Vec<String>,
    },
    /// A call passing a number of arguments other than the length of its function's parameter
    /// list: a function is never partially applied, and a tuple passed as one argument does
    /// not spread over a parameter list (`docs/chl-spec.md`, "Parameter lists").
    CallArity {
        /// The function's source name, when the callee is one.
        function: Option<String>,
        /// The length of its parameter list.
        params: usize,
        /// The arguments the call passes.
        args: usize,
    },
    /// A method call `x.m(𝑎…)` passing a number of arguments after its receiver other than
    /// the parameters the receiver type's method declares after `self`.
    MethodArity {
        /// The method, qualified by its type: `Price::cents`.
        method: String,
        /// The parameters it declares after `self`.
        params: usize,
        /// The arguments the call passes after the receiver.
        args: usize,
    },
    /// A method call `x.m(…)` whose receiver is stated to be two nominal types at once,
    /// which have no join.
    AmbiguousReceiver {
        /// The method's name.
        method: String,
        /// The two types the receiver is stated to be.
        types: (String, String),
    },
    /// A value whose type differs with a binder reached a type parameter declared outside
    /// that binder, which is one type for every value of it.
    ParamReadsBinder {
        /// The parameter's spelling.
        param: String,
        /// The binder the value's type reads, when the program wrote it: a collection's key
        /// binder is often one only the compiler names.
        binder: Option<String>,
    },
    /// A value whose type differs with a binder was given for a family parameter as a constant
    /// family, one type for every value of the binder.
    ConstantFamilyReadsBinder {
        /// The family parameter's spelling.
        param: String,
        /// The binder the value's type reads, when the program wrote it.
        binder: Option<String>,
    },
    /// A type parameter would reach something declared outside the definition
    /// that declares it, whose type is fixed before the parameter is chosen.
    TypeParamEscapes {
        /// The parameter's spelling.
        param: String,
        /// What the value reaches, where the typing rule knows it.
        target: Option<EscapeTarget>,
        /// The escaping value's role. Omitted from the message; excluded by
        /// [`Self::same_defect`].
        at: String,
    },
    /// An operator applied to a value of a type parameter's type, with no
    /// requirement stating the trait it needs.
    MissingRequirement {
        /// The trait the operator requires, e.g. `Addable`.
        trait_: String,
        /// The operand position (0-based) the parameter stands at.
        position: u8,
        /// The parameter's spelling.
        param: String,
        /// The operator or trait function that needs the requirement, printed in the message.
        at: String,
    },
    /// The call's operand types leave the choice of a trait function's implementation open.
    UnresolvedTraitFunction { trait_: String, function: String },
    /// An operator was used at operand types no instance of its trait
    /// accepts — `1 > "a"`, `"a" - "b"`, or a polymorphic function applied at a type
    /// its body's operators cannot handle.
    ///
    /// Distinct from [`InferError::TypeMismatch`] on purpose: the two operands did
    /// not fail to *relate*, and neither is wrong on its own. What failed is the
    /// operator's requirement about the pair, so the message names the trait and
    /// what the position could have accepted rather than showing two types that
    /// "don't match".
    NoTraitInstance {
        /// The trait with no instance left, e.g. `Addable`.
        trait_: String,
        /// The operand position (0-based) whose type ruled the last one out.
        position: u8,
        /// The base type found there. Boxed for the same reason
        /// [`InferError::TypeMismatch`]'s types are — to keep `Result` small.
        found: Box<Type>,
        /// What that position could still have accepted, given what was already
        /// known about the other operand.
        accepted: Vec<Type>,
        /// The operator or trait function with no applicable instance, printed in the message.
        at: String,
    },
    /// Two collections compared where a part of theirs satisfies no instance of the
    /// comparison's trait: their positions, or their values (`docs/chl-spec.md`, "Equality and
    /// order"). One collection alone is one whose positions are not known.
    CollectionsNotComparable {
        trait_: String,
        part: crate::ccl::infer::solver::traits::CollectionPart,
        collections: Vec<Type>,
        /// The operator compared at, printed in the message.
        at: String,
    },
    /// A checked lookup into a collection whose positions no key is known to compare with: a
    /// collection whose positions are not known, or a concatenation, whose positions are tagged
    /// with the part they come from (`docs/chl-spec.md`, "3.9 Subscript and attribute access").
    LookupPositionsNotComparable {
        /// The collection looked up in.
        collection: Box<Type>,
        /// Whether the positions are a concatenation's.
        concatenated: bool,
    },
    /// One value carries two or more trait requirements that no type satisfies at
    /// once — `\a -> (a + 1, a + "s")` needs `a` to be both `Int` and `String`, so the
    /// definition is ill-typed for every possible argument and is rejected with no
    /// call site.
    ///
    /// Distinct from [`InferError::NoTraitInstance`] because **nothing arrived**: no
    /// operand type is wrong, and there is none to show. What conflicts is the
    /// requirements, so the message lists them and what each still accepts.
    UnsatisfiableOperand {
        /// One entry per requirement on the value.
        requirements: Vec<StatedRequirement>,
    },
    /// The requirements on one value agree on a type, and the value is already
    /// something else — `def f(x: Int): x + "s"` requires `String` of a parameter the
    /// annotation fixed at `Int`.
    ///
    /// The sibling of [`InferError::UnsatisfiableOperand`]: there the requirements
    /// contradict each other, here they agree and contradict the program. Both mean no
    /// argument could ever work, and this one can name the type that rules it out.
    RequirementContradictsBound {
        /// The requirements, which together determined `required`.
        requirements: Vec<StatedRequirement>,
        /// The type they agree the value must be.
        required: Box<Type>,
        /// The type the value already has.
        found: Box<Type>,
    },
    /// A value read both by position and by field name, which no tuple or record is.
    UnresolvedPartial {
        /// The keys it is read at, written `.0`, `.foo`.
        keys: String,
        /// A role from constraint emission, or the expression written in CCL at coalesce.
        /// Omitted from the message; excluded by [`Self::same_defect`].
        at: String,
    },
    /// A node or binder's tuple stayed open: the program reads positions of it and
    /// nothing fixes its width (`docs/chl-spec.md`, "Tuple width").
    UnresolvedTupleWidth {
        /// The open tuple, rendered.
        open: String,
        /// The enclosing expression or binder written in CCL. Omitted from the message;
        /// excluded by [`Self::same_defect`].
        at: String,
    },
    /// A node's coalesced type references a term binder that is not in scope
    /// at that node — a violation of the scope-validity invariant (design
    /// §6.2). Like [`InferError::UnresolvedHole`], treat as a compiler bug
    /// (a substitution that failed to discharge a binder), not a user-facing
    /// error: user scoping mistakes are rejected earlier with source context.
    ScopeViolation {
        /// The expression written in CCL, printed in this compiler-bug report.
        at: String,
        /// The ill-scoped type. Boxed, as `TypeMismatch`'s types are, to keep
        /// [`LocatedInferError`] under `clippy::result_large_err`'s threshold.
        ty: Box<Type>,
        /// The out-of-scope binder names free in the type's refinement
        /// predicates.
        unbound: Vec<String>,
    },
    /// A function's result type, read outside the function body, constrains a parameter
    /// with a refinement naming an opaque variable the body binds. Dropping the refinement
    /// would accept arguments the function does not, and keeping it names a variable outside
    /// its scope, so the result type needs an annotation that names no such variable.
    OpaqueEscape {
        /// The opaque variables the refinement names. Each binding's name is unique, so
        /// these identify the function body.
        names: Vec<Name>,
        /// The function's result type, as read inside its body.
        ty: Box<Type>,
    },
    /// An incompatible-bounds conflict from coalescing.
    /// The solver rejects unions/intersections of distinct concrete types.
    IncompatibleBounds {
        /// `true` = positive polarity (lower-bound union); `false` = negative (upper-bound intersection).
        polarity: bool,
        /// Display string of the conflicting types, e.g. `"handle(0) | handle(1)"`.
        conflicting: String,
        /// A role from constraint emission, or the expression written in CCL at coalesce.
        /// Omitted from the message; excluded by [`Self::same_defect`].
        origin: String,
    },
    /// A `Mut(V)` or `Feed(V)` type whose value type `V` has a function type causing an effect
    /// on a place: appending to a feed or writing a mutable variable. Such a type is not
    /// well-formed, which keeps a place from being inside a place (`docs/chl-spec.md`, "Places
    /// and values").
    PlaceValueActsOnPlace {
        /// The expression written in CCL. Omitted from the message; excluded by
        /// [`Self::same_defect`].
        at: String,
        /// Whether the ill-formed type is a `Feed(V)` rather than a `Mut(V)`.
        feed: bool,
        /// The value type `V` of the ill-formed type, boxed to keep `InferError` under the
        /// `result_large_err` budget.
        ty: Box<Type>,
        /// The effect a function type in the value type causes.
        effect: Box<crate::ccl::capabilities::Capability>,
    },
    /// A use of the `Mut` or `Feed` place `name` that breaks the borrowing discipline
    /// (`docs/chl-spec.md`, "Places and values").
    Place {
        /// The base name of the place, or of the binder or parameter the defect is about.
        name: String,
        /// What is wrong with the use.
        defect: PlaceDefect,
    },
    /// A place type, `Mut(…)` or `Feed(…)`, nested inside another type: a place type stands only
    /// as the whole type of a declaration or a parameter, or as a function type's parameter
    /// ([`crate::ccl::place::visit_places`]). Lowering refuses a written one; this reports an
    /// inferred one, from [`check_places`].
    MutInCompositeType {
        /// The expression written in CCL. Omitted from the message; excluded by
        /// [`Self::same_defect`].
        at: String,
        /// The composite type that illegally contains a `Mut`.
        ty: Type,
    },
    /// A `MutWrite` (`:=` / `+=`) targets a binding whose resolved type is not
    /// [`Type::History`] — a write to something that was never introduced as a
    /// mutable variable. Writes require a mutable (they never mean "shadow an
    /// immutable"); introduce the mutable variable with `:=`, and a parameter the body writes
    /// borrows. Emission reports it at the write: a `def` named by a write and
    /// nothing else leaves no binder after monomorphization, and the write names one there.
    MutWriteToNonMutable {
        /// The base name of the write target.
        name: String,
    },
}

/// What [`InferError::Place`] reports about a place.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PlaceDefect {
    /// Two exclusive borrows of one place in one call.
    BorrowedTwice,
    /// Two loans of one place in one call whose indices the compiler cannot show differ.
    IndicesNotShownDistinct,
    /// Two parts of one statement that nothing orders access a place, and one writes it.
    Unordered,
    /// A function writes a Mut (local or borrowed content) it captures.
    CapturedMutWrite,
    /// A `&` argument reaches a parameter that receives a value.
    ValueParameterBorrowed,
    /// A feed's target is not a Feed place.
    FeedTargetNotAPlace,
    /// A value reaches a parameter that borrows, without `&`.
    BorrowMissing,
    /// A `&` lends a value variable, or a path from one: only a place can be lent.
    BorrowsAValue,
}

impl InferError {
    /// Whether `self` says the program does not determine a type, rather than that what
    /// it determines conflicts. Constraints a program lacks can raise such an error, and
    /// none can raise any other: inference after a failed statement reports only the
    /// others ([`super::run_with_params`]).
    pub(crate) fn is_undetermined(&self) -> bool {
        matches!(
            self,
            InferError::UnresolvedInfer { .. }
                | InferError::UnresolvedTupleWidth { .. }
                | InferError::UnresolvedMethod { receiver: None, .. }
                | InferError::UnresolvedTraitFunction { .. }
        )
    }

    /// Where the program writes what this error is about, when that is its position rather
    /// than its node's: a written clause, which no node of its own stands for.
    pub fn written_at(&self) -> Option<chl_parser::ast::Span> {
        match self {
            InferError::ClauseNamesNoVariable { at, .. } | InferError::WrittenClause { at, .. } => {
                Some(*at)
            }
            _ => None,
        }
    }

    /// Whether the errors describe the same failure. Source labels and bound-binder
    /// spellings are presentation; the variant, semantic payload, and free identities
    /// distinguish failures. Callers compare source nodes or failing graph positions
    /// separately, so independent sites remain independent.
    pub fn same_defect(&self, other: &InferError) -> bool {
        fn identity(error: &InferError) -> (InferError, Vec<Type>) {
            let mut error = error.clone();
            match &mut error {
                InferError::UnresolvedInfer { id, at } => {
                    *id = InferVarId(0);
                    at.clear();
                }
                InferError::IncompatibleBounds { origin, .. }
                | InferError::DomainJoinConflict { origin, .. }
                | InferError::TupleWidthConflict { origin, .. } => origin.clear(),
                InferError::MissingField { at, .. }
                | InferError::ExpectedFunction { at, .. }
                | InferError::EmptyCase { at }
                | InferError::UnresolvedHole { at }
                | InferError::UnresolvedBoundedHole { at }
                | InferError::UnresolvedPartial { at, .. }
                | InferError::UnresolvedTupleWidth { at, .. }
                | InferError::TypeParamEscapes { at, .. }
                | InferError::MutInCompositeType { at, .. }
                | InferError::PlaceValueActsOnPlace { at, .. } => at.clear(),
                _ => {}
            }
            let types = std::cell::RefCell::new(Vec::new());
            error.map_types(&mut |ty| {
                fn erase_binder_spelling(ty: &mut Type) {
                    ty.walk_children_mut(erase_binder_spelling);
                    match ty {
                        Type::Fun { binder, .. } => *binder = crate::ccl::FunBinder::None,
                        Type::DepTuple(components) => {
                            components.iter_mut().for_each(|(name, _)| *name = None);
                        }
                        Type::Family { binders, .. } => {
                            binders.iter_mut().for_each(|(name, _)| *name = None);
                        }
                        _ => {}
                    }
                }
                let mut ty = ty.canonical();
                erase_binder_spelling(&mut ty);
                types.borrow_mut().push(ty);
                Type::Hole
            });
            (error, types.into_inner())
        }
        let ((left, left_types), (right, right_types)) = (identity(self), identity(other));
        if left_types.len() != right_types.len()
            || !left_types
                .iter()
                .zip(&right_types)
                .all(|(a, b)| a.same_with_witnesses(b))
        {
            return false;
        }
        match (&left, &right) {
            (
                InferError::NoJoinOverBinder {
                    binders: a,
                    reads: ar,
                    predicate: ap,
                    position: ax,
                    site: asite,
                    fed_elsewhere: af,
                },
                InferError::NoJoinOverBinder {
                    binders: b,
                    reads: br,
                    predicate: bp,
                    position: bx,
                    site: bsite,
                    fed_elsewhere: bf,
                },
            ) => {
                a == b
                    && ar == br
                    && ax == bx
                    && asite == bsite
                    && af == bf
                    && crate::ccl::ty::eq_term_modulo_ty_slots(ap, bp)
            }
            _ => left == right,
        }
    }

    /// Rewrite every binder this error renders through `rename`: each type it
    /// carries ([`Self::map_types`]), and the binders and predicate a
    /// [`InferError::NoJoinOverBinder`] names.
    ///
    /// The callers are the diagnostic boundaries in
    /// [`compile_program`](crate::ccl::context::compile_program), which respell
    /// the binders [`crate::ccl::mut_read`] names a mutable variable's reads with
    /// (see [`read_respelling`](crate::ccl::mut_read::read_respelling)). A
    /// message is the only thing downstream of this: an error has left inference
    /// by the time it arrives, so nothing reasons with the types again.
    pub(crate) fn respell(&mut self, vars: &mut dyn Vars, rename: &Subst) {
        if let InferError::NoJoinOverBinder {
            binders,
            reads,
            predicate,
            ..
        } = self
        {
            // A variable read at two places has two read binders, and is listed once.
            binders.retain(|binder| match rename.renamed(binder) {
                Some(variable) => {
                    if !reads.contains(variable) {
                        reads.push(variable.clone());
                    }
                    false
                }
                None => true,
            });
            *predicate = Rc::new(rename.apply_expr_in(vars, predicate));
        }
        self.map_types(&mut |ty| rename.apply_type_in(vars, ty));
    }

    /// Rewrite every type this error renders through `f`.
    ///
    /// Every type the variants carry is mapped, the trait-instance base types
    /// included. A rewrite that means nothing for a base type costs nothing
    /// there, and the alternative is a list of exceptions each of which has to
    /// stay true as the variants change.
    pub(crate) fn map_types(&mut self, f: &mut dyn FnMut(&Type) -> Type) {
        let mut each = |ty: &mut Type| *ty = f(ty);
        let mut each_requirement = |r: &mut StatedRequirement| {
            r.accepted.iter_mut().for_each(&mut each);
            for (_, accepted) in r.siblings.iter_mut() {
                accepted.iter_mut().for_each(&mut each);
            }
        };
        match self {
            InferError::TypeMismatch {
                found, expected, ..
            } => {
                each(found);
                if let Some(expected) = expected {
                    each(expected);
                }
            }
            InferError::NotProven {
                found, expected, ..
            } => {
                each(found);
                each(expected);
            }
            InferError::MissingField { found, .. } => each(found),
            InferError::ExpectedFunction { found, .. } => each(found),
            InferError::AnnotationMismatch {
                annotation,
                inferred,
            } => {
                each(annotation);
                each(inferred);
            }
            InferError::PatternWidthMismatch { inferred, .. } => each(inferred),
            InferError::PolyAnnotationMismatch {
                annotation,
                inferred,
            } => {
                each(annotation);
                inferred.map_types(&mut each);
            }
            InferError::DomainJoinConflict { domains, .. } => {
                domains.iter_mut().for_each(&mut each)
            }
            InferError::NoTraitInstance {
                found, accepted, ..
            } => {
                each(found);
                accepted.iter_mut().for_each(&mut each);
            }
            InferError::LookupPositionsNotComparable { collection, .. } => each(collection),
            InferError::CollectionsNotComparable { collections, .. } => {
                collections.iter_mut().for_each(&mut each)
            }
            InferError::UnsatisfiableOperand { requirements } => {
                requirements.iter_mut().for_each(&mut each_requirement)
            }
            InferError::RequirementContradictsBound {
                requirements,
                required,
                found,
            } => {
                requirements.iter_mut().for_each(&mut each_requirement);
                each(required);
                each(found);
            }
            InferError::WrittenClause { error, .. } => error.map_types(f),
            InferError::MutInCompositeType { ty, .. } => each(ty),
            InferError::PlaceValueActsOnPlace { ty, .. } => each(ty),
            InferError::ScopeViolation { ty, .. } => each(ty),
            InferError::OpaqueEscape { ty, .. } => each(ty),
            InferError::InstanceCallContains { at, within, .. } => {
                at.iter_mut().for_each(|(_, t)| each(t));
                within.iter_mut().for_each(|(_, t)| each(t));
            }
            InferError::UnresolvedMethod { receiver, .. } => receiver.iter_mut().for_each(each),
            InferError::RecordLabel { receiver, .. } => each(receiver),
            InferError::CopyRefinement { receiver, argument } => {
                each(receiver);
                each(argument);
            }
            // No type to render: these carry a name, an id, a rendered label, or (the
            // binder join) a term `respell` rewrites.
            InferError::UnboundVariable(_)
            | InferError::NoJoinOverBinder { .. }
            | InferError::InertStatement { .. }
            | InferError::NoOutput
            | InferError::VariablePastItsScope { .. }
            | InferError::CapabilityNotStated { .. }
            | InferError::CapabilityBeyondBound { .. }
            | InferError::CapabilityBeyondClause { .. }
            | InferError::ReadAfterWrite { .. }
            | InferError::PredicateCauses { .. }
            | InferError::ClauseNamesNoVariable { .. }
            | InferError::CapabilityBeyondSignature { .. }
            | InferError::NestedTransaction { .. }
            | InferError::UnorderedLoop { .. }
            | InferError::ExceptionEscapes { .. }
            | InferError::ExceptCatchesNothing { .. }
            | InferError::ExceptAroundEveryRaise { .. }
            | InferError::ExceptTakesPart { .. }
            | InferError::ExceptionHoldsAFunction { .. }
            | InferError::TransactionOutsideBlock { .. }
            | InferError::WrongTransactionRealm { .. }
            | InferError::EmptyTransaction
            | InferError::EscapesItsVariable { .. }
            | InferError::HandsOutItsVariable { .. }
            | InferError::HandsOutAWriter { .. }
            | InferError::UnresolvedTraitFunction { .. }
            | InferError::Unsupported(_)
            | InferError::Place { .. }
            | InferError::EmptyCase { .. }
            | InferError::UnhandledConstructors { .. }
            | InferError::UnprovenUnreachableArms { .. }
            | InferError::UnresolvedHole { .. }
            | InferError::UnresolvedBoundedHole { .. }
            | InferError::UnresolvedInfer { .. }
            | InferError::UnresolvedPartial { .. }
            | InferError::UnresolvedTupleWidth { .. }
            | InferError::IncompatibleBounds { .. }
            | InferError::TupleWidthConflict { .. }
            | InferError::TypeParamEscapes { .. }
            | InferError::ParamReadsBinder { .. }
            | InferError::ConstantFamilyReadsBinder { .. }
            | InferError::AmbiguousReceiver { .. }
            | InferError::MethodArity { .. }
            | InferError::CallArity { .. }
            | InferError::DefinitionCycle { .. }
            | InferError::MissingRequirement { .. }
            | InferError::MonomorphicPolyBinding { .. }
            | InferError::InstanceAfterUse { .. }
            | InferError::InstanceOfAnotherModule { .. }
            | InferError::InstanceCallsItself { .. }
            | InferError::MutWriteToNonMutable { .. } => {}
        }
    }
}

/// An [`InferError`] paired with the node it was raised at, and the other source
/// positions it involves.
///
/// This is what [`infer`] returns on failure, so the blame node travels with the
/// error it belongs to. The node is not optional: inference builds these through
/// the inference contexts' `raise` (the `Typing` trait's one error affordance) or
/// the equivalent stamp in the coalesce walk, both of which supply the node whose
/// rule is running, and the post-inference checks stamp the node they are
/// visiting. An inference error that has lost track of its node is
/// unrepresentable.
///
/// A [`Located`](crate::ccl::provenance::Located) beside its related positions rather than a `Located<InferError>`:
/// the positions are the failing edge's, which only inference has.
#[derive(Debug, Clone, PartialEq)]
pub struct LocatedInferError {
    /// The underlying inference error.
    pub error: InferError,
    /// The node whose typing rule raised the error.
    pub node_id: NodeId,
    /// The nodes of the errors merged into this one, each raising it too: a bounds
    /// conflict met in two copies of one run's code is one error, raised at each
    /// (`push_coalesce_err`). Boxed, rarely non-empty, to keep every
    /// `Result<_, LocatedInferError>` under `clippy::result_large_err`'s threshold.
    pub also: Box<[NodeId]>,
    /// The other source positions the error involves, each a secondary label: where the
    /// failing edge's value came from and what demanded it, when either is elsewhere
    /// (`src/ccl/design/diagnostics.md`, "Secondary labels").
    pub related: RelatedPositions,
}

/// The positions an error involves besides its own node: at most one per
/// [`RelatedRole`] and a collection of bound contributions, behind one thin pointer.
/// Every inference rule returns a
/// [`LocatedInferError`], so it stays under `clippy::result_large_err`'s threshold, and
/// an error rarely has any.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct RelatedPositions(Option<Box<RelatedData>>);

#[derive(Debug, Clone, Default, PartialEq)]
struct RelatedData {
    roles: [Option<Related>; 6],
    contributions: Vec<BoundContribution>,
}

/// A concrete bound contributing to a position that failed to coalesce.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundContribution {
    pub origin: crate::ccl::infer_var::Origin,
    pub ty: Type,
}

impl RelatedPositions {
    /// Each position: the value's, the demand's, another place feeding the target, a nested
    /// transaction's commit, its block, then the function returning the value.
    pub fn iter(&self) -> impl Iterator<Item = &Related> {
        self.0.iter().flat_map(|slots| slots.roles.iter().flatten())
    }

    /// Each concrete contribution, kept separately from the one position per role.
    pub fn contributions(&self) -> impl Iterator<Item = &BoundContribution> {
        self.0.iter().flat_map(|data| data.contributions.iter())
    }

    pub(crate) fn add_contribution(&mut self, origin: crate::ccl::infer_var::Origin, ty: Type) {
        let data = self.0.get_or_insert_with(Box::default);
        let contribution = BoundContribution { origin, ty };
        if !data.contributions.contains(&contribution) {
            data.contributions.push(contribution);
        }
    }

    /// Record `related` in its role's slot.
    pub(crate) fn set(&mut self, related: Related) {
        let slot = match related.role {
            RelatedRole::Value => 0,
            RelatedRole::Demand => 1,
            RelatedRole::OtherFeed => 2,
            RelatedRole::Commit => 3,
            RelatedRole::Block => 4,
            RelatedRole::Function => 5,
        };
        self.0.get_or_insert_with(Box::default).roles[slot] = Some(related);
    }
}

/// A source position an error involves besides the node it was raised at.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Related {
    /// Where the position is.
    pub origin: crate::ccl::infer_var::Origin,
    /// What the position contributed to the failing edge.
    pub role: RelatedRole,
}

/// What a [`Related`] position contributed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelatedRole {
    /// The value on the failing edge's left came from here.
    Value,
    /// The demand on the failing edge's right was stated here.
    Demand,
    /// The target of a feed the error is about is fed here as well.
    OtherFeed,
    /// A nested transaction's commit, where a use of the definition holding it is the error's.
    Commit,
    /// The `with begin():` block a nested transaction is in.
    Block,
    /// The function returning the value the error is at.
    Function,
}

impl RelatedRole {
    /// The secondary label's text.
    pub fn label(self) -> &'static str {
        match self {
            RelatedRole::Value => "the value comes from here",
            RelatedRole::Demand => "required here",
            RelatedRole::OtherFeed => "the target is also fed here",
            RelatedRole::Commit => "this commits",
            RelatedRole::Block => "inside this block",
            RelatedRole::Function => "returned by this function",
        }
    }
}

impl LocatedInferError {
    /// `error` raised at `node_id`, with no related positions.
    pub fn new(error: InferError, node_id: NodeId) -> Self {
        LocatedInferError {
            error,
            node_id,
            also: Box::default(),
            related: RelatedPositions::default(),
        }
    }

    /// This error with the origins of the failing edge's two sides
    /// ([`ConstrainCache::take_failure`](crate::ccl::infer::solver::ConstrainCache::take_failure))
    /// as related positions, each one the error's own node is not.
    pub fn with_failure(
        mut self,
        (value, demand): (
            Option<crate::ccl::infer_var::Origin>,
            Option<crate::ccl::infer_var::Origin>,
        ),
    ) -> Self {
        let own = crate::ccl::infer_var::Origin::Node(self.node_id);
        for (origin, role) in [(value, RelatedRole::Value), (demand, RelatedRole::Demand)] {
            if let Some(origin) = origin
                && origin != own
                && !self.related.iter().any(|r| r.origin == origin)
            {
                self.related.set(Related { origin, role });
            }
        }
        self
    }
}

impl LocatedInferError {
    /// Say that a [`InferError::NoJoinOverBinder`]'s target is fed from more than one place,
    /// one of them at `other`: a loop variable it names would key the rows of a target fed
    /// from one place (`src/ccl/design/type-inference.md`, "A history's value may depend on
    /// its position"). Any other error is unchanged.
    pub(crate) fn fed_elsewhere(&mut self, other: NodeId) {
        if let InferError::NoJoinOverBinder { fed_elsewhere, .. } = &mut self.error {
            *fed_elsewhere = true;
            self.related.set(Related {
                origin: crate::ccl::infer_var::Origin::Node(other),
                role: RelatedRole::OtherFeed,
            });
        }
    }

    /// Rewrite every type the diagnostic renders through `f`: the error's and its contribution
    /// labels'.
    pub(crate) fn map_types(&mut self, f: &mut dyn FnMut(&Type) -> Type) {
        self.error.map_types(f);
        if let Some(data) = &mut self.related.0 {
            for contribution in &mut data.contributions {
                contribution.ty = f(&contribution.ty);
            }
        }
    }

    /// Respell the types in the diagnostic and its contribution labels together.
    pub(crate) fn respell(&mut self, vars: &mut dyn Vars, rename: &Subst) {
        self.error.respell(vars, rename);
        if let Some(data) = &mut self.related.0 {
            for contribution in &mut data.contributions {
                contribution.ty = rename.apply_type_in(vars, &contribution.ty);
            }
        }
    }

    /// An annotation mismatch raised at the annotation's occurrence instead, so it
    /// reports at the type the source writes: `String` in `x: String = 5`. Any other
    /// error, or a binder with no annotation, is unchanged
    /// (`src/ccl/design/provenance.md`, "Labels, pattern heads and annotations").
    pub(crate) fn at_annotation(mut self, annotation: Option<&crate::ccl::Annotation>) -> Self {
        if let Some(annotation) = annotation
            && matches!(
                self.error,
                InferError::AnnotationMismatch { .. } | InferError::PolyAnnotationMismatch { .. }
            )
        {
            self.node_id = annotation.occurrence.id();
        }
        self
    }
    /// Name what a [`InferError::TypeParamEscapes`] reaches, for the typing rule that
    /// knows it; any other error, or one already naming its target, is unchanged.
    pub(crate) fn with_escape_target(mut self, named: EscapeTarget) -> Self {
        if let InferError::TypeParamEscapes { target, .. } = &mut self.error
            && target.is_none()
        {
            *target = Some(named);
        }
        self
    }
}

/// What a value of a type parameter's type reaches when it escapes its definition
/// ([`InferError::TypeParamEscapes`]).
#[derive(Debug, Clone, PartialEq)]
pub enum EscapeTarget {
    /// The argument of a call to `function`.
    Argument { function: String },
    /// A contribution to the feed `channel`.
    Feed { channel: String },
}

#[cfg(test)]
impl LocatedInferError {
    /// The bare errors of a located list, dropping the blame nodes.
    ///
    /// **Test-only.** Tests assert on error *payloads* and have no projection to
    /// resolve ids against; a diagnostic path must never discard the pairing, so
    /// there is no production affordance for doing it. Gated on `test`: the suite is
    /// this crate's test build.
    pub fn bare(located: Vec<Self>) -> Vec<InferError> {
        located.into_iter().map(|l| l.error).collect()
    }
}

/// `debug` with every `node_id: NodeId(…)` and `occurrence: Occurrence(NodeId(…))` field
/// removed: an occurrence compares equal to any other ([`crate::ccl::Occurrence`]).
fn without_node_ids(debug: &str) -> String {
    [
        ("node_id: NodeId(", ")"),
        ("occurrence: Occurrence(NodeId(", "))"),
    ]
    .into_iter()
    .fold(debug.to_string(), |debug, (field, close)| {
        let mut out = String::with_capacity(debug.len());
        let mut rest = debug.as_str();
        while let Some(start) = rest.find(field) {
            out.push_str(&rest[..start]);
            let after = &rest[start + field.len()..];
            rest = after
                .find(close)
                .map_or("", |end| &after[end + close.len()..]);
        }
        out.push_str(rest);
        out
    })
}

/// The hidden structural difference between types whose text in the message is identical.
/// `written_expected` and `written_found` come from the message's
/// [`crate::ccl::chl_print::Writer`]. Predicate node ids carry provenance and are excluded
/// from the structural comparison.
fn identical_rendering_hint(
    expected: &Type,
    found: &Type,
    written_expected: &str,
    written_found: &str,
) -> Option<String> {
    if written_expected != written_found {
        return None;
    }
    // A predicate's node ids name where its nodes came from, not what the type says, so the
    // comparison skips them.
    let (a, b) = (
        without_node_ids(&format!("{expected:?}")),
        without_node_ids(&format!("{found:?}")),
    );
    let Some(at) = a
        .char_indices()
        .zip(b.chars())
        .find(|((_, x), y)| x != y)
        .map(|((i, _), _)| i)
    else {
        // No character disagrees. Either one structure is a *prefix* of the other — the
        // difference is depth, something wrapping one side and not the other — or the two
        // are structurally identical, in which case the types are not what disagree at all
        // and the rule that rejected them is where to look.
        if a.len() == b.len() {
            return Some(
                "note: these are structurally identical, not merely identical as printed — \
                 so the disagreement is not in the types. Look at the rule that rejected \
                 them: it failed on something the types do not carry (a witness range read \
                 from the index, a kind obligation, a scope) rather than on their shape."
                    .to_string(),
            );
        }
        let (shorter, longer, which) = if a.len() < b.len() {
            (a.len(), b.len(), "found")
        } else {
            (b.len(), a.len(), "expected")
        };
        return Some(format!(
            "note: these render identically, and structurally one is a prefix of the other \
             — `{which}` carries {} more characters of structure ({longer} vs {shorter}), so \
             the two differ in *depth*: a wrapper on one side that the other lacks",
            longer - shorter
        ));
    };
    // A window wide enough to name the constructor that differs, narrow enough to read.
    let window = |s: &str| {
        let start = s[..at.min(s.len())]
            .char_indices()
            .rev()
            .nth(60)
            .map_or(0, |(i, _)| i);
        let end = s
            .char_indices()
            .skip_while(|(i, _)| *i < at)
            .nth(60)
            .map_or(s.len(), |(i, _)| i);
        s[start..end].to_string()
    };
    Some(format!(
        "note: these render identically — they differ where the written type does not \
         look, most often a refinement predicate's own types or a sum's binder. First structural difference:\n             expected: …{}…\n    found:    …{}…",
        window(&a),
        window(&b)
    ))
}

/// The hint for a variant meeting `Option`, such as a `` case `some(v): `` arm on a checked
/// lookup: `Option` is nominal, so a backtick tag neither builds nor matches one
/// (`docs/chl-spec.md`, "3.15 Variant constructors").
fn option_variant_hint(type_a: &Type, type_b: &Type) -> Option<&'static str> {
    let is_option = |t: &Type| t.peel_refinements().option_payload().is_some();
    let is_variant = |t: &Type| matches!(t.peel_refinements(), Type::Variant(..));
    (is_option(type_a) && is_variant(type_b) || is_variant(type_a) && is_option(type_b)).then_some(
        "hint: `Option` is a nominal type, not a variant: build one with `Option::some(v)` or \
         `Option::none`, and match one with `case Option::some(v):` and `case Option::none:`",
    )
}

/// The hint for tuples of different widths, whether one is found where the other is required
/// or the two meet at one position.
const TUPLE_WIDTH_HINT: &str =
    "hint: a tuple's width is part of its type, so tuples of different widths are different types";

/// How many components the plain or dependent tuple `ty` has.
fn tuple_width(ty: &Type) -> Option<usize> {
    match ty {
        Type::Tuple(ts) => Some(ts.len()),
        Type::DepTuple(cs) => Some(cs.len()),
        _ => None,
    }
}

/// The hint for a call whose function, known only once inference solves it, takes a parameter
/// list of another length than the arguments the call passes: the late form of
/// [`InferError::CallArity`], for a callee read through a field or returned by another call.
/// `expected` is the function the call expects and `found` the one it reached.
fn call_arity_hint(ctx: &str, expected: &Type, found: &Type) -> Option<String> {
    let length = |ty: &Type| match ty.peel_refinements() {
        Type::Fun { binder, .. } => Some(binder.parameter_count().unwrap_or(1)),
        _ => None,
    };
    let (args, params) = (length(expected)?, length(found)?);
    (ctx == "this call" && args != params).then(|| {
        format!(
            "hint: the function takes {params} argument{}, got {args}",
            if params == 1 { "" } else { "s" }
        )
    })
}

/// The note for a key domain that a `Map` or `Set` key type refuses because the domain has a
/// record field the key type does not name. Record width subtyping holds elsewhere, so the
/// mismatch alone does not say why: the collection compares its keys by every field they carry
/// (`src/ccl/design/collections.md`, "The six collection types").
fn extra_key_field_note(
    expected: &Type,
    found: &Type,
    w: &crate::ccl::chl_print::Writer,
) -> Option<String> {
    let [witness] = expected.sum()? else {
        return None;
    };
    let crate::ccl::ty::TypeKind::LosslessSubtypesOf(key) = witness.type_kind() else {
        return None;
    };
    let path = extra_field(found, &key)?;
    Some(format!(
        "note: the key type `{}` has no field `{path}`, and a `Map` or `Set` compares its keys \
         by every field they carry",
        w.ty(&key)
    ))
}

/// The path to the first record field of `found` that `key` does not name, through the fields,
/// tuple positions and variant arms the two share.
fn extra_field(found: &Type, key: &Type) -> Option<String> {
    match (found.peel_refinements(), key.peel_refinements()) {
        (Type::Record(found), Type::Record(key)) => {
            found
                .iter()
                .find_map(|(name, ty)| match key.iter().find(|(n, _)| n == name) {
                    None => Some(name.name().to_string()),
                    Some((_, key_ty)) => {
                        extra_field(ty, key_ty).map(|path| format!("{}.{path}", name.name()))
                    }
                })
        }
        (Type::Tuple(found), Type::Tuple(key)) if found.len() == key.len() => found
            .iter()
            .zip(key)
            .enumerate()
            .find_map(|(i, (f, k))| extra_field(f, k).map(|path| format!("{i}.{path}"))),
        (Type::Variant(found, _), Type::Variant(key, _)) => found.iter().find_map(|(tag, ty)| {
            let (_, key_ty) = key.iter().find(|(t, _)| t == tag)?;
            extra_field(ty, key_ty).map(|path| format!("{tag}.{path}"))
        }),
        _ => None,
    }
}

/// The hint for a product mismatch: named versus positional fields, incompatible tuple widths,
/// or a fixed-width tuple required from an open tuple bound. A type parameter found is read at
/// its bound, which is all its definition knows.
fn product_keying_hint(expected: &Type, found: &Type) -> Option<&'static str> {
    let found = match found {
        Type::Param(p) => p.bound.as_ref().unwrap_or(found),
        _ => found,
    };
    match (expected, found) {
        (Type::Record(_), Type::Tuple(_) | Type::OpenTuple(_))
        | (Type::Tuple(_) | Type::OpenTuple(_), Type::Record(_)) => Some(
            "hint: a record is keyed by field *name* and a tuple by *position* — a record \
             has no `.0` and a tuple has no named fields, so project a record with \
             `.name` and a tuple with `.0`",
        ),
        // A dependent tuple has a width as a plain one does: the keys of a comprehension over
        // several generators, one per generator.
        (Type::Tuple(_) | Type::DepTuple(_), Type::Tuple(_) | Type::DepTuple(_))
            if tuple_width(expected) != tuple_width(found) =>
        {
            Some(TUPLE_WIDTH_HINT)
        }
        // An open tuple found is a type parameter's bound.
        (Type::Tuple(_), Type::OpenTuple(_)) => Some(
            "hint: an open tuple `{A, ..}` fixes no width, so a value bounded by one \
             cannot be taken apart as a tuple of any one width",
        ),
        _ => None,
    }
}

/// The hint for a key that cannot be shown to lie in a `Map`'s domain: an attempted lookup.
///
/// A collection's domain is not a type an ordinary value inhabits: a `Map`'s is that
/// collection's own present-key domain. So a bare `Int` key, literal or not, fails the edge, and
/// the raw mismatch reads as an internal confusion rather than as what it is, a lookup whose
/// proof obligation cannot be discharged. An `Array(3, 𝑇)`'s range domain `0..3` is left to its
/// own message, which already says it wanted an index in the range. Two forms raise the edge, so
/// the diagnosis is type-directed rather than attached to either: an application `c(k)` relates
/// its argument to the domain, and `c[k]!` relates the key to it through the checked lookup's
/// refinement.
///
/// The checked subscript is specified in `docs/chl-spec.md`, "3.9 Subscript and attribute
/// access". The proof for unwrapping its result is described in `src/ccl/design/collections.md`,
/// "The checked lookup's refinement".
fn undischarged_index_hint(
    type_a: &Type,
    type_b: &Type,
    w: &crate::ccl::chl_print::Writer,
) -> Option<String> {
    /// A **present-key domain** — `{𝐾 | __elem ▷ (𝑚 ▷ collection_contains)}`, how a keyed
    /// collection states which keys it holds. Its sole producer is `present_key_domain` in
    /// `src/ccl/lower/exprs.rs`, and the test is the shape that function builds.
    ///
    /// Recognizing the predicate rather than asking whether *any* refinement is present is
    /// what keeps the hint to the case it describes. A literal's type is the singleton
    /// `{Int | __elem == 5}`, so "carries a refinement" holds of every literal: it fires on
    /// any mismatch with a literal on one side, names the literal's own type as the
    /// collection's domain, and advises a checked lookup where no lookup occurs. A range
    /// domain stays excluded for the reason it always was — its mismatch already reads as
    /// what it is, and the checked form fails on it identically.
    fn is_present_key_domain(ty: &Type) -> bool {
        ty.refinements()
            .iter()
            .any(crate::ccl::ty::Refinement::is_collection_membership)
    }
    // Read whichever side is the domain. The two are not in a fixed order here: which one
    // the solver reports as "expected" depends on where the edge was raised, and an
    // application's domain can be reported from either side of it.
    let (domain, index) = match (is_present_key_domain(type_a), is_present_key_domain(type_b)) {
        (true, false) => (type_a, type_b),
        (false, true) => (type_b, type_a),
        // Neither side is a present-key domain (an ordinary mismatch, which keeps its
        // unadorned message), or both are (a genuine domain-vs-domain edge, where the
        // index is not what went wrong).
        _ => return None,
    };
    // A lookup's index is a value of the key type, never a function: a function on the other
    // side is a collection the domain was required to belong to (a kind's sum), not an index.
    if matches!(index.peel_refinements(), Type::Fun { .. }) {
        return None;
    }
    Some(format!(
        "hint: `{}` is not known to lie in the collection's domain `{}`, so this lookup is \
         not provably total. The key's type or an enclosing guard can establish membership. \
         Write `c[k]` to get `some(v)` or `none` for any key.",
        w.ty(index),
        w.ty(domain)
    ))
}

impl std::fmt::Debug for InferError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // One numbering of inference variables for every type the message writes.
        let w = crate::ccl::chl_print::Writer::default();
        match self {
            InferError::UnboundVariable(name) => write!(f, "Unbound variable: '{}'", name),
            InferError::InertStatement { expression: false } => {
                write!(
                    f,
                    "this statement causes nothing, so it does nothing: remove it"
                )
            }
            InferError::InertStatement { expression: true } => write!(
                f,
                "this statement causes nothing and its value is discarded, so it does nothing: \
                 remove it, or write `_ = …` to compute it and keep nothing"
            ),
            InferError::NoOutput => write!(
                f,
                "this program causes no `AffectWorld`, so running it outputs nothing: write what \
                 it computes to a sink, such as `std::io::stdout::writeln`"
            ),
            InferError::CapabilityNotStated { item } => write!(
                f,
                "this has `{item}`, which the function type it must have does not state"
            ),
            InferError::CapabilityBeyondBound { item } => write!(
                f,
                "this has `{item}`, which the bound of the clause variable it reaches takes away"
            ),
            InferError::PredicateCauses { item } => write!(
                f,
                "this causes `{item}` inside a refinement predicate, which is part of a type and \
                 causes nothing"
            ),
            InferError::WrittenClause { error, .. } => error.fmt(f),
            InferError::ClauseNamesNoVariable { item, .. } => write!(
                f,
                "`{item}` names no variable in scope of the kind it takes: `Write` and `Read` \
                 take an induction variable, `WriteCell` and `ReadCell` a transactional one, and \
                 `Append` a feed"
            ),
            InferError::EmptyTransaction => write!(
                f,
                "this `with begin():` block does nothing: it writes no cell \
                 and feeds nothing (`out << …`), directly or through a call"
            ),
            InferError::TransactionOutsideBlock { required } => write!(
                f,
                "this requires `{required}` outside a `with begin():` block, whose body is what \
                 supplies one: it reads or writes a root cell, or calls a function \
                 that does; `await_final(x)` reads `x`'s final committed value outside a block"
            ),
            InferError::WrongTransactionRealm { active, required } => write!(
                f,
                "this requires `{required}`, but the enclosing block supplies `{active}`"
            ),
            InferError::EscapesItsVariable { item, every: false } => write!(
                f,
                "this returns a function that has `{item}`, whose variable this function binds; \
                 the returned function would outlive it"
            ),
            InferError::EscapesItsVariable { item, every: true } => write!(
                f,
                "this returns a function that has `{item}`, which names every variable, a \
                 variable this function binds among them; the returned function would outlive it"
            ),
            InferError::HandsOutItsVariable {
                item,
                every,
                target,
                appends,
            } => write!(
                f,
                "this {} to `{target}` a function that has `{item}`, {} ends before `{target}` \
                 does; `{target}` would hold the function past it",
                if *appends { "appends" } else { "writes" },
                if *every {
                    "which names every variable, and one of them"
                } else {
                    "whose variable"
                }
            ),
            InferError::HandsOutAWriter {
                effect,
                target,
                appends,
            } => write!(
                f,
                "this {} to `{target}` a function causing `{effect}`, but a place's value type \
                 cannot have a function type that appends to a feed or writes a mutable variable, \
                 so a place would be inside a place",
                if *appends { "appends" } else { "writes" },
            ),
            InferError::NestedTransaction { through_use, top } => {
                let what = match top {
                    Some(top) => {
                        format!("has `{top}`, which holds `RunTransaction`, so it may commit")
                    }
                    None => "commits a transaction".to_string(),
                };
                if *through_use {
                    write!(
                        f,
                        "this passes a function that {what}, and the definition calls it inside a \
                         `with begin():` block's body; transactions do not nest"
                    )
                } else {
                    write!(
                        f,
                        "this {what} inside a `with begin():` block's body, directly or through a \
                         call; transactions do not nest"
                    )
                }
            }
            InferError::UnorderedLoop {
                why,
                detail,
                at_use: false,
            } => write!(
                f,
                "this loop runs in its source's position order, since {why}, but this source has \
                 {detail}"
            ),
            InferError::UnorderedLoop {
                why,
                detail,
                at_use: true,
            } => write!(
                f,
                "this call runs a loop in its source's position order, since {why}, but the \
                 source this call gives it has {detail}"
            ),
            // A compiler trait takes no associated type, so the hint is for a program's trait.
            InferError::CapabilityBeyondSignature { item, compiler } => {
                write!(
                    f,
                    "this has `{item}`, which the trait's signature does not list"
                )?;
                if !compiler {
                    write!(
                        f,
                        "; an associated type bounded by `Effect` lets instances differ"
                    )?;
                }
                Ok(())
            }
            InferError::ExceptionEscapes { ty } => write!(
                f,
                "this raises `{ty}`, which nothing catches: no exception may escape the program"
            ),
            InferError::ExceptionHoldsAFunction { ty } => write!(
                f,
                "an exception of type `{ty}`, which holds a function, is not compiled yet"
            ),
            InferError::ExceptTakesPart { clause, raised } => write!(
                f,
                "this `except {clause}` would catch some exceptions of type `{raised}` and not \
                 others; catch a type holding all of `{raised}`, and test the value in the clause"
            ),
            InferError::ExceptAroundEveryRaise {
                clause,
                top,
                variable: false,
            } => write!(
                f,
                "this `except {clause}` is around a call that may cause `{top}`, which raises \
                 every type, so a clause would catch some exceptions of a type and not others; \
                 state the types the call raises instead, taking `Raise(*)` away"
            ),
            InferError::ExceptAroundEveryRaise {
                clause,
                top,
                variable: true,
            } => write!(
                f,
                "this `except {clause}` is around a call that may cause `{top}`, whose bound \
                 holds `Raise(*)`, so a clause would catch some exceptions of a type and not \
                 others; state the types the call raises beside `{top}`, as `causes {top}, \
                 Raise({clause})` does, taking `Raise(*)` out of its bound"
            ),
            InferError::ExceptCatchesNothing { ty } => write!(
                f,
                "this `except {ty}` catches nothing its `try` block raises"
            ),
            InferError::CapabilityBeyondClause { item } => write!(
                f,
                "this has `{item}`, which the definition's clause, bounded by `only` or \
                 `nothing`, does not list"
            ),
            InferError::ReadAfterWrite { item, reference } => write!(
                f,
                "this has `{item}` after a write that can change `{reference}`, and a path in \
                 a clause or a written function type names what `{reference}` names when the \
                 function starts"
            ),
            InferError::VariablePastItsScope { member, item } => write!(
                f,
                "`{member}` is public and its type has `{item}`, which names an induction variable \
                 of this module, which only this module may read or write: take the variable as a \
                 `Mut` parameter, feed its values out through a public feed, or bind its value at \
                 the position you want to a public member"
            ),
            InferError::NotProven {
                ctx,
                found,
                expected,
                why,
            } => {
                use crate::ccl::infer::solver::smt::{RLIMIT, Undecided};
                write!(
                    f,
                    "Could not prove the type of {ctx}: expected {}, found {}; ",
                    w.ty(expected),
                    w.ty(found),
                )?;
                match why {
                    Undecided::ResourceLimit => write!(
                        f,
                        "the SMT solver did not decide this within its resource limit of \
                         {RLIMIT} units"
                    )?,
                    Undecided::Incomplete(reason) => {
                        write!(f, "the SMT solver could not decide this ({reason})")?
                    }
                }
                write!(
                    f,
                    "\n  hint: simplify the refinement predicates on either side"
                )
            }
            InferError::TypeMismatch {
                ctx,
                found,
                expected,
            } => match expected {
                // Both sides known: name the demand, then the value that failed it.
                Some(expected) => {
                    let expected_text = w.ty(expected);
                    let found_text = w.ty(found);
                    write!(
                        f,
                        "Type mismatch for {ctx}: expected {expected_text}, found {found_text}"
                    )?;
                    if let Some(hint) = product_keying_hint(expected, found) {
                        write!(f, "\n  {hint}")?;
                    }
                    if let Some(note) = extra_key_field_note(expected, found, &w) {
                        write!(f, "\n  {note}")?;
                    }
                    if let Some(hint) = call_arity_hint(ctx, expected, found) {
                        write!(f, "\n  {hint}")?;
                    }
                    if let Some(hint) = option_variant_hint(expected, found) {
                        write!(f, "\n  {hint}")?;
                    }
                    if let Some(hint) = undischarged_index_hint(found, expected, &w) {
                        write!(f, "\n  {hint}")?;
                    }
                    // Last: it fires only when the two render identically, which the
                    // hints above have already had their chance to explain.
                    if let Some(hint) =
                        identical_rendering_hint(expected, found, &expected_text, &found_text)
                    {
                        write!(f, "\n  {hint}")?;
                    }
                    Ok(())
                }
                // A one-sided violation (`ExtraTag`): the `ctx` says what is wrong and
                // there is no second type the demand could be.
                None => write!(f, "Type mismatch for {ctx}: found {}", w.ty(found)),
            },
            InferError::NoTraitInstance {
                trait_,
                position,
                found,
                accepted,
                at,
            } => {
                // A trait with no instance accepting anything at the position, as one a
                // module declares no instance of, has no type to list.
                let found = w.ty(found);
                if accepted.is_empty() {
                    return write!(
                        f,
                        "No {trait_} instance for {at}: operand {} is {found}, and no instance \
                         of `{trait_}` accepts a type there",
                        position + 1,
                    );
                }
                let accepted = accepted
                    .iter()
                    .map(|t| w.ty(t))
                    .collect::<Vec<_>>()
                    .join(" or ");
                write!(
                    f,
                    "No {trait_} instance for {at}: operand {} is {found}, but \
                     the only type accepted there is {accepted}",
                    position + 1,
                )
            }
            InferError::CollectionsNotComparable {
                trait_,
                part,
                collections,
                at,
            } => {
                use crate::ccl::infer::solver::traits::CollectionPart;
                match (part, collections.as_slice()) {
                    (_, [collection]) => write!(
                        f,
                        "No {trait_} instance for {at}: the positions of {} are not known to be \
                         comparable",
                        w.ty(collection)
                    ),
                    (part, [one, other]) => {
                        let part = match part {
                            CollectionPart::Positions => "positions",
                            CollectionPart::Values => "values",
                        };
                        write!(
                            f,
                            "No {trait_} instance for {at}: the {part} of {} and the {part} of \
                             {} are not comparable",
                            w.ty(one),
                            w.ty(other)
                        )
                    }
                    _ => unreachable!("a collection comparison names one or two collections"),
                }
            }
            InferError::LookupPositionsNotComparable {
                collection,
                concatenated,
            } => {
                if *concatenated {
                    write!(
                        f,
                        "Cannot look up a key in a concatenation: its positions are tagged with \
                         the part they come from, so no key compares with them"
                    )
                } else {
                    write!(
                        f,
                        "Cannot look up a key in {}: its positions are not known to be \
                         comparable with a key",
                        w.ty(collection)
                    )
                }
            }
            InferError::InstanceAfterUse { function, instance } => write!(
                f,
                "this call of `{function}` is answered by `instance {instance}`, which is declared \
                 below it; an instance's functions are in scope after its `instance`, so declare \
                 the instance above the call, or above the definition the call is in"
            ),
            InferError::InstanceOfAnotherModule {
                function,
                instance,
                definition_module,
                instance_module,
            } => write!(
                f,
                "this call of `{function}`, in a definition {definition_module} declares, is \
                 answered by `instance {instance}`, which {instance_module} declares; a use of a \
                 definition passes it the instances its module reaches, and which instances of \
                 a module importing it a use may pass is not decided yet"
            ),
            InferError::InstanceCallsItself { function, at } => write!(
                f,
                "this call of `{function}` is answered by the function it is in, at the same \
                 types, `{at}`, so it would never end; a function does not reach itself"
            ),
            InferError::InstanceCallContains {
                function,
                at,
                within,
            } => {
                let list = |ts: &[(smol_str::SmolStr, Type)]| {
                    ts.iter()
                        .map(|(name, t)| {
                            if name.is_empty() {
                                format!("`{}`", w.ty(t))
                            } else {
                                format!("`{name} = {}`", w.ty(t))
                            }
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                write!(
                    f,
                    "this call of `{function}` is at {}, inside its function's specialization \
                     at {}, whose types the call's contain; a call of an instance's function \
                     inside its own specialization is at types that do not contain the \
                     specialization's, or the chain of calls need not end",
                    list(at),
                    list(within)
                )
            }
            InferError::MonomorphicPolyBinding { name } => write!(
                f,
                "`{name}` is annotated with a polymorphic type, but its right-hand side is \
                 monomorphic: only a function definition or a name of a polymorphic binding \
                 can be polymorphic"
            ),
            InferError::DefinitionCycle { names } => match names.as_slice() {
                [one] => write!(f, "`{one}` calls itself; a function does not reach itself"),
                _ => write!(
                    f,
                    "the functions {} call each other in a cycle; a function does not reach \
                     itself",
                    names
                        .iter()
                        .map(|n| format!("`{n}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            },
            InferError::CallArity {
                function,
                params,
                args,
            } => write!(
                f,
                "{} takes {params} argument{}, got {args}",
                function
                    .as_ref()
                    .map_or("this function".to_string(), |n| format!("`{n}`")),
                if *params == 1 { "" } else { "s" }
            ),
            InferError::MethodArity {
                method,
                params,
                args,
            } => write!(
                f,
                "`{method}` takes {params} argument{} after `self`, got {args}",
                if *params == 1 { "" } else { "s" }
            ),
            InferError::AmbiguousReceiver {
                method,
                types: (a, b),
            } => write!(
                f,
                "`.{method}(…)` is called on a value stated to be both `{a}` and `{b}`, two \
                 nominal types with no join"
            ),
            InferError::UnresolvedMethod {
                method,
                receiver: None,
            } => write!(
                f,
                "`.{method}(…)` calls a method of its receiver's type, and nothing but the uses \
                 of a definition polymorphic over that type determines it; annotate the \
                 receiver with a nominal type, or call a trait's function to work across types"
            ),
            // An abstract type's `extract` is its module's alone, and the module's own calls find
            // it, so a call that misses it stands in another module.
            InferError::UnresolvedMethod {
                method,
                receiver: Some(Type::Nominal(decl, _)),
            } if method == "extract" && decl.declares_extract && decl.is_abstract => {
                let module = decl.module.join("::");
                write!(
                    f,
                    "`{module}` exports `{}` as `pub abstract type`, so `{}::extract` is private \
                     to `{module}`",
                    decl.name, decl.name
                )
            }
            InferError::UnresolvedMethod {
                method,
                receiver: Some(ty @ Type::Nominal(..)),
            } => write!(f, "`{}` has no method `{method}`", w.ty(ty)),
            InferError::UnresolvedMethod {
                method,
                receiver: Some(ty),
            } => write!(
                f,
                "`.{method}(…)` calls a method, and `{}` is not a nominal type, so it has no \
                 methods; the function a field holds is called as `(r.{method})(…)`",
                w.ty(ty)
            ),
            InferError::RecordLabel {
                copy: crate::ccl::infer::solver::traits::RecordCopy::Replacing,
                label,
                receiver,
            } => write!(
                f,
                "`.replacing(…)` replaces fields its receiver has, and `{}` has no field \
                 `{label}`; `.appending(…)` adds a field",
                w.ty(receiver)
            ),
            InferError::CopyRefinement { receiver, argument } => write!(
                f,
                "`.replacing(…)` keeps its receiver's type `{}`, and its refinement is not proven \
                 of the copy with the fields of `{}`",
                w.ty(receiver),
                w.ty(argument)
            ),
            InferError::RecordLabel {
                copy: crate::ccl::infer::solver::traits::RecordCopy::Appending,
                label,
                receiver,
            } => write!(
                f,
                "`.appending(…)` adds fields its receiver lacks, and `{}` has the field \
                 `{label}`; `.replacing(…)` replaces a field",
                w.ty(receiver)
            ),
            InferError::ParamReadsBinder { param, binder } => match binder {
                Some(binder) => write!(
                    f,
                    "`{param}` is one type for every `{binder}`, and the value given for it \
                     differs with `{binder}`: declare `{param}` as a family over `{binder}`'s \
                     type, or box the values"
                ),
                None => write!(
                    f,
                    "`{param}` is one type for every key of the collection it is part of, and the \
                     value given for it differs per key: declare `{param}` as a family \
                     over the key type, or box the values"
                ),
            },
            InferError::ConstantFamilyReadsBinder { param, binder } => match binder {
                Some(binder) => write!(
                    f,
                    "the type given for `{param}` is a constant family, one type for every \
                     `{binder}`, and the value differs with `{binder}`: write the family as a \
                     lambda that names its binder, `\\{binder} -> …`"
                ),
                None => write!(
                    f,
                    "the type given for `{param}` is a constant family, one type for every key \
                     of the collection it is part of, and the value differs per key: write the \
                     family as a lambda that names the key"
                ),
            },
            InferError::TypeParamEscapes { param, target, .. } => match target {
                Some(EscapeTarget::Argument { function }) => write!(
                    f,
                    "cannot pass a value of type parameter `{param}` to `{function}`: \
                     `{function}` is declared outside `{param}`'s definition, so its \
                     parameter type cannot depend on `{param}`"
                ),
                Some(EscapeTarget::Feed { channel }) => write!(
                    f,
                    "cannot append a value of type parameter `{param}` to `{channel}`: \
                     `{channel}` is declared outside `{param}`'s definition, so its element \
                     type cannot depend on `{param}`"
                ),
                None => write!(
                    f,
                    "a value of type parameter `{param}` reaches a type fixed outside \
                     `{param}`'s definition, so that type cannot depend on `{param}`"
                ),
            },
            InferError::MissingRequirement {
                trait_,
                position,
                param,
                at,
            } => write!(
                f,
                "No requirement states that `{param}` is {trait_}, which {at} needs: operand {} \
                 is the type parameter `{param}`, which supports only what its bound and \
                 `requires` clause state",
                position + 1,
            ),
            InferError::UnsatisfiableOperand { requirements } => {
                writeln!(
                    f,
                    "No type satisfies every requirement placed on this value, so it \
                     can never be called:"
                )?;
                for r in requirements {
                    write!(f, "  ")?;
                    r.fmt_with(f, &w)?;
                    writeln!(f)?;
                }
                Ok(())
            }
            InferError::RequirementContradictsBound {
                requirements,
                required,
                found,
            } => {
                writeln!(
                    f,
                    "This value is already {}, but it is required to be {}, so it can never \
                     be called:",
                    w.ty(found),
                    w.ty(required)
                )?;
                for r in requirements {
                    write!(f, "  ")?;
                    r.fmt_with(f, &w)?;
                    writeln!(f)?;
                }
                Ok(())
            }
            InferError::MissingField { key, found, .. } => match (key, &**found) {
                // A tuple's positions are its width, so that is the fact to state: the
                // projection asked for a position past the end.
                (FieldKey::Index(i), Type::Tuple(elems)) => write!(
                    f,
                    "No position .{i}: {} is a tuple with {} position{}",
                    w.ty(found),
                    elems.len(),
                    if elems.len() == 1 { "" } else { "s" },
                ),
                // A written record already lists its fields, so naming the absent
                // one against it is the whole message.
                (FieldKey::Name(name), _) => {
                    write!(f, "No field .{name}: {} has no such field", w.ty(found))
                }
                // `found` degraded to a shape whose keying the message cannot lean on
                // (`coalesce_for_error` falls back to `Type::Hole`).
                _ => write!(f, "No field .{key}: {}", w.ty(found)),
            },
            InferError::ExpectedFunction { found, .. } => {
                write!(f, "Expected a function, found {}", w.ty(found))?;
                if matches!(found, Type::Tuple(_) | Type::Record(_)) {
                    write!(
                        f,
                        "\n  hint: a tuple or record is a heterogeneous product, not a \
                         finite function — project it with `.0` (position) or `.name` \
                         (field) rather than applying or subscripting it"
                    )?;
                }
                Ok(())
            }
            InferError::AnnotationMismatch {
                annotation,
                inferred,
            } => {
                // In CHL: the annotation is what the user wrote, and the inferred type is
                // what they would write in its place (`src/ccl/design/diagnostics.md`,
                // "How a diagnostic writes a type").
                write!(
                    f,
                    "Annotation mismatch: annotated as {}, but inferred as {}",
                    w.ty(annotation),
                    w.ty(inferred)
                )?;
                if let Some(hint) = product_keying_hint(annotation, inferred) {
                    write!(f, "\n  {hint}")?;
                }
                if let Some(hint) = option_variant_hint(annotation, inferred) {
                    write!(f, "\n  {hint}")?;
                }
                Ok(())
            }
            InferError::PatternWidthMismatch {
                positions,
                inferred,
            } => {
                write!(
                    f,
                    "A pattern of {positions} positions takes apart a {positions}-tuple, \
                     but the value is "
                )?;
                match &**inferred {
                    Type::Tuple(found) => write!(f, "a {}-tuple", found.len())?,
                    found => write!(f, "{}", w.ty(found))?,
                }
                let pattern = Type::Tuple(vec![Type::Hole; *positions]);
                if let Some(hint) = product_keying_hint(&pattern, inferred) {
                    write!(f, "\n  {hint}")?;
                }
                Ok(())
            }
            InferError::PolyAnnotationMismatch {
                annotation,
                inferred,
            } => {
                write!(
                    f,
                    "Annotation mismatch: annotated as {}, but inferred as {}",
                    w.ty(annotation),
                    w.inferred_poly(inferred)
                )
            }
            InferError::UnresolvedTraitFunction { trait_, function } => write!(
                f,
                "The operand types do not determine an instance for {trait_}::{function}"
            ),
            InferError::Unsupported(msg) => write!(f, "Unsupported: {}", msg),
            InferError::EmptyCase { .. } => {
                write!(f, "A `match` must have at least one `case`")
            }
            InferError::UnhandledConstructors { ty, ctors } => write!(
                f,
                "`match` over `{ty}` has no arm for {}; each constructor is handled by an arm, \
                 `case _:` covers the rest, or an arm whose body is `unreachable` states that the \
                 constructor did not build the matched value",
                ctors.join(", ")
            ),
            InferError::UnprovenUnreachableArms { ty, ctors } => write!(
                f,
                "`match` over `{ty}` states that {} did not build the matched value, and nothing \
                 in scope proves it",
                ctors.join(", ")
            ),
            InferError::UnresolvedHole { .. } => {
                write!(f, "Nothing determines the type this `_` stands for")
            }
            InferError::UnresolvedBoundedHole { .. } => {
                write!(
                    f,
                    "Nothing determines the type this `<:` annotation stands for"
                )
            }
            InferError::UnresolvedInfer { .. } => {
                write!(f, "Nothing determines the type of this expression")
            }
            InferError::UnresolvedPartial { keys, .. } => write!(
                f,
                "This value is read both by position and by field name ({keys}), so it is \
                 neither a tuple nor a record"
            ),
            InferError::UnresolvedTupleWidth { open, .. } => write!(
                f,
                "The width of the tuple {open} is never fixed: the program reads its \
                 positions, and nothing gives it a width\n  hint: a tuple value has one \
                 width; pass this a tuple, or annotate it with a tuple type"
            ),
            InferError::OpaqueEscape { names, ty } => {
                let names = names
                    .iter()
                    .map(|n| format!("`{n}`"))
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(
                    f,
                    "this function's result type {} refines a parameter by {names}, which \
                     the function body binds opaquely; annotate the function's result type \
                     with a type that does not name {names}",
                    w.ty(ty)
                )
            }
            InferError::ScopeViolation { at, ty, unbound } => {
                write!(
                    f,
                    "Scope violation (compiler bug, design §6.2): type {ty} at {at} \
                     references out-of-scope binder(s) {unbound:?}"
                )
            }
            // Values flowing together form a join, demands a meet; neither exists here, and a
            // join of unrelated types is not taken as their untagged sum.
            InferError::IncompatibleBounds {
                polarity,
                conflicting,
                ..
            } => {
                let what = if *polarity {
                    "The values that meet here have no common type"
                } else {
                    "No type meets every requirement on this value"
                };
                write!(f, "{what}\nConflicting Types: {conflicting}")
            }
            InferError::TupleWidthConflict { widths, origin: _ } => {
                write!(
                    f,
                    "Tuples of different widths meet: {widths}\n  {TUPLE_WIDTH_HINT}"
                )
            }
            InferError::DomainJoinConflict { domains, origin: _ } => {
                // Joined with `vs`, not commas: a domain is often a tuple and renders with
                // commas of its own, so a comma-separated list of them reads as one long
                // tuple.
                let listed: Vec<String> = domains.iter().map(|t| w.ty(t)).collect();
                write!(
                    f,
                    "Collection domains have no common answer\n\
                     Conflicting Domains: {}\n\
                     A collection's domain is its data, so a join may not narrow it. Wrap each \
                     arm in `box` to keep them.",
                    listed.join(" vs ")
                )
            }
            InferError::NoJoinOverBinder {
                binders,
                reads,
                predicate,
                position,
                site,
                fed_elsewhere,
            } => {
                let spelled =
                    |names: &[Name]| names.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>();
                let between = match site {
                    JoinSite::Contribution => "between the target's declaration and the write",
                    JoinSite::Arm => "in the arm",
                };
                let mut depends = Vec::new();
                if !binders.is_empty() {
                    depends.push(format!("{}, bound {between}", spelled(binders).join(", ")));
                }
                if !reads.is_empty() {
                    depends.push(format!(
                        "{}, read {between} where the read takes one value per iteration or call",
                        spelled(reads).join(", ")
                    ));
                }
                let predicate = crate::ccl::chl_print::chl_predicate(predicate);
                let depends = depends.join("; and on ");
                // A `match` is one of the constructs `box` reconciles: its arms are the values
                // joined, as in a conditional's [`InferError::DomainJoinConflict`].
                match (site, position) {
                    (JoinSite::Arm, JoinedPosition::Keys) => write!(
                        f,
                        "Collection domains have no common answer\n\
                         The keys of a collection a `match` arm results in depend on {depends}\n\
                         Keys: {predicate}\n\
                         A collection's domain is its data, so a join may not narrow it. Wrap \
                         each arm in `box` to keep them."
                    )?,
                    (JoinSite::Arm, JoinedPosition::Parameter) => write!(
                        f,
                        "The parameter of a function a `match` arm results in depends on \
                         {depends}\n\
                         Parameter: {predicate}\n\
                         The `match`'s type is the join of every arm's result, and the join of \
                         functions over different parameters accepts only what every one of them \
                         accepts, which inference does not state."
                    )?,
                    (JoinSite::Contribution, JoinedPosition::Keys) => write!(
                        f,
                        "The keys of a collection written to a feed or \
                         mutable variable depend on {depends}\n\
                         Keys: {predicate}\n\
                         The target's type is the join of every value written to it, and \
                         collections over different keys have no join."
                    )?,
                    (JoinSite::Contribution, JoinedPosition::Parameter) => write!(
                        f,
                        "The parameter of a function written to a feed or \
                         mutable variable depends on {depends}\n\
                         Parameter: {predicate}\n\
                         The target's type is the join of every value written to it, and the \
                         join of functions over different parameters accepts only what every \
                         one of them accepts, which inference does not state."
                    )?,
                }
                if *fed_elsewhere {
                    write!(
                        f,
                        " A loop's position keys the rows of a target fed from one place, but \
                         this target is fed from more than one, so a key does not say which \
                         place fed a row."
                    )?;
                }
                Ok(())
            }
            InferError::PlaceValueActsOnPlace {
                feed, ty, effect, ..
            } => {
                write!(
                    f,
                    "the type `{}({})` is not well-formed: a place's value type cannot have a \
                     function type that appends to a feed or writes a mutable variable, and this \
                     one has one causing `{effect}`, so a place would be inside a place",
                    if *feed { "Feed" } else { "Mut" },
                    w.ty(ty)
                )
            }
            InferError::Place { name, defect } => {
                let place = if name.is_empty() {
                    "a place".to_string()
                } else {
                    format!("`{name}`")
                };
                match defect {
                    PlaceDefect::BorrowedTwice => write!(
                        f,
                        "{place} is reached twice in one call, by two `&` arguments or by a \
                         borrow and captured access; a mutable borrow is exclusive"
                    ),
                    PlaceDefect::IndicesNotShownDistinct => write!(
                        f,
                        "{place} is reached twice in one call, and the compiler cannot show \
                         that the indices of the two `&` arguments differ; a mutable borrow is \
                         exclusive, so state the difference in a guard such as `if i != j:`"
                    ),
                    PlaceDefect::Unordered => write!(
                        f,
                        "{place} is written by one part of this statement and used by another, \
                         and neither part uses the other's value, so nothing orders them; \
                         compute one of them in a statement of its own first"
                    ),
                    PlaceDefect::CapturedMutWrite => write!(
                        f,
                        "a function writes the mutable variable {place} it captures; a Mut's writes \
                         must be marked within its scope, so pass it to a borrowed parameter \
                         with `&` instead"
                    ),
                    PlaceDefect::ValueParameterBorrowed => write!(
                        f,
                        "{place} is a value parameter, so it cannot borrow: pass the value \
                         without `&`, or write or feed {place} in the function to make it borrow"
                    ),
                    PlaceDefect::BorrowMissing if name.is_empty() => write!(
                        f,
                        "this argument goes to a parameter that borrows; pass a named Mut or \
                         Feed place with `&`"
                    ),
                    PlaceDefect::BorrowMissing => write!(
                        f,
                        "{place} goes to a parameter that borrows it; pass `&{name}`"
                    ),
                    PlaceDefect::BorrowsAValue => write!(
                        f,
                        "cannot borrow {place}: it is a value, and `&` lends a Mut or Feed place"
                    ),
                    PlaceDefect::FeedTargetNotAPlace => write!(
                        f,
                        "{place} is not a Feed place: a feed target is a declared Feed or a \
                         borrowed Feed parameter"
                    ),
                }
            }
            InferError::MutInCompositeType { ty, .. } => {
                write!(
                    f,
                    "{}",
                    crate::ccl::place::nested_place_message(&w.ty(ty).to_string())
                )
            }
            InferError::MutWriteToNonMutable { name } => {
                write!(
                    f,
                    "cannot write `{name}` with `:=` / `+=`: `{name}` is not a mutable \
                     variable. Introduce it with `:=`"
                )
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

/// Run type inference on `expr` using Cambra's inference algorithm.
///
/// Public entry point for the CCL type-inference pass. Delegates entirely to
/// [`crate::ccl::infer::infer`]. After this call returns `Ok`, the
/// tree is fully annotated and contains no `Type::Hole`; defer constructs
/// may still carry `Type::History` (feed) types with `Type::Infer` channel domains
/// — those are erased by `channelize`, which runs next (see
/// [`Strictness::PreChannelize`]).
///
/// It also **consumes every user annotation**: annotations are an input to
/// inference, and on success no `user_annotation` slot survives it (see
/// [`clear_annotations`]).
///
/// Each error carries its own blame node ([`LocatedInferError`]) so the caller
/// can resolve it to a source span; there is no separate location channel to
/// keep in step with the error list.
pub fn infer(
    expr: &mut Expr,
    ctx: &mut TypeInferenceContext,
) -> Result<Type, Vec<LocatedInferError>> {
    let ty = super::run(
        expr,
        &ctx.source_types,
        &ctx.instances,
        &ctx.root_reported,
        &ctx.root_public,
        &ctx.marks,
    );
    let (ty, inert, schemes) = ty?;
    ctx.inert = inert;
    ctx.root_schemes = schemes;
    // Every call's arity is checked, so its argument list is the tuple it passes from here on.
    expr.erase_argument_lists();
    // Only on success: an error path's tree is reported against, and the
    // annotation is part of what an `AnnotationMismatch` renders.
    clear_annotations(expr);
    Ok(ty)
}

/// Check `expr`, the check tree of a module checked on its own, with the
/// module's type parameters `params` open throughout it (`docs/modules.md`,
/// "Checking a module on its own"), and return the contract of each binding in
/// `reported`, alongside its errors. A successful recovery run retains established
/// contracts; an omitted definition with no complete declaration supplies none. The tree
/// is discarded, and no pass after inference runs on it. When `require_complete_interface` is
/// true, an unresolved public contract is an error. Other checks leave it for concrete runs.
pub fn check_module(
    expr: &mut Expr,
    ctx: &mut TypeInferenceContext,
    params: &[super::ModuleCheckParam],
    reported: &HashSet<Name>,
    public: &HashSet<Name>,
    require_complete_interface: bool,
) -> ModuleCheckResult {
    let outcome = super::run_with_params(
        expr,
        &ctx.source_types,
        &ctx.instances,
        params,
        reported,
        public,
        &ctx.marks,
        true,
    );
    let Some(super::Inferred {
        schemes,
        opened,
        top_level,
        inert,
        ..
    }) = outcome.typed
    else {
        return ModuleCheckResult {
            before: outcome.before,
            contracts: HashMap::new(),
            top_level: None,
            has_typed_tree: false,
            errors: outcome.errors,
            recovered: outcome.recovered,
        };
    };
    // A module checked on its own runs no later check that diagnoses a statement more
    // precisely, so an inert statement is reported here.
    let mut errors = outcome.errors;
    errors.extend(inert);
    let mut contracts: HashMap<Name, Contract> = schemes
        .into_iter()
        .filter(|(name, _)| !outcome.unavailable.contains(name))
        .map(|(name, mut scheme)| {
            scheme.map_types(&mut |ty| write_opened(ty, &opened));
            (name, Contract::Scheme(scheme))
        })
        .collect();
    // A monomorphic binding's type is the one its uses settled.
    for statement in expr.chain_statements() {
        let binders: Vec<_> = match &statement.node {
            TypedExprNode::Let {
                binding,
                bound_expr,
                ..
            } => vec![(binding, bound_expr.node_id())],
            TypedExprNode::MutDecl { binding, init, .. } => vec![(binding, init.node_id())],
            TypedExprNode::DefGroup { bindings, .. } => {
                bindings.iter().map(|(b, e)| (b, e.node_id())).collect()
            }
            _ => unreachable!("chain statements bind names"),
        };
        for (binding, node) in binders {
            if !reported.contains(&binding.name)
                || outcome.unavailable.contains(&binding.name)
                || contracts.contains_key(&binding.name)
            {
                continue;
            }
            if binding.ty.holds_type(&Type::is_unresolved) {
                if require_complete_interface && public.contains(&binding.name) {
                    // An omitted public contract must have a diagnostic.
                    fn unresolved(ty: &Type, at: &str, errors: &mut NodeErrors<'_>) {
                        if ty.is_unresolved() {
                            collect_type_errors(
                                ty,
                                at,
                                Strictness::Strict,
                                errors,
                                &mut HashSet::new(),
                            );
                        } else {
                            ty.walk_children(|child| unresolved(child, at, errors));
                        }
                    }
                    unresolved(
                        &binding.ty,
                        binding.name.base(),
                        &mut NodeErrors::new(&mut errors, node),
                    );
                }
                continue;
            }
            let mut ty = binding.ty.clone();
            write_opened(&mut ty, &opened);
            contracts.insert(binding.name.clone(), Contract::Type(ty));
        }
    }
    // A top level with statements left out says nothing of what the module requires and causes.
    let complete = outcome.recovered.is_empty() && !super::holds_stand_in(&outcome.before);
    ModuleCheckResult {
        contracts,
        top_level: complete.then_some(top_level),
        before: outcome.before,
        has_typed_tree: true,
        errors,
        recovered: outcome.recovered,
    }
}

/// Contracts retained after checking a module, alongside its errors and omitted statements.
pub struct ModuleCheckResult {
    pub(crate) before: Expr,
    /// Contracts established by surviving definitions or complete declarations.
    pub contracts: HashMap<Name, Contract>,
    /// What the module's top level requires and causes, less what its scopes discharge, each
    /// capability at the node where it entered, where the check leaves a typed tree.
    pub top_level: Option<Vec<crate::ccl::capabilities::LocatedCapability>>,
    /// Errors from the module and every recovery run.
    pub errors: Vec<LocatedInferError>,
    pub(crate) has_typed_tree: bool,
    pub(crate) recovered: HashMap<NodeId, super::StandIn>,
}

/// The contract a module's check infers for one of its public members
/// (`docs/chl-spec.md`, "9.14 Checking a module on its own").
#[derive(Debug, Clone)]
pub enum Contract {
    /// A generalized member's scheme.
    Scheme(InferredPoly),
    /// Another member's type.
    Type(Type),
}

impl Contract {
    /// The contract written in CHL, as the module at `home` writes it.
    pub fn written(&self, home: &[smol_str::SmolStr]) -> String {
        match self {
            Contract::Scheme(scheme) => {
                crate::ccl::chl_print::chl_inferred_poly_in(scheme, Some(home))
            }
            Contract::Type(ty) => crate::ccl::chl_print::chl_type_in(ty, home),
        }
    }

    /// This contract with `f` applied to its type.
    pub fn map_type(&self, f: impl Fn(&mut Type)) -> Contract {
        match self {
            Contract::Scheme(scheme) => {
                let mut scheme = scheme.clone();
                f(&mut scheme.poly.body);
                Contract::Scheme(scheme)
            }
            Contract::Type(ty) => {
                let mut ty = ty.clone();
                f(&mut ty);
                Contract::Type(ty)
            }
        }
    }
}

/// `ty` with each variable a module type parameter with no kind written is opened as
/// replaced by the parameter, so a contract writes `T` where the module does.
fn write_opened(ty: &mut Type, opened: &super::OpenedVars) {
    if let Type::Undetermined(id) = ty
        && let Some(param) = opened.get(id)
    {
        *ty = Type::Param(Rc::clone(param));
        return;
    }
    ty.walk_children_mut(|child| write_opened(child, opened));
}

/// Drop every `user_annotation` in the tree — inference has consumed them.
///
/// An annotation is a **pre-inference input**: the type the user declared, which
/// inference reconciles against what it infers and then records in the binder's
/// `ty`. Keeping it afterwards is not free, because it is a *raw* type from
/// lowering — it never had holes filled, and no coalesce ever visited it — so a
/// later pass that pattern-matches on it reads a shape from before inference ran.
/// A parameter annotation containing `_` still holds a raw `Type::Hole` after inference;
/// the resolved type is stored separately. Later passes read the resolved type, so the raw
/// annotation is removed rather than retained as a second, stale type.
///
/// Nothing outlives the annotation: the one fact a later pass used to need from it
/// — whether this binder is a mutable variable — is answered by
/// [`TypedExprNode::MutDecl`] being the node that binds one.
fn clear_annotations(expr: &mut Expr) {
    clear_annotations_in(expr, &PredMemo::new());
}

/// Returns whether anything was cleared, which is what the predicate memo needs
/// to decide between rebuilding a predicate term and reusing it — clearing a tree
/// with no annotations left in it must not split the `Rc` sharing that downstream
/// per-predicate memos dedup on.
fn clear_annotations_in(expr: &mut Expr, predicates: &PredMemo<()>) -> bool {
    // A written result is told from an inferred one by its binder's name, which this records
    // in the compiler output name.
    crate::ccl::opaque_output::canonicalize_written_result(expr);
    let mut cleared = expr.user_annotation.take().is_some();
    expr.walk_binders_mut(|b| {
        cleared |= b.user_annotation.take().is_some();
    });
    // Annotations also ride expressions hanging off *type* slots — a refinement's
    // predicate — and those nodes are outside `walk_children` entirely. Inference
    // reads them there (`groupby` stamps the key relation that ties `__gb_k` to its
    // key function on a node inside the cast target's predicate), so clearing has
    // to follow the same route, or an annotation survives exactly where only a type
    // walk can find it.
    expr.walk_type_slots_mut(|ty| {
        cleared |= walk_refined_predicates_mut(ty, predicates, &(), &mut |predicate, memo| {
            clear_annotations_in(predicate, memo)
        });
    });
    expr.walk_children_mut(|child| cleared |= clear_annotations_in(child, predicates));
    cleared
}

/// Post-inference invariant: no `user_annotation` survives anywhere in the tree.
///
/// Checked at both post-inference walls rather than argued, because the failure
/// mode is silent — a stale annotation is only *read* by whichever pass thinks to
/// look, so a leak surfaces as a wrong answer somewhere else entirely.
pub(super) fn debug_assert_annotations_cleared(expr: &Expr) {
    // The walk allocates, and every assertion inside it is compiled out in
    // release — so skip it there rather than paying for a walk that can no
    // longer report anything.
    if cfg!(debug_assertions) {
        let mut visited = HashSet::new();
        assert_annotations_cleared(expr, &mut visited);
    }
}

fn assert_annotations_cleared(expr: &Expr, visited: &mut HashSet<crate::ccl::PredicateId>) {
    debug_assert!(
        expr.user_annotation.is_none(),
        "annotation survived inference on node `{}`: annotations are a \
         pre-inference input and are cleared by `infer`",
        symbolic(expr)
    );
    expr.walk_binders(|b| {
        debug_assert!(
            b.user_annotation.is_none(),
            "annotation survived inference on binder `{}`: annotations are a \
             pre-inference input and are cleared by `infer`",
            b.name
        );
    });
    // An expression also hangs off the *type* slots — a refinement's predicate —
    // and those nodes are outside `walk_children` entirely. Inference reads
    // annotations there (`groupby` stamps its key relation on a node inside the
    // cast target's predicate), so a check that walked only children would
    // declare the tree clean while a live annotation sat in a type.
    expr.walk_type_slots(|ty| {
        walk_refined_predicates(ty, visited, &mut |predicate, visited| {
            assert_annotations_cleared(predicate, visited);
        });
    });
    expr.walk_children(|child| assert_annotations_cleared(child, visited));
}

/// How the annotation checks treat inference-transient type variants.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Strictness {
    /// The contract of planning's output: [`Strict`](Self::Strict), with no
    /// exception for a refinement predicate. Planning compiles every predicate,
    /// and lifting one channelizes the `defer` blocks it holds
    /// (`crate::ccl::planning::predicates::eliminate_lifted`).
    Planned,
    /// No `Hole`, `Infer`, or `Feed` anywhere — the contract downstream of
    /// `channelize` — except in a refinement predicate holding its own `defer`.
    /// That predicate is in source form until planning lifts it, and is checked
    /// at [`PreChannelize`](Self::PreChannelize).
    Strict,
    /// `Hole` is still a bug (coalesce replaces every slot it visits), but
    /// `Infer`, `Feed`/`Overwrite` histories, and `ChanDom` channel domains are
    /// permitted: between inference and channelize the tree carries feed
    /// channels (`Feed` histories with a rigid `ChanDom(d)` domain) and
    /// induction accumulators (`Overwrite` histories whose `Infer` domain the unified
    /// phase resolves), none of which are erased yet.
    PreChannelize,
}

impl Strictness {
    /// Whether an inference-transient variant (`Infer`, `ChanDom`, a history) is an
    /// error at this strictness.
    fn rejects_transients(self) -> bool {
        matches!(self, Strictness::Planned | Strictness::Strict)
    }
}

/// Assert that no type slot in `expr` carries a **free** witness reference.
///
/// A pass that reaches into a sum for its body and forgets to close it leaves a type that
/// is locally well-formed and globally meaningless: `WitnessRef` is a leaf, so every
/// consumer downstream compares it against real domains and fails somewhere far from
/// where it was made. This is the boundary that names the invariant instead.
///
/// **A node's binder slots are inside its own type's sum.** A Σ-typed lambda *is* a
/// collection over the witness, so its parameter ranges over whichever domain the witness
/// picked — the sum on `expr.ty` is what binds the `WitnessRef` in `param.ty`, even
/// though the slot sits beside that type rather than inside it. Reading the slot in
/// isolation would report the one form the binder is allowed to have.
#[cfg(debug_assertions)]
pub fn debug_assert_no_free_witness(expr: &Expr, stage: &str) {
    fn check(t: &Type, scope: &[crate::ccl::ty::WitnessId], e: &Expr, stage: &str) {
        // **Named, not just counted.** A witness renders as a bare `σ` unless
        // `CCL_SHOW_BINDERS` is set, and this report is about *which* name is unbound — so
        // it carries the ids rather than a type whose whole content is the one thing the
        // rendering drops.
        let free = crate::ccl::ty::free_witness_refs(t, scope);
        assert!(
            free.is_empty(),
            "{stage}: free witness reference {free:?} in a type slot: {t} on {}",
            symbolic(e)
        );
    }
    /// A refinement predicate's own type slots, under the binders the type it rides
    /// introduces.
    ///
    /// A predicate is an expression hanging off a `Type`, so `walk_children` never reaches
    /// it and [`check`] compares the type it sits in whole — which leaves the one place a
    /// free reference can sit with nothing reporting it. A `Σ` binds its witnesses over
    /// everything below it, the predicate on its domain included, so the scope grows here
    /// as the walk enters one and shrinks on the way out.
    fn in_type(
        t: &Type,
        stage: &str,
        scope: &mut Vec<crate::ccl::ty::WitnessId>,
        visited: &mut HashSet<crate::ccl::PredicateId>,
    ) {
        let mut opened = 0;
        if let Some(ws) = t.sum() {
            for w in ws {
                scope.push(*w.id());
                opened += 1;
            }
        }
        if let Type::Refinement(_, refinements) = t {
            for r in refinements {
                if visited.insert(Rc::as_ptr(&r.predicate)) {
                    go(&r.predicate, stage, scope, visited);
                }
            }
        }
        t.walk_children(|c| in_type(c, stage, scope, visited));
        scope.truncate(scope.len() - opened);
    }
    fn go(
        e: &Expr,
        stage: &str,
        scope: &mut Vec<crate::ccl::ty::WitnessId>,
        visited: &mut HashSet<crate::ccl::PredicateId>,
    ) {
        check(&e.ty, scope, e, stage);
        if let Some(a) = &e.user_annotation {
            check(a, scope, e, stage);
        }
        if let TypedExprNode::Cast { target, .. } = &e.node {
            check(target, scope, e, stage);
        }
        // A sum binds its witnesses within its own type, as every type binds its binders, and
        // over nothing else: a node reading a witness is under a sum of its own.
        e.walk_binders(|b| {
            check(&b.ty, scope, e, stage);
            if let Some(a) = b.annotation_ty() {
                check(a, scope, e, stage);
            }
        });
        e.walk_type_slots(|t| in_type(t, stage, scope, visited));
        e.walk_children(|c| go(c, stage, scope, visited));
    }
    if std::env::var("DBG_TREE").is_ok() {
        eprintln!(
            "TREE {stage}:\n{}",
            crate::ccl::symbolic::symbolic_typed(expr)
        );
    }
    go(expr, stage, &mut Vec::new(), &mut HashSet::new());
}

/// Check that every [`crate::ccl::TypedExpr::ty`] and [`crate::ccl::TypedBinding::ty`]
/// in the tree is a fully concrete type — no [`Type::Hole`] or [`Type::Infer`] anywhere,
/// including nested inside compound types like `Fun` or `Tuple` and inside refinements.
///
/// Returns `Ok(())` if the tree is fully annotated, or all holes and unresolved
/// inference variables found in a depth-first walk.
///
/// Runs as the first phase of [`typecheck`]; callers that want the combined
/// hole-freeness + semantic check should call [`typecheck`] directly.
pub fn check_fully_typed(expr: &Expr) -> Result<(), Vec<InferError>> {
    check_annotated(expr, Strictness::Strict).map_err(unlocated)
}

/// [`check_fully_typed`] at the given [`Strictness`].
///
/// Both walls run *after* inference, so this is also where the
/// annotations-are-cleared invariant is pinned.
fn check_annotated(expr: &Expr, strictness: Strictness) -> Result<(), Vec<LocatedInferError>> {
    debug_assert_annotations_cleared(expr);
    let mut errors = Vec::new();
    let mut seen: HashSet<crate::ccl::PredicateId> = HashSet::new();
    collect_expr_errors(expr, strictness, &mut errors, &mut seen);
    // An unfixed width reaches every node holding its value. An undetermined variable
    // can occur beside independent variables in the same value.
    let (open, errors): (Vec<_>, Vec<_>) = errors
        .into_iter()
        .partition(|e| matches!(e.error, InferError::UnresolvedTupleWidth { .. }));
    let (undetermined, mut errors): (Vec<_>, Vec<_>) = errors
        .into_iter()
        .partition(|e| matches!(e.error, InferError::UnresolvedInfer { .. }));
    // The positions of an open tuple are variables nothing fixes, and every node they flow
    // to holds one too. Those are the width's consequences, so they are not reported beside
    // it: a variable that stays unresolved once the widths are fixed is reported then.
    if open.is_empty() {
        errors.extend(one_per_variable(expr, undetermined));
    }
    errors.extend(one_per_value(expr, open));
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

/// Keep the innermost report of each undetermined inference variable. Postorder puts a
/// node after its descendants and keeps the first use among independent subtrees.
fn one_per_variable(expr: &Expr, mut raised: Vec<LocatedInferError>) -> Vec<LocatedInferError> {
    fn order(e: &Expr, positions: &mut HashMap<NodeId, usize>) {
        e.walk_children(|child| order(child, positions));
        positions.insert(e.node_id(), positions.len());
    }
    let mut positions = HashMap::new();
    order(expr, &mut positions);
    raised.sort_by_key(|e| positions.get(&e.node_id).copied().unwrap_or(usize::MAX));
    let mut seen = HashSet::new();
    raised.retain(|e| {
        let InferError::UnresolvedInfer { id, .. } = e.error else {
            unreachable!("one_per_variable receives only undetermined-variable reports")
        };
        seen.insert(id)
    });
    raised
}

/// The reports of `raised`, errors of one kind raised at nodes and binders of `expr` for a
/// value whose type every node holding the value carries, one per value: an unfixed tuple
/// width or a `Mut` inside a composite type.
///
/// The defect reaches every node and binder that holds the value, so a report is a
/// candidate only at the innermost: a node whose subtree raises no other. A projection's
/// domain is its argument's value, so it is dropped where its argument reports. The candidates
/// are then grouped by the value they hold, which the tree shows as flow: a variable is its
/// binder's value, a `let` binder holds its bound expression's, a lambda applied to an
/// argument holds the argument's, and an application holds the value of a function or
/// argument that itself reports. The first candidate of each group, in evaluation order, is
/// reported.
fn one_per_value(expr: &Expr, raised: Vec<LocatedInferError>) -> Vec<LocatedInferError> {
    if raised.is_empty() {
        return raised;
    }
    struct Walk<'a> {
        raised: HashSet<NodeId>,
        scope: Vec<(&'a Name, NodeId)>,
        /// Each candidate with the node standing for the value it holds.
        candidates: Vec<(NodeId, NodeId)>,
        /// Union-find parent of a node standing for a value, absent for a root.
        parent: HashMap<NodeId, NodeId>,
    }
    impl<'a> Walk<'a> {
        fn find(&self, mut node: NodeId) -> NodeId {
            while let Some(up) = self.parent.get(&node) {
                node = *up;
            }
            node
        }

        fn union(&mut self, a: NodeId, b: NodeId) {
            let (a, b) = (self.find(a), self.find(b));
            if a != b {
                self.parent.insert(b, a);
            }
        }

        /// The node standing for the value `e` holds: its binder for a variable, else itself.
        fn value_of(&self, e: &Expr) -> NodeId {
            match &e.node {
                TypedExprNode::Var(name) => self
                    .scope
                    .iter()
                    .rev()
                    .find(|(bound, _)| *bound == name)
                    .map_or(e.node_id(), |(_, binder)| *binder),
                _ => e.node_id(),
            }
        }

        /// Hold `e` and `child` to one value where both report, for a node that reads or
        /// passes on its child's value: a lambda and its body, a cast, a realization.
        fn join_open_child(&mut self, e: &Expr, child: &Expr) {
            if self.raised.contains(&e.node_id()) && self.raised.contains(&child.node_id()) {
                let held = self.value_of(child);
                self.union(e.node_id(), held);
            }
        }

        /// Whether `e`'s subtree raises a report, keeping the innermost ones.
        fn go(&mut self, e: &'a Expr) -> bool {
            let mut below = false;
            match &e.node {
                TypedExprNode::Lambda { params, body } => {
                    let base = self.scope.len();
                    self.scope
                        .extend(params.iter().map(|param| (&param.name, e.node_id())));
                    below |= self.go(body);
                    self.scope.truncate(base);
                    self.join_open_child(e, body);
                }
                TypedExprNode::Cast { value, .. } => {
                    below |= self.go(value);
                    self.join_open_child(e, value);
                }
                // Each leg is the value in one arm, so it passes through as a cast's value does.
                TypedExprNode::Realized { legs, .. } => {
                    for leg in legs {
                        below |= self.go(leg);
                        self.join_open_child(e, leg);
                    }
                }
                TypedExprNode::Let {
                    binding,
                    bound_expr,
                    body,
                } => {
                    below |= self.go(bound_expr);
                    if self.raised.contains(&bound_expr.node_id()) {
                        let held = self.value_of(bound_expr);
                        self.union(e.node_id(), held);
                    }
                    self.scope.push((&binding.name, e.node_id()));
                    below |= self.go(body);
                    self.scope.pop();
                }
                TypedExprNode::Apply { function, argument }
                    if matches!(function.node, TypedExprNode::Proj(_)) =>
                {
                    below |= self.go(argument);
                    if !below {
                        below |= self.go(function);
                    }
                }
                TypedExprNode::Apply { function, argument } => {
                    below |= self.go(function);
                    below |= self.go(argument);
                    if matches!(function.node, TypedExprNode::Lambda { .. })
                        && self.raised.contains(&argument.node_id())
                    {
                        let held = self.value_of(argument);
                        self.union(function.node_id(), held);
                    }
                    if self.raised.contains(&e.node_id()) {
                        for child in [&**function, &**argument] {
                            if self.raised.contains(&child.node_id()) {
                                let held = self.value_of(child);
                                self.union(e.node_id(), held);
                            }
                        }
                    }
                }
                _ => e.walk_children(|child| below |= self.go(child)),
            }
            let raised = self.raised.contains(&e.node_id());
            if raised && !below {
                self.candidates.push((e.node_id(), self.value_of(e)));
            }
            below || raised
        }
    }
    let mut walk = Walk {
        raised: raised.iter().map(|e| e.node_id).collect(),
        scope: Vec::new(),
        candidates: Vec::new(),
        parent: HashMap::new(),
    };
    walk.go(expr);
    let mut held = HashSet::new();
    let kept: HashSet<NodeId> = walk
        .candidates
        .iter()
        .filter(|(_, value)| held.insert(walk.find(*value)))
        .map(|(node, _)| *node)
        .collect();
    // The walk follows the tree's flow and does not enter a refinement's predicate, so a
    // report raised in one is kept as raised.
    fn tree_nodes(e: &Expr, out: &mut HashSet<NodeId>) {
        out.insert(e.node_id());
        e.walk_children(|child| tree_nodes(child, out));
    }
    let mut in_tree = HashSet::new();
    tree_nodes(expr, &mut in_tree);
    let mut once = HashSet::new();
    raised
        .into_iter()
        .filter(|e| {
            (kept.contains(&e.node_id) || !in_tree.contains(&e.node_id)) && once.insert(e.node_id)
        })
        .collect()
}

/// Recursively collect all type errors from `expr` into `errors`.
///
/// `seen_refinements` tracks already-visited predicate terms
/// ([`crate::ccl::PredicateId`]) to dedup a predicate term shared by `Rc`
/// across occurrences when a refinement's predicate expression has a type slot
/// carrying the same refinement (post-inference, this happens when a Lambda
/// param's refinement embeds a predicate that mentions the param — e.g.
/// filter-feed inside a defer-mediating UDF body). Immutable predicate terms
/// form a DAG, so this is dedup, not cycle-breaking.
fn collect_expr_errors(
    expr: &Expr,
    strictness: Strictness,
    errors: &mut Vec<LocatedInferError>,
    seen_refinements: &mut HashSet<crate::ccl::PredicateId>,
) {
    collect_type_errors(
        &expr.ty,
        &symbolic(expr),
        strictness,
        &mut NodeErrors::new(errors, expr.node_id()),
        seen_refinements,
    );
    // Binder-bearing variants emit per-binding type errors before descending
    // into their children; everything else just visits its direct children.
    match &expr.node {
        TypedExprNode::Lambda { params, body } => {
            for param in params {
                collect_type_errors(
                    &param.ty,
                    param.name.base(),
                    strictness,
                    &mut NodeErrors::new(errors, expr.node_id()),
                    seen_refinements,
                );
            }
            collect_expr_errors(body, strictness, errors, seen_refinements);
        }
        TypedExprNode::Let { binding, .. } => {
            collect_type_errors(
                &binding.ty,
                binding.name.base(),
                strictness,
                &mut NodeErrors::new(errors, expr.node_id()),
                seen_refinements,
            );
            expr.walk_children(|e| collect_expr_errors(e, strictness, errors, seen_refinements));
        }
        TypedExprNode::VariantCtor { payload, .. } | TypedExprNode::NominalCtor { payload, .. } => {
            collect_expr_errors(payload, strictness, errors, seen_refinements);
        }
        // `Case` carries per-branch pattern bindings on `TypedBinding`
        // (not reached by `walk_children`), so check their types here.
        TypedExprNode::Case {
            scrutinee,
            branches,
            ..
        } => {
            if let Some(s) = scrutinee {
                collect_expr_errors(s, strictness, errors, seen_refinements);
            }
            for b in branches {
                if let Some(p) = &b.pattern {
                    collect_type_errors(
                        &p.binding.ty,
                        p.binding.name.base(),
                        strictness,
                        &mut NodeErrors::new(errors, expr.node_id()),
                        seen_refinements,
                    );
                }
                collect_expr_errors(&b.guard, strictness, errors, seen_refinements);
                collect_expr_errors(&b.body, strictness, errors, seen_refinements);
            }
        }
        // LetRec bindings carry declared types on `TypedBinding` slots that
        // `walk_children` never reaches — check them like a lambda param.
        TypedExprNode::LetRec { bindings, .. } => {
            for (b, _) in bindings {
                collect_type_errors(
                    &b.ty,
                    b.name.base(),
                    strictness,
                    &mut NodeErrors::new(errors, expr.node_id()),
                    seen_refinements,
                );
            }
            expr.walk_children(|e| collect_expr_errors(e, strictness, errors, seen_refinements));
        }
        // The For target's binder slot is likewise unreachable by
        // `walk_children`.
        TypedExprNode::For { target, .. } => {
            collect_type_errors(
                &target.ty,
                target.name.base(),
                strictness,
                &mut NodeErrors::new(errors, expr.node_id()),
                seen_refinements,
            );
            expr.walk_children(|e| collect_expr_errors(e, strictness, errors, seen_refinements));
        }
        TypedExprNode::Error => crate::unexpected_error_node!(),
        _ => expr.walk_children(|e| collect_expr_errors(e, strictness, errors, seen_refinements)),
    }
}

/// The error list [`collect_type_errors`] pushes into, with the node whose type
/// it is walking: every error it finds is raised at that node.
struct NodeErrors<'a> {
    errors: &'a mut Vec<LocatedInferError>,
    node: NodeId,
}

impl<'a> NodeErrors<'a> {
    fn new(errors: &'a mut Vec<LocatedInferError>, node: NodeId) -> Self {
        NodeErrors { errors, node }
    }

    fn push(&mut self, error: InferError) {
        self.errors.push(LocatedInferError::new(error, self.node));
    }
}

/// Collect all holes and unresolved inference variables in `ty` into `errors`.
///
/// `context_sym` is the symbolic representation of the expression whose type
/// is being checked, used as the context string in any error pushed.
///
/// `seen_refinements` breaks cycles through `Type::Refinement` predicates
/// whose expression type slots contain the same refinement.
fn collect_type_errors(
    ty: &Type,
    context_sym: &str,
    strictness: Strictness,
    errors: &mut NodeErrors<'_>,
    seen_refinements: &mut HashSet<crate::ccl::PredicateId>,
) {
    match ty {
        // A `SharedHole` is a `Hole` with an identity, and just as transient:
        // `normalize_annotation` resolves both. A survivor means the annotation
        // never reached normalization, which is the same compiler bug either way.
        //
        // An output annotation's barrier is handled the same way.
        Type::Hole | Type::BarrierHole(_) | Type::SharedHole(_) => {
            errors.push(InferError::UnresolvedHole {
                at: context_sym.to_string(),
            })
        }
        // A bounded annotation inference never normalized. Reported at every
        // strictness, exactly like `Hole`: both are lowering markers whose whole
        // contract is that inference consumes them.
        // A surviving marker is reported once, not again for each type inside it.
        Type::BoundedHole(_) => {
            errors.push(InferError::UnresolvedBoundedHole {
                at: context_sym.to_string(),
            });
            return;
        }
        Type::Infer(var) => panic!(
            "the inference variable ?{} outlived its run at `{context_sym}`: a run closes every \
             variable it hands back",
            var.uid
        ),
        Type::Undetermined(id) => {
            // Pre-channelize, an induction accumulator's domain is still undetermined (a
            // `Mut(V)` with no annotated domain — the unified phase erases it with the
            // accumulator's history); the relaxation tolerates it (see [`Strictness`]). Feed
            // channel domains are the rigid `ChanDom` handled below.
            if strictness.rejects_transients() {
                errors.push(InferError::UnresolvedInfer {
                    id: *id,
                    at: context_sym.to_string(),
                });
            }
        }
        // a nominal channel domain is a pre-channelize artifact
        // exactly like an `Infer` channel domain — `channelize` must
        // substitute it away; a survivor at the strict wall is a compiler bug.
        Type::ChanDom(name, _) => {
            if strictness.rejects_transients() {
                errors.push(InferError::Unsupported(format!(
                    "channel domain chan({name}) survived channelize at `{context_sym}`"
                )));
            }
        }
        // Specialization substitutes each use's types for a type parameter, and a
        // `Poly` annotation leaves with the generalized `let` it annotated, so either
        // surviving is a compiler bug. Reported at every strictness, like `Hole`.
        //
        // A generalized type is the exception: a pass generalizes a type it moved out of a
        // binder's scope over what the type can no longer name, and that `Poly` stays
        // (`src/ccl/design/type-parameters.md`, "Generalized types").
        Type::Param(param) if param.generalized => {}
        // A generalized family stays as its `Poly` does.
        Type::FamilyApp(app) if app.param.generalized => {}
        Type::Param(param) => errors.push(InferError::Unsupported(format!(
            "type parameter `{}` survived inference at `{context_sym}`",
            param.spelling
        ))),
        Type::FamilyApp(app) => errors.push(InferError::Unsupported(format!(
            "family parameter `{}` survived inference at `{context_sym}`",
            app.param.spelling
        ))),
        Type::Poly(poly) if poly.is_generalized() => {}
        // Reported once, like `BoundedHole`: its body and bounds are not walked.
        Type::Poly(_) => {
            errors.push(InferError::Unsupported(format!(
                "polymorphic type `{ty}` survived inference at `{context_sym}`"
            )));
            return;
        }
        // A nominal type is concrete, and stays to operator conversion
        // (`src/ccl/design/nominal-types.md`, "After inference"). Its arguments are
        // walked below.
        Type::Nominal(..) | Type::Split { .. } => {}
        // A family stands as a nominal type's argument, which stays to operator conversion.
        Type::Family { .. } => {}
        Type::Fun { fun_kind, .. } => {
            // Coalesce resolves every kind var to a concrete `Data`/`Compute`
            // (`FunKind::resolved`); a surviving `FunKind::Var` is a missed resolution
            // that would silently display `⇒` and behave as `Compute`. Catch it
            // loudly rather than letting the wrong default ride downstream.
            debug_assert!(
                !matches!(fun_kind, crate::ccl::ty::FunKind::Var(_)),
                "unresolved FunKind::Var survived coalesce at `{context_sym}`"
            );
        }
        // A product with no fields is `Unit` — the one empty-product type
        // (`docs/chl-spec.md`, "6.6 The empty product is unit"). `Type::tuple` /
        // `Type::record` enforce that where products are built; catch a site
        // that named the variant directly here, because the failure it causes
        // downstream is a self-contradictory "expected (), found ()" when two
        // passes pick different empty spellings for the same node.
        Type::Tuple(elems) => {
            debug_assert!(
                !elems.is_empty(),
                "empty Tuple type at `{context_sym}`: the empty product is Unit \
                 (build products with Type::tuple)"
            );
        }
        // A position is open until its width is fixed, and a value has one width
        // (`docs/chl-spec.md`, "Tuple width"). Reported once, not again for its positions;
        // `check_annotated` then keeps one report per tuple (`one_per_value`). A
        // position nothing reached is written `_`, as a reader would.
        Type::OpenTuple(_) => {
            let mut open = ty.clone();
            fn hole_for_undetermined(ty: &mut Type) {
                if let Type::Undetermined(_) = ty {
                    *ty = Type::Hole;
                }
                ty.walk_children_mut(hole_for_undetermined);
            }
            hole_for_undetermined(&mut open);
            errors.push(InferError::UnresolvedTupleWidth {
                open: chl_type(&open),
                at: context_sym.to_string(),
            });
            return;
        }
        Type::DepTuple(components) => {
            debug_assert!(
                components.iter().enumerate().any(|(k, (_, t))| {
                    crate::ccl::subst::references_binder_within(t, k as u32)
                }),
                "a dependent tuple with no component reading an earlier one at \
                 `{context_sym}`: it is the plain tuple (build with Type::dep_tuple)"
            );
        }
        Type::Record(fields) => {
            debug_assert!(
                !fields.is_empty(),
                "empty Record type at `{context_sym}`: the empty product is Unit \
                 (build products with Type::record)"
            );
        }
        Type::History { history_kind, .. } => {
            // A place type at the strict wall is a compiler bug — a `Feed`
            // history should have been erased by `channelize`, an `Overwrite`
            // history by the unified phase (`transact_phase` / `mut_elim`).
            if strictness.rejects_transients() {
                let what = match history_kind {
                    HistoryKind::Append => "feed place type survived channelize",
                    HistoryKind::Overwrite => "mutable place type survived the unified phase",
                };
                errors.push(InferError::Unsupported(format!(
                    "{what} at `{context_sym}`"
                )));
            }
        }
        Type::Refinement(_, refinements) => {
            // Walk each predicate term only once: a predicate term shared by
            // `Rc` across occurrences (its own type slots can carry the same
            // refinement) is a DAG, so this dedups it. (Immutable predicates
            // are acyclic — dedup, not cycle-breaking.)
            //
            // The same visited-set pattern lives in `crate::ccl::free_names`'s `Walk::held`
            // and in [`crate::ccl::lambda_elim`]'s own predicate walk (via
            // [`crate::ccl::ccl_utils::walk_refined_predicates`]). This site doesn't share
            // either because it mixes per-node error checks with the refinement walk.
            for refinement in refinements {
                if seen_refinements.insert(refinement.predicate_id()) {
                    // A predicate holding its own `defer` is in source form until it is
                    // lifted, which channelizes it (`planning::predicates::eliminate_lifted`),
                    // so before planning it is checked as the tree before channelize is.
                    let strictness = if strictness == Strictness::Strict
                        && crate::ccl::channelize::holds_defer(&refinement.predicate)
                    {
                        Strictness::PreChannelize
                    } else {
                        strictness
                    };
                    collect_expr_errors(
                        &refinement.predicate,
                        strictness,
                        errors.errors,
                        seen_refinements,
                    );
                }
            }
        }
        Type::Variant(..)
        | Type::WitnessRef(_)
        | Type::WitnessProjection(_)
        | Type::Base(_)
        | Type::UIntRange(_)
        | Type::DataSource(_)
        | Type::Txn(_) => {}
    }
    ty.walk_children(|c| collect_type_errors(c, context_sym, strictness, errors, seen_refinements));
}

/// Check that the types in a fully-annotated expression tree of a program declaring `instances`
/// are semantically consistent, in `mode`.
///
/// Valid on both the lambda-bearing form produced by inference and the
/// lambda-free form produced by [`crate::ccl::lambda_elim`] and
/// [`crate::ccl::simplify`]. After lambda elimination, [`TypedExprNode::BinOp`]
/// and [`TypedExprNode::UnaryOp`] nodes are desugared away, so those rules
/// become vacuously satisfied; the rules for [`TypedExprNode::Apply`],
/// [`TypedExprNode::Compose`], [`TypedExprNode::Tuple`], and
/// [`TypedExprNode::Proj`] carry the full semantic load.
///
/// Recursively inspects every node and verifies that its annotated [`Type`]
/// is consistent with its sub-expression types and with the type rules of
/// the expression.
///
/// First enforces full annotation via [`check_fully_typed`] (no [`Type::Hole`]
/// or [`Type::Infer`] placeholders remain anywhere), then runs the semantic
/// rules — the latter assume hole-freeness, so checking it here makes that
/// precondition self-enforcing rather than an implicit caller obligation.
/// Returns `Ok(())` if no errors are found, or all discovered errors as
/// `Err(errs)`.
pub(crate) fn typecheck(
    expr: &Expr,
    instances: &Rc<InstanceTable>,
    mode: CheckMode,
) -> Result<(), Vec<InferError>> {
    check_fully_typed(expr)?;
    crate::ccl::infer::check::check(expr, instances, mode).map_err(unlocated)
}

/// [`typecheck`] of a term that reads binders outside it, with each in scope
/// ([`crate::ccl::infer::check::check_fragment`]).
pub(crate) fn typecheck_fragment(
    expr: &Expr,
    instances: &Rc<InstanceTable>,
    mode: CheckMode,
) -> Result<(), Vec<InferError>> {
    check_fully_typed(expr)?;
    crate::ccl::infer::check::check_fragment(expr, instances, mode).map_err(unlocated)
}

/// [`typecheck`] for planning's output, at [`Strictness::Planned`], where a refinement predicate
/// holding a `defer` is an error, and against the types of the registered data sources, which
/// also verifies the type of each projected source and reports a path through a field its
/// source's type does not carry. Projection pruning mints projected sources during planning, so
/// this is the first check that sees one.
pub(crate) fn typecheck_planned(
    expr: &Expr,
    sources: &HashMap<String, Type>,
    instances: &Rc<InstanceTable>,
    mode: CheckMode,
) -> Result<(), Vec<InferError>> {
    check_annotated(expr, Strictness::Planned).map_err(unlocated)?;
    crate::ccl::infer::check::check_against(expr, Some(sources), instances, mode).map_err(unlocated)
}

/// [`typecheck`] of a tree declaring no instance of its own, against `std`'s instances lowered
/// afresh ([`crate::ccl::lower::std_instances`]), in [`CheckMode::Full`].
#[cfg(test)]
pub(crate) fn typecheck_against_std(expr: &Expr) -> Result<(), Vec<InferError>> {
    typecheck(
        expr,
        &Rc::new(crate::ccl::lower::std_instances()),
        CheckMode::Full,
    )
}

/// [`typecheck_planned`] of a tree declaring no instance of its own, against `std`'s instances
/// lowered afresh ([`crate::ccl::lower::std_instances`]), in [`CheckMode::Full`].
#[cfg(test)]
pub(crate) fn typecheck_planned_against_std(
    expr: &Expr,
    sources: &HashMap<String, Type>,
) -> Result<(), Vec<InferError>> {
    typecheck_planned(
        expr,
        sources,
        &Rc::new(crate::ccl::lower::std_instances()),
        CheckMode::Full,
    )
}

/// [`typecheck`] for the window between inference and `channelize`, keeping the node each
/// error was raised at: the same hole-freeness and semantic checks, but transient histories
/// (`Feed` channels with a `ChanDom` domain, `Overwrite`s with an `Infer` domain) are
/// permitted, since the unified phase and `channelize` erase them (see
/// [`Strictness::PreChannelize`]).
///
/// The pipeline's post-inference check reports a residual `Type::Infer` as an
/// ambiguous program, a user error, so it needs the node to point at.
pub(crate) fn check_pre_channelize(
    expr: &Expr,
    instances: &Rc<InstanceTable>,
    mode: CheckMode,
) -> Result<(), Vec<LocatedInferError>> {
    // The relaxation applies only when the tree carries transient histories
    // (feed/mutable machinery). A program with none should be fully resolved
    // after inference, so a residual `Infer` there is an ambiguous program
    // (e.g. an unexercised generic) — check it strictly so it surfaces as an
    // `UnresolvedInfer` diagnostic.
    let strictness = if has_pre_channelize_artifacts(expr) {
        Strictness::PreChannelize
    } else {
        Strictness::Strict
    };
    check_annotated(expr, strictness)?;
    crate::ccl::infer::check::check(expr, instances, mode)
}

/// The errors of a located list, for a caller whose errors are compiler bugs:
/// it panics with them, and a panic has no source to point into.
fn unlocated(located: Vec<LocatedInferError>) -> Vec<InferError> {
    located.into_iter().map(|l| l.error).collect()
}

/// Whether the tree carries pre-channelize artifacts: a `Defer`/`Feed`/
/// `Define` node, **or** a transient [`Type::History`] (a feed channel or a
/// mutable variable) in any reachable type slot — and hence the channel
/// `Feed`/`ChanDom` (and `Overwrite`-history `Infer`-domain) types the pre-channelize check
/// tolerates.
///
/// The **binder-slot** clause is the one that decides alone. A dead mutable variable
/// `let cnt: Mut(Int, _) = 0 in (cnt := 1)` carries `Mut` only on the `Let` binding — the
/// `MutWrite` target is a bare `Name`, the value is `Int`, the `Let` node's type is
/// `Unit` — and the tree holds no `Defer`/`Feed`/`Define` node at all. The strict
/// checker inspects binder types (`check_binder`), so the selector must too, or it
/// under-detects and drives such a tree to the strict arm.
///
/// The node-type clause never decides alone over a whole tree. A defer-read alias
/// (`Var(x) : feed(_)`) carries a `Feed` type with no defer node of its own, but the
/// `Feed`/`Define` node that introduced the channel it reads is in the same tree, where
/// the node-kind clause answers first. The clause stays because it states what the
/// relaxation is keyed on — the transient type the check tolerates, rather than the node
/// that minted it — and the walk reaches the slot either way.
fn has_pre_channelize_artifacts(expr: &Expr) -> bool {
    fn ty_has_transient(ty: &Type) -> bool {
        ty.holds_type(&|ty| matches!(ty, Type::History { .. }))
    }
    fn binder_has_transient(expr: &Expr) -> bool {
        let mut found = false;
        expr.walk_binders(|b| found |= ty_has_transient(&b.ty));
        found
    }
    matches!(
        expr.node,
        TypedExprNode::Defer | TypedExprNode::Feed { .. } | TypedExprNode::Define { .. }
    ) || ty_has_transient(&expr.ty)
        || binder_has_transient(expr)
        || expr.any_child(has_pre_channelize_artifacts)
}

// ---------------------------------------------------------------------------
// Place checks after inference
// ---------------------------------------------------------------------------

/// The checks on `Mut` and `Feed` places that need the resolved tree. A place type stands only
/// as the whole type of a declaration or a parameter, or as a function type's parameter
/// ([`crate::ccl::place::visit_places`], which lowering applies to written types), and a
/// `Mut(V)` or `Feed(V)` is well-formed only if no function type in `V` acts on a place. A `&`
/// reaches only a parameter that borrows, one call reaches an exclusive place at most once
/// ([`exclusive_borrows`]), and a function writes no Mut it captures
/// ([`captured_mut_writes`]). The rules a node's own typing decides, a binding holding a
/// place, a missing `&`, a feed target that is no place, are refused where the node is emitted,
/// before any mismatch it would also meet. See `src/ccl/design/mutability.md`, "`Feed` is a CCL
/// type".
///
/// The rules hold of every definition, whether or not a use clones it. `expr` holds the clones,
/// and `checked_alone` holds each generalized definition as inference checked it alone
/// (`src/ccl/design/type-inference.md`, "Checking a definition alone"). A definition reads
/// places declared outside it. Every binder is bound at one site, so one map from each name to
/// its place's kind serves every tree.
pub fn check_places(expr: &Expr, checked_alone: &[Expr]) -> Result<(), Vec<LocatedInferError>> {
    fn collect_places(
        expr: &Expr,
        places: &mut HashMap<Name, crate::ccl::place::PlaceKind>,
        indexed: &mut Indexed,
        storage_roots: &mut crate::ccl::place::StorageRoots,
    ) {
        expr.walk_binders(|binding| {
            use crate::ccl::place::PlaceKind;
            if let Some(place) = binding.ty.as_place() {
                let kind = match &expr.node {
                    TypedExprNode::MutDecl { storage, .. } => {
                        if storage.is_cell() {
                            PlaceKind::Cell
                        } else {
                            storage_roots.locals.insert(binding.name.clone());
                            PlaceKind::Mutable
                        }
                    }
                    TypedExprNode::Lambda { .. } if place.kind == PlaceKind::Cell => {
                        PlaceKind::Mutable
                    }
                    _ => place.kind,
                };
                places.insert(binding.name.clone(), kind);
            }
        });
        match &expr.node {
            TypedExprNode::Borrow(place)
                if place.binding().is_none() || place.indices().next().is_some() =>
            {
                indexed.loans = true;
                indexed.writes = true;
            }
            TypedExprNode::MutWrite { place, .. }
                if place.binding().is_none() || place.indices().next().is_some() =>
            {
                indexed.writes = true;
            }
            _ => {}
        }
        expr.walk_children(|child| collect_places(child, places, indexed, storage_roots));
    }
    let trees = || std::iter::once(expr).chain(checked_alone);
    let mut places = HashMap::new();
    /// Whether a loan, and a loan or a write, reaches an entry or a cell through a reference:
    /// only then can a key the scope knows separate two regions in a check.
    #[derive(Default)]
    struct Indexed {
        loans: bool,
        writes: bool,
    }
    let mut indexed = Indexed::default();
    let mut storage = crate::ccl::place::StorageRoots {
        cells: crate::ccl::place::root_cell_sites(expr),
        ..Default::default()
    };
    for tree in trees() {
        collect_places(tree, &mut places, &mut indexed, &mut storage);
    }
    let mut errors = Vec::new();
    for tree in trees() {
        debug_assert_no_mut_var_let(tree);
        let mut found = Vec::new();
        check_places_go(tree, false, &mut found);
        let mut scope = crate::ccl::infer::solver::smt::BinderScope::default();
        exclusive_borrows(
            tree,
            &places,
            &mut found,
            &mut scope,
            indexed.loans,
            &storage,
        );
        unordered_accesses(
            tree,
            &places,
            &mut found,
            &mut scope,
            indexed.writes,
            &storage,
        );
        captured_mut_writes(tree, &places, &mut found);
        // A function returning a mutable variable carries it at the lambda, its binding and
        // each use, so a nested `Mut` is reported once per value.
        let (nested, found): (Vec<_>, Vec<_>) = found.into_iter().partition(|e| {
            matches!(
                e.error,
                InferError::MutInCompositeType { .. } | InferError::PlaceValueActsOnPlace { .. }
            )
        });
        errors.extend(found);
        errors.extend(one_per_value(tree, nested));
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

/// Post-inference invariant: **no `Let` binder is bound at an `Overwrite` history.**
///
/// This is what retired the discipline's third rule. `emit_let` reads through an
/// initializer that is a mutable variable, so the only binders left are
/// [`TypedExprNode::MutDecl`] (a `:=` introduction) and a borrowed
/// `Lambda` param — both declarations by construction. Checked rather than argued,
/// because the failure is silent: a mutable variable reaching a `Let` binder is an alias,
/// and an alias means a mutable variable with an unknown writer set.
///
/// A **feed** place on a `Let` is legal and common (`let d = Defer in …`), which is
/// why this keys on `mut_value_type` (`Overwrite` only) and not `is_place`.
fn debug_assert_no_mut_var_let(expr: &Expr) {
    if let TypedExprNode::Let { binding, .. } = &expr.node {
        debug_assert!(
            binding.ty.mut_value_type().is_none()
                || binding.parameter_mode == crate::ccl::place::ParameterMode::Borrow,
            "a `let` binder is bound at a mutable variable (`{}` : {}); an initializer that is a mutable \
             variable must read through, and only a `MutDecl`, a borrowed \
             param, or a compiler `Temporary` transporting one may bind one",
            binding.name,
            binding.ty
        );
    }
    expr.walk_children(debug_assert_no_mut_var_let);
}

/// Find a capability of a compute function nested in a type, including nominal payloads.
/// A data function's capabilities describe its construction, not its later use.
fn find_latent_capability(
    ty: &Type,
    matches: &impl Fn(&crate::ccl::capabilities::Capability) -> bool,
) -> Option<crate::ccl::capabilities::Capability> {
    use crate::ccl::capabilities::Capability;
    fn go(
        ty: &Type,
        matches: &impl Fn(&Capability) -> bool,
        visiting: &mut HashSet<usize>,
    ) -> Option<Capability> {
        if let Some(capabilities) = function_capabilities(ty)
            && let Some(capability) = capabilities.set().items().find(matches)
        {
            return Some(capability);
        }
        let mut found = None;
        ty.walk_children(|part| {
            if found.is_none() {
                found = go(part, matches, visiting);
            }
        });
        if found.is_none()
            && let Type::Nominal(decl, args) = ty
        {
            let identity = Rc::as_ptr(decl) as usize;
            if visiting.insert(identity) {
                found = go(
                    &decl.representation(&mut Closed::default(), args),
                    matches,
                    visiting,
                );
                visiting.remove(&identity);
            }
        }
        found
    }
    go(ty, matches, &mut HashSet::new())
}

/// Rule 2 on a type: a place type stands only where [`crate::ccl::place::visit_places`]
/// allows one, the root of a checked type (`allow_mut`) or a function's parameter, and a
/// `Mut(V)` or `Feed(V)` is well-formed only where no function type in `V` acts on a place.
fn check_no_nested_place(
    ty: &Type,
    allow_mut: bool,
    at: &dyn Fn() -> String,
    errors: &mut Vec<InferError>,
) {
    crate::ccl::place::visit_places(ty, allow_mut, &mut |place, allowed| {
        if !allowed {
            errors.push(InferError::MutInCompositeType {
                at: at(),
                ty: place.clone(),
            });
        }
        // A place's value type is well-formed only where no function type in it causes an
        // effect on a place, so no place is inside a place.
        let (_, value, kind) = place.history_parts().expect("visits a history");
        if let Some(effect) =
            find_latent_capability(value, &|c| c.may_act_on_a_place(&mut Closed::default()))
        {
            errors.push(InferError::PlaceValueActsOnPlace {
                at: at(),
                feed: kind == HistoryKind::Append,
                ty: Box::new(value.clone()),
                effect: Box::new(effect),
            });
        }
    });
}

/// Rule 2 (no nested place) on a single binder slot. Binder slots are unreachable by
/// `walk_children`; the caller enumerates them with
/// [`TypedExpr::walk_binders`](crate::ccl::TypedExpr::walk_binders).
///
/// There is no longer a rule about an *undeclared* binder holding a `Mut`: only
/// [`TypedExprNode::MutDecl`] and a borrowed `Lambda` param can bind a
/// mutable variable, both of which are declarations by construction. A `Let` cannot —
/// `emit_let` reads through an initializer that is a mutable variable, so `b = a` binds `b` at `a`'s
/// value. That is asserted rather than checked; see [`debug_assert_no_mut_var_let`].
fn check_binder(binding: &TypedBinding, errors: &mut Vec<InferError>) {
    // A binder slot is a top-level type position, so `Mut` itself is legal;
    // only a `Mut` *nested* in the declared type is a rule-2 violation.
    check_no_nested_place(
        &binding.ty,
        true,
        &|| binding.name.base().to_string(),
        errors,
    );
}

/// `argument` says `expr` is a call's argument, under the `let`s A-normalization put around it:
/// a tuple there is the call's arguments, each passed to one parameter, so a component may be a
/// borrowed place as a parameter may.
fn check_places_go(expr: &Expr, argument: bool, errors: &mut Vec<LocatedInferError>) {
    // A value parameter inference bound at a place received a `&` at a call: the parameter
    // reads, and nothing it does borrows (`docs/chl-spec.md`, "Places and values"). The body's
    // own reads of it would only repeat that defect.
    if let TypedExprNode::Lambda { params, .. } = &expr.node {
        let borrowed: Vec<&TypedBinding> = params
            .iter()
            .filter(|param| {
                param.parameter_mode == crate::ccl::place::ParameterMode::Value
                    && param.ty.is_place()
            })
            .collect();
        if !borrowed.is_empty() {
            errors.extend(borrowed.into_iter().map(|param| {
                LocatedInferError::new(
                    InferError::Place {
                        name: param.name.source_spelling().unwrap_or_default().to_string(),
                        defect: PlaceDefect::ValueParameterBorrowed,
                    },
                    expr.node_id(),
                )
            }));
            return;
        }
    }
    // This node's own violations, stamped with its id below.
    let mut here: Vec<InferError> = Vec::new();

    // The `symbolic(expr)` render for error labels is computed *lazily* — only
    // in the branches that actually raise an error — because this walk visits
    // every node and the no-error path is overwhelmingly common; rendering the
    // whole subtree at each node was quadratic for no diagnostic benefit.

    // `Let` and `ExprStmt` *forward* their value (and hence their type) from a
    // tail sub-expression that this walk visits and checks on its own. They
    // are therefore transparent to the value-position rules below: a `Mut` (or
    // a composite carrying one) reaching them via a trailing read is checked
    // at the node that actually reads/constructs it, not re-reported at every
    // forwarding ancestor.
    let forwards_tail = matches!(
        expr.node,
        TypedExprNode::Let { .. } | TypedExprNode::MutDecl { .. } | TypedExprNode::ExprStmt { .. }
    );

    // Rule 2 on this node's own type. A forwarder's type is its tail's, so the
    // tail's own check already covers it — skip to avoid ancestor-chain dupes.
    if !forwards_tail {
        match (&expr.node, expr.ty.peel_refinements()) {
            (TypedExprNode::Tuple(_) | TypedExprNode::Arguments(_), Type::Tuple(components))
                if argument =>
            {
                for c in components {
                    check_no_nested_place(c, true, &|| symbolic(expr), &mut here);
                }
            }
            _ => check_no_nested_place(&expr.ty, true, &|| symbolic(expr), &mut here),
        }
    }

    // Rule 2 on the binder slots `walk_children` does not reach.
    expr.walk_binders(|b| check_binder(b, &mut here));

    errors.extend(
        here.into_iter()
            .map(|e| LocatedInferError::new(e, expr.node_id())),
    );
    match &expr.node {
        TypedExprNode::Apply { function, argument } => {
            check_places_go(function, false, errors);
            check_places_go(argument, true, errors);
        }
        // An argument's `let`s pass it along as their body.
        TypedExprNode::Let {
            bound_expr, body, ..
        } if argument => {
            check_places_go(bound_expr, false, errors);
            check_places_go(body, true, errors);
        }
        _ => expr.walk_children(|e| check_places_go(e, false, errors)),
    }
}

/// A compute function's latent capabilities. A collection's capabilities record what ran when
/// it was built, rather than an access its value can perform during a later call.
fn function_capabilities(ty: &Type) -> Option<&crate::ccl::capabilities::Capabilities> {
    match ty.peel_refinements() {
        Type::Fun {
            fun_kind,
            capabilities,
            ..
        } if !fun_kind.resolved().is_data() => Some(capabilities),
        _ => None,
    }
}

/// A function's latent writes name only places outside its own binders. A local Mut or
/// ordinary borrowed content cannot be written through a capture. Root cells and
/// deferred places permit captured writes (`docs/chl-spec.md`, "Places and values").
fn captured_mut_writes(
    expr: &Expr,
    places: &HashMap<Name, crate::ccl::place::PlaceKind>,
    errors: &mut Vec<LocatedInferError>,
) {
    if matches!(expr.node, TypedExprNode::Lambda { .. })
        && let Some(capabilities) = function_capabilities(&expr.ty)
        && let Some(name) = capabilities.set().items().find_map(|capability| {
            let crate::ccl::capabilities::Capability::Causes(effect) = capability else {
                return None;
            };
            let name = effect.variable()?;
            places
                .get(name)
                .is_some_and(|kind| !kind.allows_captured_writes())
                .then(|| name.clone())
        })
    {
        errors.push(LocatedInferError::new(
            InferError::Place {
                name: name.source_spelling().unwrap_or_default().to_string(),
                defect: PlaceDefect::CapturedMutWrite,
            },
            expr.node_id(),
        ));
    }
    expr.walk_children(|child| captured_mut_writes(child, places, errors));
}

/// Check each call's exclusive borrows on the resolved tree: a mutable variable, induction or
/// transactional, is reached at most once through explicit loans, the callee's captures and
/// argument functions (`docs/chl-spec.md`, "Places and values"). A feed's borrows are shared:
/// contributions need no order.
fn exclusive_borrows(
    expr: &Expr,
    places: &HashMap<Name, crate::ccl::place::PlaceKind>,
    errors: &mut Vec<LocatedInferError>,
    scope: &mut crate::ccl::infer::solver::smt::BinderScope,
    indexed: bool,
    storage: &crate::ccl::place::StorageRoots,
) {
    fn parts<'a>(
        argument: &'a Expr,
        scope: &mut crate::ccl::infer::solver::smt::BinderScope,
        indexed: bool,
        pushed: &mut usize,
    ) -> Vec<&'a Expr> {
        match &argument.node {
            TypedExprNode::Arguments(components) | TypedExprNode::Tuple(components) => {
                components.iter().collect()
            }
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                if indexed {
                    scope.push_let(binding, Some(bound_expr));
                    *pushed += 1;
                }
                parts(body, scope, indexed, pushed)
            }
            _ => vec![argument],
        }
    }
    if let TypedExprNode::Apply { function, argument } = &expr.node {
        let mut pushed = 0;
        let parts = parts(argument, scope, indexed, &mut pushed);
        let mut borrowed: Vec<(&crate::ccl::place::Place, crate::ccl::place::Footprint)> =
            Vec::new();
        let mut report = |place: &crate::ccl::place::Place, defect| {
            errors.push(LocatedInferError::new(
                InferError::Place {
                    name: place.root.source_name().unwrap_or_default(),
                    defect,
                },
                expr.node_id(),
            ));
        };
        for part in &parts {
            if let TypedExprNode::Borrow(place) = &part.node
                && place
                    .binding()
                    .is_none_or(|name| places.get(name).is_some_and(|kind| kind.is_exclusive()))
            {
                let region = place.footprint();
                if let Some((earlier, _)) = borrowed
                    .iter()
                    .find(|(_, earlier_region)| region.overlaps_in(earlier_region, scope, storage))
                {
                    // Loans that differ only in their indices overlap because the compiler
                    // could not show the indices differ.
                    if shares_index_terms(earlier, place) {
                        report(place, PlaceDefect::IndicesNotShownDistinct);
                    } else {
                        report(place, PlaceDefect::BorrowedTwice);
                    }
                } else {
                    borrowed.push((place, region));
                }
            }
        }
        if !borrowed.is_empty()
            && let Some(capabilities) = function_capabilities(&function.ty)
        {
            let arguments = if matches!(function.ty.peel_refinements(), Type::Fun { binder, .. } if binder.parameter_count().is_some())
            {
                parts.clone()
            } else {
                vec![argument.as_ref()]
            };
            let capabilities = capabilities.at_arguments(&arguments);
            for (place, region) in &borrowed {
                let cell = storage.is_cell_region(region);
                if capabilities.accesses(region, cell, scope, storage) {
                    report(place, PlaceDefect::BorrowedTwice);
                }
            }
        }
        for part in parts
            .iter()
            .filter(|p| !matches!(p.node, TypedExprNode::Borrow(_)))
        {
            if let Some((place, _)) = borrowed.iter().find(|(_, region)| {
                let cell = storage.is_cell_region(region);
                find_latent_capability(&part.ty, &|c| c.accesses(region, cell, scope, storage))
                    .is_some()
            }) {
                report(place, PlaceDefect::BorrowedTwice);
            }
        }
        for _ in 0..pushed {
            scope.pop();
        }
    }
    walk_children_scoped(expr, scope, indexed, &mut |child, scope| {
        exclusive_borrows(child, places, errors, scope, indexed, storage);
    });
}

/// Visit each child of `expr` with `scope` holding the binders `expr` brings into scope for it,
/// and a branch's guard as a fact. Without indexed places no check consults the scope, so the
/// children are visited under it unchanged.
fn walk_children_scoped(
    expr: &Expr,
    scope: &mut crate::ccl::infer::solver::smt::BinderScope,
    indexed: bool,
    visit: &mut dyn FnMut(&Expr, &mut crate::ccl::infer::solver::smt::BinderScope),
) {
    if !indexed {
        expr.walk_children(|c| visit(c, scope));
        return;
    }
    use crate::ccl::scope::{ScopedItem, for_each_scoped_item};
    for_each_scoped_item(expr, &mut |item| {
        let ScopedItem::Child {
            expr: child,
            binders,
        } = item
        else {
            return;
        };
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &expr.node
            && binders.shadows(&binding.name)
        {
            scope.under_let(binding, bound_expr, |scope| visit(child, scope));
            return;
        }
        let mut pushed = 0;
        if let TypedExprNode::For { position, iter, .. } = &expr.node
            && binders.shadows(position)
            && let Some(ty) = iter.ty.domain()
        {
            scope.push(position, ty);
            pushed += 1;
        }
        expr.walk_binders(|binding| {
            if binders.shadows(&binding.name) {
                scope.push(&binding.name, binding.ty.clone());
                pushed += 1;
            }
        });
        let mut facts = Vec::new();
        // A `Case` takes the first branch whose guard holds, so a branch also assumes the
        // negation of every guard before it.
        if let TypedExprNode::Case { branches, .. } = &expr.node
            && let Some(at) = branches.iter().position(|b| std::ptr::eq(&b.body, child))
        {
            facts.push(branches[at].guard.clone_preserving_ids());
            for earlier in &branches[..at] {
                facts.push(
                    Expr::throwaway(TypedExprNode::UnaryOp(
                        crate::ccl::UnaryOpKind::Not,
                        Box::new(earlier.guard.clone_preserving_ids()),
                        Default::default(),
                    ))
                    .with_ty(Type::Base(crate::ccl::BaseType::Bool)),
                );
            }
        }
        scope.assuming(facts, |scope| visit(child, scope));
        for _ in 0..pushed {
            scope.pop();
        }
    });
}

/// Whether two places index the same positions of their paths, so that a proof about the index
/// terms could separate them.
fn shares_index_terms(a: &crate::ccl::place::Place, b: &crate::ccl::place::Place) -> bool {
    use crate::ccl::place::Projection;
    a.path
        .iter()
        .zip(&b.path)
        .any(|pair| matches!(pair, (Projection::Index(_), Projection::Index(_))))
}

/// Two parts of one statement that neither orders must not access overlapping places where either
/// writes (`docs/chl-spec.md`, "Ordering within a statement"). A part runs after every part whose
/// value it uses. After A-normalization a statement's parts are the chain of bindings hoisted
/// ahead of it ([`statement_parts`]), and one part uses another's value when it names that
/// binding, directly or through others. A part's accesses are its capabilities. The statement
/// itself uses every part, so its own accesses come after them all.
///
/// A read of a mutable variable is a binding of its own, which mutable-read naming shares among
/// the reads of one segment and moves ahead of a loop that only reads
/// (`crate::ccl::mut_read`). So a read counts at each use instead: one that is an operand of a
/// part stands beside the part's other operands, and one inside a part's branch, body or block
/// runs within that part.
fn unordered_accesses(
    expr: &Expr,
    places: &HashMap<Name, crate::ccl::place::PlaceKind>,
    errors: &mut Vec<LocatedInferError>,
    scope: &mut crate::ccl::infer::solver::smt::BinderScope,
    indexed: bool,
    storage: &crate::ccl::place::StorageRoots,
) {
    let mut reads = HashMap::new();
    collect_reads(expr, places, &mut reads);
    visit_statements(expr, &reads, errors, scope, indexed, storage, false);
}

/// Each binding of a mutable variable's read, to the read's capabilities.
fn collect_reads<'a>(
    expr: &'a Expr,
    places: &HashMap<Name, crate::ccl::place::PlaceKind>,
    reads: &mut HashMap<&'a Name, &'a crate::ccl::capabilities::Capabilities>,
) {
    if let TypedExprNode::Let {
        binding,
        bound_expr,
        ..
    } = &expr.node
        && is_part_binding(&binding.name)
        && matches!(&bound_expr.node, TypedExprNode::Var(x) if places.contains_key(x))
    {
        reads.insert(&binding.name, &bound_expr.capabilities);
    }
    expr.walk_children(|c| collect_reads(c, places, reads));
}

/// Whether a `let` binding `name` is one of a statement's parts: A-normalization's, or
/// mutable-read naming's.
fn is_part_binding(name: &Name) -> bool {
    name.is_anf_temp() || name.is_mut_read()
}

/// Whether `expr` binds one of a statement's parts.
fn is_part(expr: &Expr) -> bool {
    matches!(&expr.node, TypedExprNode::Let { binding, .. } if is_part_binding(&binding.name))
}

/// The parts hoisted ahead of the statement at `expr`, and the statement.
fn statement_parts(expr: &Expr) -> (Vec<(&TypedBinding, &Expr)>, &Expr) {
    let mut parts = Vec::new();
    let mut at = expr;
    while let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &at.node
        && is_part_binding(&binding.name)
    {
        parts.push((binding, bound_expr.as_ref()));
        at = body;
    }
    (parts, at)
}

/// Check each statement whose parts begin at or under `expr`; `chained` when `expr` continues
/// the parts of a statement already checked.
fn visit_statements(
    expr: &Expr,
    reads: &HashMap<&Name, &crate::ccl::capabilities::Capabilities>,
    errors: &mut Vec<LocatedInferError>,
    scope: &mut crate::ccl::infer::solver::smt::BinderScope,
    indexed: bool,
    storage: &crate::ccl::place::StorageRoots,
    chained: bool,
) {
    if !chained && is_part(expr) {
        let (parts, statement) = statement_parts(expr);
        // The parts' regions name earlier parts' values, all bound at the statement.
        let pushed = if indexed { parts.len() } else { 0 };
        for (binding, part) in parts.iter().take(pushed) {
            scope.push_let(binding, Some(part));
        }
        check_statement(&parts, statement, reads, errors, scope, storage);
        for _ in 0..pushed {
            scope.pop();
        }
    }
    let continues = is_part(expr);
    walk_children_scoped(expr, scope, indexed, &mut |child, scope| {
        let chained = continues
            && matches!(&expr.node, TypedExprNode::Let { body, .. } if std::ptr::eq(body.as_ref(), child));
        visit_statements(child, reads, errors, scope, indexed, storage, chained);
    });
}

/// The names `expr` reads as operands it evaluates before its own step, rather than in a
/// branch, a body or a block it runs.
fn operand_names(expr: &Expr) -> Vec<&Name> {
    fn operand<'a>(e: &'a Expr, names: &mut Vec<&'a Name>) {
        match &e.node {
            TypedExprNode::Var(name) => names.push(name),
            TypedExprNode::Arguments(components) | TypedExprNode::Tuple(components) => names
                .extend(components.iter().filter_map(|c| match &c.node {
                    TypedExprNode::Var(name) => Some(name),
                    _ => None,
                })),
            _ => {}
        }
    }
    let mut names = Vec::new();
    match &expr.node {
        TypedExprNode::Case { scrutinee, .. } => {
            if let Some(scrutinee) = scrutinee {
                operand(scrutinee, &mut names);
            }
        }
        TypedExprNode::For { iter, .. } => operand(iter, &mut names),
        TypedExprNode::Lambda { .. }
        | TypedExprNode::Let { .. }
        | TypedExprNode::Run { .. }
        | TypedExprNode::LetType { .. }
        | TypedExprNode::Try { .. }
        | TypedExprNode::Transact { .. }
        | TypedExprNode::LetRec { .. }
        | TypedExprNode::DefGroup { .. }
        | TypedExprNode::MutDecl { .. }
        | TypedExprNode::ExprStmt { .. }
        | TypedExprNode::Begin { .. }
        | TypedExprNode::Comprehension { .. }
        | TypedExprNode::Compose(_)
        | TypedExprNode::Copair(_)
        | TypedExprNode::Realized { .. } => {}
        _ => expr.walk_children(|c| operand(c, &mut names)),
    }
    names
}

/// The node a statement's operands stand under: past the binding or the write naming it.
fn statement_root(mut statement: &Expr) -> &Expr {
    loop {
        statement = match &statement.node {
            TypedExprNode::Let {
                binding,
                bound_expr,
                ..
            } if !is_part_binding(&binding.name) => bound_expr,
            TypedExprNode::ExprStmt { expr, .. } => expr,
            TypedExprNode::MutDecl { init, .. } => init,
            _ => return statement,
        }
    }
}

fn check_statement(
    parts: &[(&TypedBinding, &Expr)],
    statement: &Expr,
    reads: &HashMap<&Name, &crate::ccl::capabilities::Capabilities>,
    errors: &mut Vec<LocatedInferError>,
    scope: &crate::ccl::infer::solver::smt::BinderScope,
    storage: &crate::ccl::place::StorageRoots,
) {
    use crate::ccl::capabilities::Capabilities;
    /// A part, a read standing as an operand, or the statement: what it does, and where.
    struct Node<'a> {
        accesses: Vec<&'a Capabilities>,
        at: &'a Expr,
    }
    let mut nodes: Vec<Node> = Vec::new();
    // `before[x]`: the nodes `x` runs directly before.
    let mut before: Vec<Vec<usize>> = Vec::new();
    let mut part_node: HashMap<&Name, usize> = HashMap::new();
    for (binding, part) in parts {
        if !reads.contains_key(&binding.name) {
            part_node.insert(&binding.name, nodes.len());
            nodes.push(Node {
                accesses: vec![&part.capabilities],
                at: part,
            });
            before.push(Vec::new());
        }
    }
    // The statement uses every part, so it comes after them all: only the reads among its
    // operands can stand beside a part.
    let root = statement_root(statement);
    let users: Vec<(usize, &Expr, bool)> = parts
        .iter()
        .filter_map(|(binding, part)| part_node.get(&binding.name).map(|&n| (n, *part, true)))
        .chain(std::iter::once((nodes.len(), root, false)))
        .collect();
    nodes.push(Node {
        accesses: Vec::new(),
        at: root,
    });
    before.push(Vec::new());
    // The node standing for each operand of a user: the part it names, or a read.
    let mut operand_node: HashMap<(usize, &Name), usize> = HashMap::new();
    for &(user, expr, whole) in &users {
        let operands = operand_names(expr);
        let used: Vec<Name> = if whole {
            crate::ccl::ccl_utils::free_names_in_value(expr)
                .into_iter()
                .collect()
        } else {
            operands.iter().map(|name| (*name).clone()).collect()
        };
        for name in &used {
            if let Some((key, &part)) = part_node.get_key_value(name) {
                before[part].push(user);
                operand_node.insert((user, *key), part);
            }
            let Some((key, &read)) = reads.get_key_value(name) else {
                continue;
            };
            if operands.contains(key) {
                operand_node.insert((user, *key), nodes.len());
                nodes.push(Node {
                    accesses: vec![read],
                    at: expr,
                });
                before.push(vec![user]);
            } else {
                nodes[user].accesses.push(read);
            }
        }
    }
    // The right operand of `and` or `or` runs after the left one.
    let reach = reachability(&before);
    let mut sequenced = Vec::new();
    for &(user, expr, _) in &users {
        let TypedExprNode::BinOp {
            left,
            op:
                crate::ccl::BinOpKind::BoolLogic(
                    crate::ccl::LogicKind::And
                    | crate::ccl::LogicKind::AndRefined
                    | crate::ccl::LogicKind::Or
                    | crate::ccl::LogicKind::OrRefined,
                ),
            right,
            ..
        } = &expr.node
        else {
            continue;
        };
        let operand = |e: &Expr| match &e.node {
            TypedExprNode::Var(name) => operand_node.get(&(user, name)).copied(),
            _ => None,
        };
        if let (Some(left), Some(right)) = (operand(left), operand(right)) {
            for x in (0..nodes.len()).filter(|&x| x == right || reach[x].contains(&right)) {
                sequenced.push((left, x));
            }
        }
    }
    for (x, y) in sequenced {
        before[x].push(y);
    }
    let reach = reachability(&before);
    let summaries: Vec<Summary> = nodes.iter().map(|n| Summary::of(&n.accesses)).collect();
    let mut reported = HashSet::new();
    for y in 0..nodes.len() {
        for x in (0..y).filter(|&x| !reach[x].contains(&y) && !reach[y].contains(&x)) {
            let Some((place, writer)) = summaries[x]
                .writes_into(&nodes[y].accesses, &summaries[y], scope, storage)
                .map(|p| (p, x))
                .or_else(|| {
                    summaries[y]
                        .writes_into(&nodes[x].accesses, &summaries[x], scope, storage)
                        .map(|p| (p, y))
                })
                // Two tops, which name no place, may reach one cell: one writes what the other
                // reads or writes.
                .or_else(|| {
                    summaries[x]
                        .tops_conflict(&summaries[y])
                        .then(|| (String::new(), x))
                })
            else {
                continue;
            };
            if reported.insert(place.clone()) {
                errors.push(LocatedInferError::new(
                    InferError::Place {
                        name: place,
                        defect: PlaceDefect::Unordered,
                    },
                    nodes[writer].at.node_id(),
                ));
            }
        }
    }
}

/// For each node, the nodes it runs before: those `before` leads it to.
fn reachability(before: &[Vec<usize>]) -> Vec<HashSet<usize>> {
    (0..before.len())
        .map(|from| {
            let mut seen = HashSet::new();
            let mut stack = before[from].clone();
            while let Some(x) = stack.pop() {
                if seen.insert(x) {
                    stack.extend(&before[x]);
                }
            }
            seen
        })
        .collect()
}

/// The regions a node's capabilities write and touch, and the tops that may write anything.
struct Summary {
    writes: Vec<(crate::ccl::place::Footprint, bool)>,
    touches: Vec<(crate::ccl::place::Footprint, bool)>,
    may_write: Vec<crate::ccl::capabilities::Capability>,
    /// Every top, of either direction: a clause parameter stands for what its caller passes,
    /// which no top here has.
    tops: Vec<crate::ccl::capabilities::Capability>,
}

impl Summary {
    fn of(accesses: &[&crate::ccl::capabilities::Capabilities]) -> Self {
        use crate::ccl::capabilities::{Capability, Effect};
        let mut summary = Summary {
            writes: Vec::new(),
            touches: Vec::new(),
            may_write: Vec::new(),
            tops: Vec::new(),
        };
        for item in accesses
            .iter()
            .flat_map(|c| c.set().items().collect::<Vec<_>>())
        {
            match &item {
                Capability::Causes(
                    effect @ (Effect::Write(region) | Effect::WriteCell(region)),
                ) => {
                    let cell = matches!(effect, Effect::WriteCell(_));
                    summary.writes.push((region.clone(), cell));
                    summary.touches.push((region.clone(), cell));
                }
                Capability::Requires(requirement) => {
                    summary.touches.extend(
                        requirement
                            .footprint()
                            .map(|region| (region.clone(), requirement.reads_cell())),
                    );
                }
                Capability::Every(_) | Capability::Param(_) => {
                    if matches!(item, Capability::Every(_)) {
                        summary.tops.push(item.clone());
                    }
                    if item.of_causes() {
                        summary.may_write.push(item);
                    }
                }
                _ => {}
            }
        }
        summary
    }

    /// Whether a top of one summary may write a cell that a top of the other may read or write:
    /// the tops name no place a region could compare, so the families stand for them.
    fn tops_conflict(&self, other: &Summary) -> bool {
        use crate::ccl::capabilities::{Capability, Family};
        use crate::ccl::infer::solver::Closed;
        let includes = |tops: &[Capability], family: Family| {
            let top = Capability::Every(family.top());
            tops.iter()
                .any(|t| t.may_include(&mut Closed::default(), &top))
        };
        [
            (Family::WriteCell, Family::ReadCell),
            (Family::WriteCell, Family::WriteCell),
        ]
        .into_iter()
        .any(|(write, other_use)| {
            (includes(&self.tops, write) && includes(&other.tops, other_use))
                || (includes(&other.tops, write) && includes(&self.tops, other_use))
        })
    }

    /// The root of a region this writes and `other` reads or writes, as the source spells it.
    fn writes_into(
        &self,
        other: &[&crate::ccl::capabilities::Capabilities],
        other_summary: &Summary,
        scope: &crate::ccl::infer::solver::smt::BinderScope,
        storage: &crate::ccl::place::StorageRoots,
    ) -> Option<String> {
        use crate::ccl::place::{Footprint, FootprintRoot};
        let region = self
            .writes
            .iter()
            .find(|(region, cell)| {
                other
                    .iter()
                    .any(|c| c.accesses(region, *cell, scope, storage))
            })
            .or_else(|| {
                other_summary.touches.iter().find(|(region, cell)| {
                    self.may_write
                        .iter()
                        .any(|top| top.accesses(region, *cell, scope, storage))
                })
            })
            .map(|(region, _)| region)?;
        Some(match &region.root {
            FootprintRoot::Binding(name)
            | FootprintRoot::Cell {
                binding: Some(name),
                ..
            } => name.source_spelling().unwrap_or_default().to_string(),
            // A cell reached through a reference: name the reference.
            root => Footprint {
                root: root.clone(),
                path: Vec::new(),
            }
            .to_string(),
        })
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::Annotation;
    use crate::ccl::Duplicate;
    use crate::ccl::infer::solver::Solver;

    use crate::ccl::BaseType;
    use crate::ccl::Occurrence;
    use crate::ccl::RecordEntry;
    use crate::ccl::infer::{bool_lit_ty, int_lit_ty, str_lit_ty};
    use crate::ccl::symbolic::symbolic;
    use crate::ccl::{
        AggregateKind, ArithmeticKind, BinOpKind, BindingTransparency, Branch, CompareKind, Expr,
        Lit, LogicKind, Type, TypedBinding, TypedExpr, TypedExprNode,
    };

    #[test]
    fn nominal_callback_payloads_retain_latent_access() {
        use crate::ccl::ProjKey;
        use crate::ccl::capabilities::{Capabilities, CapabilitySet, Effect};
        use crate::ccl::nominal::{NominalCtor, NominalDecl, WrittenOrder};
        use crate::ccl::place::{Footprint, FootprintStep};

        let region = |n| Footprint {
            root: Name::from("stock").into(),
            path: vec![FootprintStep::Field(ProjKey::Index(n))],
        };
        let mut set = CapabilitySet::default();
        set.causes.insert(Effect::WriteCell(region(0)));
        let callback = Type::fun(Type::Base(BaseType::Int), Type::Base(BaseType::Int))
            .with_capabilities(Capabilities::known(set));
        let span = chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0);
        let decl = NominalDecl::declared_in(Vec::new(), "Action".into(), Vec::new(), span, false);
        decl.define(vec![NominalCtor {
            name: "new".into(),
            span,
            params: vec![(None, callback)],
            orders: vec![WrittenOrder::Whole],
        }])
        .unwrap();
        let ty = Type::Nominal(decl, Vec::new());
        assert!(
            find_latent_capability(&ty, &|c| c.accesses(
                &region(0),
                false,
                &Default::default(),
                &Default::default()
            ))
            .is_some()
        );
        assert!(
            find_latent_capability(&ty, &|c| c.accesses(
                &region(1),
                false,
                &Default::default(),
                &Default::default()
            ))
            .is_none()
        );
        assert!(
            find_latent_capability(&ty, &|c| c.may_act_on_a_place(&mut Closed::default()))
                .is_some()
        );

        use crate::ccl::place::{Place, PlaceKind, Projection};
        let root = Name::from("stock");
        let places = HashMap::from([(root.clone(), PlaceKind::Cell)]);
        for (field, conflicts) in [(0, true), (1, false)] {
            let place = Place {
                path: vec![Projection::Field {
                    key: ProjKey::Index(field),
                    occurrence: Occurrence::mint(),
                }],
                ..Place::whole(&root, Occurrence::mint())
            };
            let argument = Expr::tuple(vec![
                Expr::borrow(place),
                Expr::var("action").with_ty(ty.clone()),
            ]);
            let call = Expr::apply(argument, Expr::var("invoke"));
            let mut errors = Vec::new();
            exclusive_borrows(
                &call,
                &places,
                &mut errors,
                &mut Default::default(),
                false,
                &Default::default(),
            );
            assert_eq!(errors.len(), usize::from(conflicts));
        }
    }

    #[test]
    fn a_returned_functions_capabilities_do_not_overlap_the_callees_loan() {
        use crate::ccl::capabilities::{Capabilities, CapabilitySet, Effect};
        let counter = Name::fresh("counter");
        let int = Type::Base(BaseType::Int);
        let unit = || Expr::lit(Lit::Unit).with_ty(Type::Base(BaseType::Unit));
        let history = Type::history(
            Type::default_txn_for_tests(),
            int.clone(),
            HistoryKind::Overwrite,
        );
        let mut effects = CapabilitySet::default();
        effects
            .causes
            .insert(Effect::WriteCell(counter.clone().into()));
        let mut callback = Expr::lambda(
            Name::fresh("amount"),
            Occurrence::mint(),
            int.clone(),
            unit(),
        );
        callback.ty = callback.ty.with_capabilities(Capabilities::known(effects));
        let result = callback.ty.clone();
        let maker = Expr::lambda(
            Name::fresh("other"),
            Occurrence::mint(),
            history.clone(),
            callback,
        );
        let loan = Expr::borrow(crate::ccl::place::Place::whole(
            &counter,
            Occurrence::mint(),
        ))
        .with_ty(history.clone());
        let call = Expr::apply(loan, maker).with_ty(result);
        let body = Expr::expr_stmt(call, unit());
        let program = Expr::storage_decl(
            crate::ccl::StorageKind::Cell,
            counter,
            Occurrence::mint(),
            history,
            Expr::lit(Lit::int(0)).with_ty(int),
            body,
        )
        .with_ty(Type::Base(BaseType::Unit));
        assert!(check_places(&program, &[]).is_ok());
    }

    #[test]
    fn defect_identity_ignores_sites_and_bound_binder_spelling() {
        let function = |name: &str| Type::Fun {
            binder: crate::ccl::FunBinder::Whole(name.into()),
            fun_kind: crate::ccl::ty::FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Base(BaseType::String)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        let error = |name, at: &str| InferError::ExpectedFunction {
            found: function(name),
            at: at.into(),
        };
        assert!(error("x", "first use").same_defect(&error("y", "second use")));
        assert!(
            InferError::UnresolvedInfer {
                id: InferVarId(1),
                at: "x".into()
            }
            .same_defect(&InferError::UnresolvedInfer {
                id: InferVarId(2),
                at: "y".into()
            })
        );
    }

    #[test]
    fn defect_identity_preserves_kinds_and_free_variables() {
        let solver = &mut Solver::new();
        let function = |kind| Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: kind,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        let error = |ty| InferError::ExpectedFunction {
            found: ty,
            at: String::new(),
        };
        let compute = error(function(crate::ccl::ty::FunKind::Compute));
        let data = error(function(crate::ccl::ty::FunKind::Data(None)));
        assert!(!compute.same_defect(&data));
        let a = error(Type::Infer(crate::ccl::InferVar::fresh(solver, 0)));
        let b = error(Type::Infer(crate::ccl::InferVar::fresh(solver, 0)));
        assert_eq!(format!("{a:?}"), format!("{b:?}"));
        assert!(!a.same_defect(&b));
    }

    #[test]
    fn defect_identity_compares_bound_witnesses_and_preserves_their_kinds() {
        use crate::ccl::ty::TypeKind;
        let error = |kind| InferError::ExpectedFunction {
            found: Type::sum_over(kind, None, Type::Base(BaseType::Int)),
            at: String::new(),
        };
        assert!(error(TypeKind::UIntRanges).same_defect(&error(TypeKind::UIntRanges)));
        assert!(!error(TypeKind::UIntRanges).same_defect(&error(TypeKind::Type)));
    }

    #[test]
    fn defect_identity_compares_predicates_modulo_bound_names() {
        let error = |predicate| InferError::NoJoinOverBinder {
            binders: vec![],
            reads: vec![],
            predicate: Rc::new(predicate),
            position: JoinedPosition::Keys,
            site: JoinSite::Contribution,
            fed_elsewhere: false,
        };
        let predicate = |name: &str| {
            Expr::lambda(
                name,
                Occurrence::mint(),
                Type::Base(BaseType::Int),
                Expr::var(name),
            )
        };
        assert!(error(predicate("x")).same_defect(&error(predicate("y"))));
        assert!(!error(Expr::var("x")).same_defect(&error(Expr::var("y"))));
    }

    #[test]
    fn a_mismatch_between_two_variables_is_not_called_identical() {
        let solver = &mut Solver::new();
        let rendered = format!(
            "{:?}",
            InferError::TypeMismatch {
                ctx: "this call".to_string(),
                found: Box::new(Type::Infer(crate::ccl::InferVar::fresh(solver, 0))),
                expected: Some(Box::new(Type::Infer(crate::ccl::InferVar::fresh(
                    solver, 0
                )))),
            }
        );
        assert_eq!(
            rendered,
            "Type mismatch for this call: expected ‹?1›, found ‹?2›"
        );
    }

    #[test]
    fn requirement_lines_share_the_headers_variable_numbering() {
        let solver = &mut Solver::new();
        let a = Type::Infer(crate::ccl::InferVar::fresh(solver, 0));
        let b = Type::Infer(crate::ccl::InferVar::fresh(solver, 0));
        let rendered = format!(
            "{:?}",
            InferError::RequirementContradictsBound {
                found: Box::new(a.clone()),
                required: Box::new(b.clone()),
                requirements: vec![StatedRequirement {
                    trait_: "Addable".into(),
                    position: 0,
                    accepted: vec![b],
                    siblings: vec![(1, vec![a])],
                }],
            }
        );
        assert!(
            rendered.starts_with("This value is already ‹?1›, but it is required to be ‹?2›"),
            "{rendered}"
        );
        assert!(
            rendered.contains("Addable accepts only ‹?2› as its operand 1 (its operand 2 is ‹?1›)"),
            "{rendered}"
        );
    }

    #[test]
    fn independent_requirements_keep_their_variables_distinct() {
        let solver = &mut Solver::new();
        let a = Type::Infer(crate::ccl::InferVar::fresh(solver, 0));
        let b = Type::Infer(crate::ccl::InferVar::fresh(solver, 0));
        let requirements = [a, b].map(|ty| StatedRequirement {
            trait_: "Addable".into(),
            position: 0,
            accepted: vec![ty],
            siblings: Vec::new(),
        });
        let rendered = format!(
            "{:?}",
            InferError::UnsatisfiableOperand {
                requirements: requirements.into(),
            }
        );
        assert!(rendered.contains("Addable accepts only ‹?1› as its operand 1"));
        assert!(rendered.contains("Addable accepts only ‹?2› as its operand 1"));
    }
    /// [`infer`] with the blame nodes stripped, for the assertions that compare
    /// error *payloads*.
    ///
    /// These trees are built by hand rather than lowered, so there is no
    /// projection a blame node could resolve against and nothing to assert about
    /// one. Named rather than shadowing `infer`: a test that calls `infer` is
    /// calling the real entry point, and a test that discards locations says so
    /// at the call site.
    fn infer_bare(
        expr: &mut Expr,
        ctx: &mut TypeInferenceContext,
    ) -> Result<Type, Vec<InferError>> {
        infer(expr, ctx).map_err(LocatedInferError::bare)
    }

    /// The located signature's contract: an emit-time error names the node it was
    /// raised at, so the caller can resolve a span without a side channel to keep
    /// aligned. `x + 1` with `x` unbound fails in pass 1, whose blame node is the
    /// innermost failing node. (Calls `infer` directly, not the location-stripping
    /// [`infer_bare`] the payload assertions use.)
    #[test]
    fn infer_pairs_each_error_with_its_blame_node() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::binop(
            Expr::var("x"),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            Expr::lit(Lit::int(1)),
        );
        // The blame is the innermost rule that saw the error — the `Var` node,
        // not the enclosing `BinOp` that propagated it.
        let blamed = match &expr.node {
            crate::ccl::TypedExprNode::BinOp { left, .. } => left.node_id(),
            other => panic!("expected a BinOp, got {other:?}"),
        };
        let errors = infer(&mut expr, &mut ctx).expect_err("`x` is unbound");
        assert_eq!(errors.len(), 1);
        assert!(matches!(errors[0].error, InferError::UnboundVariable(_)));
        assert_eq!(
            errors[0].node_id, blamed,
            "an emit error is blamed on the node that raised it"
        );
    }

    /// Every emit-path error kind is blamed on the node that raised it, not on an
    /// ancestor and not on nothing.
    ///
    /// `LocatedInferError`'s node is mandatory, so "is it located" is not the
    /// question — *which* node is. Each case names the node whose rule should own
    /// the failure; the assertion is that the innermost rule to see the error is
    /// the one that stamps it.
    #[test]
    fn emit_errors_are_blamed_on_the_raising_node() {
        // An unbound `Var` under two layers of structure: the `Var`'s own rule
        // raises, so neither the `Tuple` nor the `Lit` sibling may take the blame.
        let mut expr = Expr::tuple(vec![Expr::lit(Lit::int(1)), Expr::var("nope")]);
        let var_id = match &expr.node {
            TypedExprNode::Tuple(elts) => elts[1].node_id(),
            other => panic!("expected a Tuple, got {other:?}"),
        };
        let errors = infer(
            &mut expr,
            &mut TypeInferenceContext::with_instances(crate::ccl::lower::std_instances()),
        )
        .expect_err("`nope` is unbound");
        assert_eq!(errors[0].node_id, var_id);
        assert!(matches!(errors[0].error, InferError::UnboundVariable(_)));

        // An annotation conflict: `bind_annotation` raises while the annotated
        // `let`'s rule is running, and the error moves to the annotation's occurrence,
        // which locates the type the source writes.
        let annotation = Annotation::new(Type::Base(BaseType::String), Occurrence::mint());
        let annotation_id = annotation.occurrence.id();
        let mut expr = Expr::new(TypedExprNode::Let {
            binding: TypedBinding::new_annotated("x", Occurrence::mint(), annotation),
            bound_expr: Box::new(Expr::lit(Lit::int(1))),
            body: Box::new(Expr::var("x")),
        });
        let errors = infer(
            &mut expr,
            &mut TypeInferenceContext::with_instances(crate::ccl::lower::std_instances()),
        )
        .expect_err("Int bound to a String annotation");
        assert_eq!(errors[0].node_id, annotation_id);
        assert!(matches!(
            errors[0].error,
            InferError::AnnotationMismatch { .. }
        ));

        // A constraint failure inside a `BinOp`: `require_sub` raises under the
        // `BinOp`'s rule, so the operator node owns it rather than either operand.
        let mut expr = Expr::binop(
            Expr::lit(Lit::int(1)),
            BinOpKind::BoolLogic(LogicKind::And),
            Expr::lit(Lit::int(2)),
        );
        let binop_id = expr.node_id();
        let errors = infer(
            &mut expr,
            &mut TypeInferenceContext::with_instances(crate::ccl::lower::std_instances()),
        )
        .expect_err("`and` over Int operands");
        assert_eq!(errors[0].node_id, binop_id);
    }

    // -----------------------------------------------------------------------
    // Unit tests
    // -----------------------------------------------------------------------

    #[test]
    fn test_infer_literals() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        assert_eq!(
            infer(&mut Expr::lit(Lit::int(42)), &mut ctx),
            Ok(int_lit_ty(42))
        );
        assert_eq!(
            infer(&mut Expr::lit(Lit::String("hello".into())), &mut ctx),
            Ok(str_lit_ty("hello"))
        );
        assert_eq!(
            infer(&mut Expr::lit(Lit::Bool(true)), &mut ctx),
            Ok(bool_lit_ty(true))
        );
        assert_eq!(
            infer(&mut Expr::lit(Lit::Unit), &mut ctx),
            Ok(Type::Base(BaseType::Unit))
        );
    }

    #[test]
    fn test_infer_annotated_lambda() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // λ x : Int → x  =>  Fun(Int, Int)
        let mut expr = Expr::lambda(
            "x",
            Occurrence::mint(),
            Type::Base(BaseType::Int),
            Expr::var("x"),
        );
        let ty = infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(
            ty,
            Type::Fun {
                binder: crate::ccl::FunBinder::None,
                fun_kind: crate::ccl::ty::FunKind::Compute,
                domain: Box::new(Type::Base(BaseType::Int)),
                codomain: Box::new(Type::Base(BaseType::Int)),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            }
        );
    }

    #[test]
    fn test_infer_apply_annotates_lambda() {
        let solver = &mut Solver::new();
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // Apply(λ x → x, 42) should annotate x : 42 and return 42 — the identity
        // returns its argument, so the argument's own type flows all the way out.
        let mut expr = Expr::apply(
            Expr::lit(Lit::int(42)),
            Expr::lambda("x", Occurrence::mint(), Type::infer(solver), Expr::var("x")),
        );
        let ty = infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(ty, int_lit_ty(42));
        // Verify the lambda was annotated in place.
        if let TypedExprNode::Apply { function, .. } = &expr.node {
            if let TypedExprNode::Lambda { params, .. } = &function.node {
                let param = &params[0];
                assert_eq!(param.ty, int_lit_ty(42));
            } else {
                panic!("expected Lambda in function position");
            }
        }
    }

    #[test]
    fn test_infer_list() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // [10, 20]  =>  Fun(UIntRange(2), Int)
        let mut expr = Expr::list(vec![Expr::lit(Lit::int(10)), Expr::lit(Lit::int(20))]);
        let ty = infer(&mut expr, &mut ctx).unwrap();
        // A list literal is a **data** function (domain).
        assert_eq!(
            ty,
            Type::data_fun(Type::UIntRange(2), Type::Base(BaseType::Int))
        );
    }

    /// An empty list literal with nothing to fix its element type takes `unit`.
    ///
    /// The choice is `pin_empty_list_element`'s, made after the constraints are in,
    /// so a use site or an annotation that names an element type gets it instead
    /// (`empty_list_takes_its_element_type_from_the_use_site`). Emission leaves the
    /// element a variable and this is what it resolves to when nothing demands
    /// anything of it.
    #[test]
    fn test_infer_list_empty() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::list(vec![]);
        let ty = infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(
            ty,
            Type::data_fun(Type::UIntRange(0), Type::Base(BaseType::Unit))
        );
    }

    #[test]
    fn test_infer_unbound_var() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let result = infer_bare(&mut Expr::var("y"), &mut ctx);
        assert_eq!(result, Err(vec![InferError::UnboundVariable("y".into())]));
    }

    /// The place-target forms resolve their target by name; an unbound target is
    /// an `UnboundVariable`, as for a `Var` use, blamed on the target-form node.
    #[test]
    fn test_infer_unbound_feed_target() {
        let cases = [
            Expr::feed("ghost", Occurrence::mint(), Expr::lit(Lit::int(1))),
            Expr::define("ghost", Occurrence::mint(), Expr::lit(Lit::int(1))),
            Expr::mut_write("ghost", Occurrence::mint(), Expr::lit(Lit::int(1))),
        ];
        for mut expr in cases {
            let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
            let target_form = expr.node_id();
            let errors = infer(&mut expr, &mut ctx).expect_err("`ghost` is unbound");
            assert_eq!(errors.len(), 1, "{expr:?}");
            assert_eq!(
                errors[0].error,
                InferError::UnboundVariable("ghost".into()),
                "{expr:?}"
            );
            assert_eq!(errors[0].node_id, target_form, "{expr:?}");
        }
    }

    #[test]
    fn test_infer_cannot_infer_param() {
        let solver = &mut Solver::new();
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // λ x → x  — standalone; x is referenced but never used as an Apply argument.
        // inference permits unconstrained lambdas; returns Fun(Infer, Infer).
        let mut expr = Expr::lambda("x", Occurrence::mint(), Type::infer(solver), Expr::var("x"));
        let ty = infer(&mut expr, &mut ctx).expect("inference allows unconstrained λ x → x");
        assert!(
            matches!(ty, Type::Fun { .. }),
            "expected Fun type, got {ty:?}"
        );
    }

    /// `λ p → p._0` where `p : (_, _)`.
    ///
    /// The body constrains `p._0` and leaves `p._1` unconstrained, and inference returns a
    /// `Fun` rather than refusing the partly inferred parameter.
    #[test]
    fn test_cannot_infer_nested_tuple_param() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let body = Expr::apply(Expr::var("p"), Expr::proj_index(0));
        let mut expr = TypedExpr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "p".into(),
                ty: Type::Tuple(vec![Type::Hole, Type::Hole]),
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(body),
        });
        let ty = infer(&mut expr, &mut ctx).expect("inference allows partially-constrained params");
        assert!(
            matches!(ty, Type::Fun { .. }),
            "expected Fun type, got {ty:?}"
        );
    }

    /// Builds the unannotated list-comp CCL for `[elt for var in source]`.
    ///
    /// Produces:
    /// ```text
    /// λ __list_comp_var (?N) →
    ///   Apply(λ var (?M) → elt,
    ///         Apply(source, Var(__list_comp_var)))
    /// ```
    fn list_comp_unannotated(solver: &mut Solver, source: Expr, var: &str, elt: Expr) -> Expr {
        Expr::lambda(
            "__list_comp_var",
            Occurrence::mint(),
            Type::infer(solver),
            Expr::apply(
                Expr::apply(Expr::var("__list_comp_var"), source),
                Expr::lambda(var, Occurrence::mint(), Type::infer(solver), elt),
            ),
        )
    }

    #[test]
    fn test_infer_outer_lambda_constraint() {
        let solver = &mut Solver::new();
        // [x for x in [10, 20]] — unannotated; infer should annotate both lambdas.
        let mut expr = list_comp_unannotated(
            solver,
            Expr::list(vec![Expr::lit(Lit::int(10)), Expr::lit(Lit::int(20))]),
            "x",
            Expr::var("x"),
        );
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        infer(&mut expr, &mut ctx).unwrap();

        assert_eq!(
            symbolic(&expr),
            "λ __list_comp_var : 0..2 → __list_comp_var ▷ [10, 20] ▷ (λ x : Int → x)"
        );
    }

    #[test]
    fn test_infer_const_body_comp() {
        let solver = &mut Solver::new();
        // [42 for x in [10, 20]]
        let mut expr = list_comp_unannotated(
            solver,
            Expr::list(vec![Expr::lit(Lit::int(10)), Expr::lit(Lit::int(20))]),
            "x",
            Expr::lit(Lit::int(42)),
        );
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        infer(&mut expr, &mut ctx).unwrap();

        assert_eq!(
            symbolic(&expr),
            "λ __list_comp_var : 0..2 → __list_comp_var ▷ [10, 20] ▷ (λ x : Int → 42)"
        );
    }

    #[test]
    fn test_infer_binop_body_comp() {
        let solver = &mut Solver::new();
        // [x + 2 for x in [10, 20]]
        let body = Expr::binop(
            Expr::var("x"),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            Expr::lit(Lit::int(2)),
        );
        let mut expr = list_comp_unannotated(
            solver,
            Expr::list(vec![Expr::lit(Lit::int(10)), Expr::lit(Lit::int(20))]),
            "x",
            body,
        );
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        infer(&mut expr, &mut ctx).unwrap();

        assert_eq!(
            symbolic(&expr),
            "λ __list_comp_var : 0..2 → __list_comp_var ▷ [10, 20] ▷ (λ x : Int → x + 2)"
        );
    }

    #[test]
    fn test_infer_nested_comprehension() {
        let solver = &mut Solver::new();
        // [y for y in [x for x in [10, 20]]]
        // Both outer and inner comp lambdas start unannotated.
        let inner_comp = list_comp_unannotated(
            solver,
            Expr::list(vec![Expr::lit(Lit::int(10)), Expr::lit(Lit::int(20))]),
            "x",
            Expr::var("x"),
        );
        let outer_comp = list_comp_unannotated(solver, inner_comp, "y", Expr::var("y"));
        // Lowering uniquifies before inference, which binds every name once.
        let mut outer_comp = crate::ccl::uniquify::run(outer_comp);
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        infer(&mut outer_comp, &mut ctx).unwrap();

        assert_eq!(
            symbolic(&outer_comp),
            "λ __list_comp_var : 0..2 → __list_comp_var \
             ▷ (λ __list_comp_var : 0..2 → __list_comp_var ▷ [10, 20] ▷ (λ x : Int → x)) \
             ▷ (λ y : Int → y)"
        );
    }

    // -----------------------------------------------------------------------
    // collect_param_constraint: multi-use tests
    // -----------------------------------------------------------------------

    /// Builds `λ x → BinOp(Apply(f, Var(x)), op, Apply(g, Var(x)))` where `f`
    /// and `g` are annotated lambdas with the given param types.
    fn double_apply_lambda(solver: &mut Solver, f_param_ty: Type, g_param_ty: Type) -> Expr {
        let f = Expr::lambda("a", Occurrence::mint(), f_param_ty, Expr::var("a"));
        let g = Expr::lambda("b", Occurrence::mint(), g_param_ty, Expr::var("b"));
        Expr::lambda(
            "x",
            Occurrence::mint(),
            Type::infer(solver),
            Expr::binop(
                Expr::apply(Expr::var("x"), f),
                BinOpKind::Arithmetic(ArithmeticKind::Add),
                Expr::apply(Expr::var("x"), g),
            ),
        )
    }

    #[test]
    fn test_collect_multi_same_type() {
        let solver = &mut Solver::new();
        // λ x → Apply(λ a:Int → a, Var(x)) + Apply(λ b:Int → b, Var(x))
        // Both constraints are Int → infers x : Int.
        let mut expr =
            double_apply_lambda(solver, Type::Base(BaseType::Int), Type::Base(BaseType::Int));
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let ty = infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(
            ty,
            Type::Fun {
                binder: crate::ccl::FunBinder::None,
                fun_kind: crate::ccl::ty::FunKind::Compute,
                domain: Box::new(Type::Base(BaseType::Int)),
                codomain: Box::new(Type::Base(BaseType::Int)),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            }
        );
        // The param.ty was filled in as Int.
        if let TypedExprNode::Lambda { params, .. } = &expr.node {
            let param = &params[0];
            assert_eq!(param.ty, Type::Base(BaseType::Int));
        } else {
            panic!("expected Lambda");
        }
    }

    #[test]
    fn test_collect_multi_same_type_with_caret_operators() {
        let solver = &mut Solver::new();
        // λ x → Apply(λ a:Int → a, Var(x)) ^+ Apply(λ b:Int → b, Var(x))
        let f = Expr::lambda(
            "a",
            Occurrence::mint(),
            Type::Base(BaseType::Int),
            Expr::var("a"),
        );
        let g = Expr::lambda(
            "b",
            Occurrence::mint(),
            Type::Base(BaseType::Int),
            Expr::var("b"),
        );
        let mut expr = Expr::lambda(
            "x",
            Occurrence::mint(),
            Type::infer(solver),
            Expr::binop(
                Expr::apply(Expr::var("x"), f),
                BinOpKind::Arithmetic(ArithmeticKind::AddRefined),
                Expr::apply(Expr::var("x"), g),
            ),
        );
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let ty = infer(&mut expr, &mut ctx).unwrap();
        // TODO: pinned on `^+`: the codomain records the sum, so it names `x` and the function
        // type takes a named binder.
        assert_eq!(
            ty.to_string(),
            "((x: Int) ⇒ {Int | __elem == x ▷ (λ a : Int → a) + x ▷ (λ b : Int → b)})"
        );
    }

    /// `λ (xs: List(Int)) → Sum(xs)` — *consuming* a List param. The Σ-typed
    /// param flows into the aggregate's `α ⤇ β` consumer, so the sum is consumed:
    /// the length-bounded index domain flows to the
    /// consumer (Σ-witness length opened), the element type `int` to the
    /// result. Sum's result is `int`.
    #[test]
    fn test_infer_list_param_consumed_by_aggregate() {
        let solver = &mut Solver::new();
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = TypedExpr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "xs".into(),
                ty: Type::infer(solver),
                user_annotation: Some(Annotation::new(
                    Type::list_of(Type::Base(BaseType::Int)),
                    Occurrence::mint(),
                )),
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(Expr::aggregate(Expr::var("xs"), AggregateKind::Sum)),
        });
        let ty = infer(&mut expr, &mut ctx).expect("consuming a List param type-checks");
        let Type::Fun { codomain, .. } = &ty else {
            panic!("expected a function type, got {ty}");
        };
        assert_eq!(
            codomain.as_ref(),
            &Type::Base(BaseType::Int),
            "Sum over a List(Int) is Int, got {codomain}"
        );
    }

    /// `λ (xs: List(Int)) → let ys: List(Int) = xs in ys` — a List-typed value
    /// (the param) ascribed at another List. `xs`'s type is the List Σ, so the
    /// ascription emits `List Σ <: List Σ` — the **Σ rule** between two sums.
    /// This is an ordinary pattern (re-binding, passing, returning a list), so
    /// that edge must be wired.
    #[test]
    fn test_infer_list_to_list_ascription() {
        let solver = &mut Solver::new();
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = TypedExpr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "xs".into(),
                ty: Type::infer(solver),
                user_annotation: Some(Annotation::new(
                    Type::list_of(Type::Base(BaseType::Int)),
                    Occurrence::mint(),
                )),
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(Expr::let_bind_annotated(
                "ys",
                Occurrence::mint(),
                Expr::var("xs"),
                Expr::var("ys"),
                Annotation::new(Type::list_of(Type::Base(BaseType::Int)), Occurrence::mint()),
            )),
        });
        infer(&mut expr, &mut ctx).expect("list-to-list ascription type-checks via the Σ rule");

        // The codomain still flows: a List(Int) is not a List(Str).
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut bad = TypedExpr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "xs".into(),
                ty: Type::infer(solver),
                user_annotation: Some(Annotation::new(
                    Type::list_of(Type::Base(BaseType::Int)),
                    Occurrence::mint(),
                )),
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(Expr::let_bind_annotated(
                "ys",
                Occurrence::mint(),
                Expr::var("xs"),
                Expr::var("ys"),
                Annotation::new(
                    Type::list_of(Type::Base(BaseType::String)),
                    Occurrence::mint(),
                ),
            )),
        });
        assert!(
            infer(&mut bad, &mut ctx).is_err(),
            "List(Int) must not ascribe at List(Str) — the codomain premise still flows"
        );
    }

    /// `λ (xs: List(Int)) → xs` — a **parameter** List annotation. The annotation
    /// bounds `xs`, and with no other demand on it the bound *is* the param type: it
    /// rides the lambda's domain and body type through the compact/coalesce
    /// round-trip with its `UIntRanges` domain inert, re-forming the identical Σ.
    #[test]
    fn test_infer_list_param_annotation_round_trips() {
        let solver = &mut Solver::new();
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = TypedExpr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "xs".into(),
                ty: Type::infer(solver),
                user_annotation: Some(Annotation::new(
                    Type::list_of(Type::Base(BaseType::Int)),
                    Occurrence::mint(),
                )),
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(Expr::var("xs")),
        });
        let ty = infer(&mut expr, &mut ctx).expect("List(Int) param annotation round-trips");
        // The lambda's domain and codomain both re-form the List Σ.
        let Type::Fun {
            domain, codomain, ..
        } = &ty
        else {
            panic!("expected a function type, got {ty}");
        };
        assert!(
            domain.sum().is_some(),
            "param domain should be the `List` Σ, got {domain}"
        );
        assert!(
            codomain.sum().is_some(),
            "body (returns xs) should be the `List` Σ, got {codomain}"
        );
    }

    /// `λ (m: Map(Int, Str)) → m` and the `Set` analog: the `Map` Σ
    /// (`Σ (𝐷: LosslessSubtypesOf(𝐾)). 𝐷 ⤇ 𝑉`) is accepted as a parameter annotation and
    /// round-trips through the compact/coalesce carrier with its witness **kind**
    /// (including the key type) and codomain preserved.
    #[test]
    fn test_infer_map_param_round_trips() {
        let solver = &mut Solver::new();
        for ann in [
            Type::map_of(Type::Base(BaseType::Int), Type::Base(BaseType::String)),
            Type::set_of(Type::Base(BaseType::Int)),
        ] {
            let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
            let mut expr = TypedExpr::new(TypedExprNode::Lambda {
                params: vec![TypedBinding {
                    parameter_mode: Default::default(),
                    occurrence: Occurrence::mint(),
                    name: "m".into(),
                    ty: Type::infer(solver),
                    user_annotation: Some(Annotation::new(ann, Occurrence::mint())),
                    transparency: BindingTransparency::Transparent,
                    site: None,
                }],
                body: Box::new(Expr::var("m")),
            });
            let ty = infer(&mut expr, &mut ctx).expect("a `Map` param round-trips");
            let Type::Fun {
                domain, codomain, ..
            } = &ty
            else {
                panic!("expected a function type, got {ty}");
            };
            // Both the param and the returned body re-form the Σ with the
            // `LosslessSubtypesOf` witness kind — carrying its key type — not a plain data
            // function and not some other kind.
            for slot in [domain.as_ref(), codomain.as_ref()] {
                // A sum is a data function carrying its binders, so the kind is read off
                // the binder the slot's own `FunKind` names.
                assert!(
                    slot.sum().is_some_and(|ws| matches!(
                        ws.first().map(|w| w.type_kind()),
                        Some(crate::ccl::ty::TypeKind::LosslessSubtypesOf(k))
                            if *k == Type::Base(BaseType::Int)
                    )),
                    "a `Map` param should stay a LosslessSubtypesOf(Int) Σ, got {slot}"
                );
            }
        }
    }

    /// `([1, 2, 3] : Collection(Int))` is rejected for the same reason its `List` twin
    /// is: `Type` is the ⊤ of the kind order, and ⊤ is still *entered by a term*. A
    /// structural top that a bare `𝐷 ⤇ 𝑉` fell into would be an upper bound of every
    /// pair of data functions — exactly the implicit join `box` exists to surface.
    #[test]
    fn test_infer_collection_node_annotation_needs_box() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let ints = vec![
            Expr::lit(Lit::int(1)),
            Expr::lit(Lit::int(2)),
            Expr::lit(Lit::int(3)),
        ];
        let mut expr = Expr::new(TypedExprNode::List(ints))
            .with_user_annotation(Type::collection_of(Type::Base(BaseType::Int)));
        infer(&mut expr, &mut ctx)
            .expect_err("a bare list literal does not enter Collection(Int); that needs `box`");
    }

    /// A `Collection(int)` **parameter** round-trips through the compact/coalesce
    /// carrier (like the `List` param), and **consuming** it (`sum`) drives the
    /// `TypeKind::Type` elimination — the opaque domain is opened, the codomain flows,
    /// so `sum` over a `Collection(int)` is `Int`.
    #[test]
    fn test_infer_collection_param_and_consume() {
        let solver = &mut Solver::new();
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut ident = TypedExpr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "xs".into(),
                ty: Type::infer(solver),
                user_annotation: Some(Annotation::new(
                    Type::collection_of(Type::Base(BaseType::Int)),
                    Occurrence::mint(),
                )),
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(Expr::var("xs")),
        });
        let ty = infer(&mut ident, &mut ctx).expect("Collection param round-trips");
        let Type::Fun {
            domain, codomain, ..
        } = &ty
        else {
            panic!("expected a function type, got {ty}");
        };
        assert!(domain.sum().is_some(), "param is the Σ: {domain}");
        assert!(codomain.sum().is_some(), "body returns the Σ: {codomain}");

        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut consume = TypedExpr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "xs".into(),
                ty: Type::infer(solver),
                user_annotation: Some(Annotation::new(
                    Type::collection_of(Type::Base(BaseType::Int)),
                    Occurrence::mint(),
                )),
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(Expr::aggregate(Expr::var("xs"), AggregateKind::Sum)),
        });
        let ty = infer(&mut consume, &mut ctx).expect("consuming a Collection type-checks");
        let Type::Fun { codomain, .. } = &ty else {
            panic!("expected a function type, got {ty}");
        };
        assert_eq!(
            codomain.as_ref(),
            &Type::Base(BaseType::Int),
            "sum(Collection(int)) : Int"
        );
    }

    /// `([1, 2, 3] : List(Int))` on a *node* annotation is **rejected**: entering a
    /// collection type is `box`, not a subtyping edge, so the concrete `0..3 ⤇ Int`
    /// does not inject into `Σ (𝐷 : UIntRanges). 𝐷 ⤇ Int`
    /// (`src/ccl/design/type-inference.md`, "Only a term builds a sum"). This pins the
    /// annotation path specifically, which is one-way (`inferred <: ann`) and reaches the
    /// witness's type kind through `emit_annotation_predicates`. A conflicting element type is
    /// rejected too, and for a different reason — the element types meet inside the body,
    /// with no sum involved.
    #[test]
    fn test_infer_list_node_annotation_needs_box() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let ints = vec![
            Expr::lit(Lit::int(1)),
            Expr::lit(Lit::int(2)),
            Expr::lit(Lit::int(3)),
        ];
        let mut expr = Expr::new(TypedExprNode::List(ints))
            .with_user_annotation(Type::list_of(Type::Base(BaseType::Int)));
        let err = infer(&mut expr, &mut ctx)
            .expect_err("a bare list literal does not enter List(Int); that needs `box`");
        assert!(
            format!("{err:?}").contains("Annotation mismatch"),
            "expected an annotation mismatch, got {err:?}"
        );

        // A `List(Str)` annotation over an int list is a conflict.
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut bad = Expr::new(TypedExprNode::List(vec![Expr::lit(Lit::int(1))]))
            .with_user_annotation(Type::list_of(Type::Base(BaseType::String)));
        assert!(
            infer(&mut bad, &mut ctx).is_err(),
            "List(Str) annotation over an int list must be rejected"
        );
    }

    #[test]
    fn test_infer_let_mismatch() {
        let solver = &mut Solver::new();
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // let x : String = 42 in x  =>  AnnotationMismatch
        let mut expr = TypedExpr::new(TypedExprNode::Let {
            binding: TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "x".into(),
                ty: Type::infer(solver),
                user_annotation: Some(Annotation::new(
                    Type::Base(BaseType::String),
                    Occurrence::mint(),
                )),
                transparency: BindingTransparency::Transparent,
                site: None,
            },
            bound_expr: Box::new(Expr::lit(Lit::int(42))),
            body: Box::new(Expr::var("x")),
        });
        assert_eq!(
            infer_bare(&mut expr, &mut ctx),
            Err(vec![InferError::AnnotationMismatch {
                annotation: Box::new(Type::Base(BaseType::String)),
                inferred: Box::new(int_lit_ty(42)),
            }])
        );
    }

    /// A `MutWrite` whose target binding is not `Mut`-typed is rejected where the write
    /// is emitted — the invariant that lets lowering emit writes uniformly and stop
    /// tracking local mutability (see src/ccl/design/mutability.md, "Mutable declarations and writes").
    #[test]
    fn mut_write_to_non_mutable_rejected() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // let x = 0 in (x := 5)  =>  MutWriteToNonMutable
        let write = Expr::mut_write("x", Occurrence::mint(), Expr::lit(Lit::int(5)));
        let write_id = write.node_id();
        let mut expr = Expr::let_bind("x", Occurrence::mint(), Expr::lit(Lit::int(0)), write);
        let errors = infer(&mut expr, &mut ctx).expect_err("an immutable write fails inference");
        assert_eq!(errors[0].node_id, write_id);
        assert_eq!(
            LocatedInferError::bare(errors),
            vec![InferError::MutWriteToNonMutable {
                name: "x".to_string(),
            }]
        );
    }

    /// A `MutWrite` to a mutable variable is accepted.
    #[test]
    fn mut_write_to_mutable_ok() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // x := 0; x := 5  =>  Ok
        let mut expr = Expr::mut_decl(
            "x",
            Occurrence::mint(),
            Type::mutable(Type::Hole, Type::Hole),
            Expr::lit(Lit::int(0)),
            Expr::expr_stmt(
                Expr::mut_write("x", Occurrence::mint(), Expr::lit(Lit::int(5))),
                Expr::var("x"),
            ),
        );
        assert!(infer_bare(&mut expr, &mut ctx).is_ok());
    }

    #[test]
    fn test_infer_apply_mismatch() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // (λ x : String → x)(42)  =>  TypeMismatch
        let mut expr = TypedExpr::new(TypedExprNode::Apply {
            function: Box::new(Expr::lambda(
                "x",
                Occurrence::mint(),
                Type::Base(BaseType::String),
                Expr::var("x"),
            )),
            argument: Box::new(Expr::lit(Lit::int(42))),
        });
        let result = infer(&mut expr, &mut ctx);
        assert!(
            result.is_err(),
            "Apply should catch type mismatch between param_ty and argument"
        );
    }

    #[test]
    fn test_lambda_scope_not_leaked_on_error() {
        // λ x : Int → unbound_var
        //
        // Inferring the body fails with UnboundVariable. The scope pushed for
        // the lambda parameter must be popped even on error; otherwise "x"
        // remains visible in `ctx` after the call returns.
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::lambda(
            "x",
            Occurrence::mint(),
            Type::Base(BaseType::Int),
            Expr::var("unbound_var"),
        );
        let result = infer_bare(&mut expr, &mut ctx);
        assert_eq!(
            result,
            Err(vec![InferError::UnboundVariable("unbound_var".into())])
        );
        // The scope stack must be empty: "x" should not be visible.
        assert_eq!(ctx.lookup(&Name::raw("x")), None);
    }

    #[test]
    fn test_let_shadowing_no_constraint() {
        let solver = &mut Solver::new();
        // λ x → let x = 42 in Apply(λ b:String → b, Var(x))
        //
        // `let x = 42` shadows the outer lambda param `x`. The scope stack
        // handles this correctly: the let-bound x (Int) shadows the lambda
        // param x. The body's Apply sees the inner x (Int), not the outer param.
        // Since `(λ b:String → b)(Int)` is a type error, inference returns
        // TypeMismatch. The outer lambda param is never constrained — but the
        // body type error surfaces first.
        let f_string = Expr::lambda(
            "b",
            Occurrence::mint(),
            Type::Base(BaseType::String),
            Expr::var("b"),
        );
        let expr = Expr::lambda(
            "x",
            Occurrence::mint(),
            Type::infer(solver),
            Expr::let_bind(
                "x",
                Occurrence::mint(),
                Expr::lit(Lit::int(42)),
                TypedExpr::new(TypedExprNode::Apply {
                    function: Box::new(f_string),
                    argument: Box::new(Expr::var("x")),
                }),
            ),
        );
        // Lowering uniquifies before inference, which binds every name once.
        let mut expr = crate::ccl::uniquify::run(expr);
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // inference catches the mismatch at the Apply site.
        let errs = infer_bare(&mut expr, &mut ctx)
            .expect_err("expected TypeMismatch Int/String under inference");
        assert!(
            errs.iter().any(|e| matches!(
                e,
                InferError::TypeMismatch { found, expected, .. }
                    if **found == Type::Base(BaseType::Int)
                        && expected.as_deref() == Some(&Type::Base(BaseType::String))
            )),
            "expected TypeMismatch Int/String, got {errs:?}"
        );
    }

    #[test]
    fn test_collect_multi_conflict() {
        let solver = &mut Solver::new();
        // λ x → Apply(λ a:Int → a, Var(x)) + Apply(λ b:String → b, Var(x))
        // `x` is the argument to both an Int-domain and a String-domain function,
        // whose results are then added.
        //
        // The rejection comes from the `+`, and names the actual problem: no
        // `Addable` instance takes an `Int` and a `String`. It arrives during
        // emission, as soon as both operand types are known — the operator states a
        // requirement about the *pair*, so it need not wait for the two to collide on
        // a shared variable at coalesce.
        //
        // The one-way `arg <: domain` rule that puts them there is what the
        // `IncompatibleBounds` tests in `tests/it/type_check.rs` cover, joining two types
        // without an operator in the way.
        let mut expr = double_apply_lambda(
            solver,
            Type::Base(BaseType::Int),
            Type::Base(BaseType::String),
        );
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let errs = infer_bare(&mut expr, &mut ctx).expect_err("expected an Int/String conflict");
        assert!(
            errs.iter().any(|e| matches!(
                e,
                InferError::NoTraitInstance { trait_, found, .. }
                    if trait_ == "Addable" && **found == Type::Base(BaseType::String)
            )),
            "expected NoTraitInstance for Addable at a String operand, got {errs:?}"
        );
    }

    // -----------------------------------------------------------------------
    // BinOp return type tests
    // -----------------------------------------------------------------------

    #[test]
    fn test_infer_binop_compare_returns_bool() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // 1 < 2  =>  Bool
        let mut expr = Expr::binop(
            Expr::lit(Lit::int(1)),
            BinOpKind::Compare(CompareKind::Less),
            Expr::lit(Lit::int(2)),
        );
        assert_eq!(infer(&mut expr, &mut ctx), Ok(Type::Base(BaseType::Bool)));
    }

    #[test]
    fn test_infer_binop_compare_returns_bool_with_caret_operators() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::binop(
            Expr::lit(Lit::int(1)),
            BinOpKind::Compare(CompareKind::LessRefined),
            Expr::lit(Lit::int(2)),
        );
        // TODO: pinned on `^<`, whose result records its operation. Restate what this test
        // checks once the refined operators land.
        assert_eq!(
            infer(&mut expr, &mut ctx).map(|t| t.to_string()),
            Ok("{Bool | __elem == (1 < 2)}".to_string())
        );
    }

    #[test]
    fn test_infer_binop_bool_logic_returns_bool() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // True and False  =>  Bool
        let mut expr = Expr::binop(
            Expr::lit(Lit::Bool(true)),
            BinOpKind::BoolLogic(LogicKind::And),
            Expr::lit(Lit::Bool(false)),
        );
        assert_eq!(infer(&mut expr, &mut ctx), Ok(Type::Base(BaseType::Bool)));
    }

    #[test]
    fn test_infer_binop_bool_logic_returns_bool_with_caret_operators() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::binop(
            Expr::lit(Lit::Bool(true)),
            BinOpKind::BoolLogic(LogicKind::AndRefined),
            Expr::lit(Lit::Bool(false)),
        );
        // TODO: pinned on `^and`, whose result records its operation. Restate what this test
        // checks once the refined operators land.
        assert_eq!(
            infer(&mut expr, &mut ctx).map(|t| t.to_string()),
            Ok("{Bool | __elem == (true and false)}".to_string())
        );
    }

    #[test]
    fn test_infer_string_add_infers_string() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // "hello" + "world"  =>  String, and the operator runs the `Addable(String, String)`
        // instance's primitive, `Concat`.
        let mut expr = Expr::binop(
            Expr::lit(Lit::String("hello".into())),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            Expr::lit(Lit::String("world".into())),
        );
        let ty = infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(ty, Type::Base(BaseType::String));
        if let TypedExprNode::BinOp { op, .. } = &expr.node {
            assert_eq!(*op, BinOpKind::Concat);
        } else {
            panic!("expected BinOp");
        }
    }

    // -----------------------------------------------------------------------
    // BinOp constraint propagation tests
    // -----------------------------------------------------------------------

    #[test]
    fn test_binop_int_add() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // Int + Int → Int, left and right constrained equal.
        let mut expr = Expr::binop(
            Expr::lit(Lit::int(1)),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            Expr::lit(Lit::int(2)),
        );
        assert_eq!(infer(&mut expr, &mut ctx), Ok(Type::Base(BaseType::Int)));
    }

    #[test]
    fn test_binop_int_add_with_caret_operators() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::binop(
            Expr::lit(Lit::int(1)),
            BinOpKind::Arithmetic(ArithmeticKind::AddRefined),
            Expr::lit(Lit::int(2)),
        );
        // TODO: pinned on `^+`, whose result records its operation. Restate what this test
        // checks once the refined operators land.
        assert_eq!(
            infer(&mut expr, &mut ctx).map(|t| t.to_string()),
            Ok("{Int | __elem == 1 + 2}".to_string())
        );
    }

    #[test]
    fn test_binop_type_mismatch() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // Int + Bool → type error; Int ⊔ Bool is inexpressible under inference.
        let mut expr = Expr::binop(
            Expr::lit(Lit::int(1)),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            Expr::lit(Lit::Bool(true)),
        );
        assert!(
            infer(&mut expr, &mut ctx).is_err(),
            "expected error for Int + Bool"
        );
    }

    #[test]
    fn test_binop_compare_bool_result() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // 1 < 2 → Bool.
        let mut expr = Expr::binop(
            Expr::lit(Lit::int(1)),
            BinOpKind::Compare(CompareKind::Less),
            Expr::lit(Lit::int(2)),
        );
        assert_eq!(infer(&mut expr, &mut ctx), Ok(Type::Base(BaseType::Bool)));
    }

    #[test]
    fn test_binop_compare_bool_result_with_caret_operators() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::binop(
            Expr::lit(Lit::int(1)),
            BinOpKind::Compare(CompareKind::LessRefined),
            Expr::lit(Lit::int(2)),
        );
        // TODO: pinned on `^<`, whose result records its operation. Restate what this test
        // checks once the refined operators land.
        assert_eq!(
            infer(&mut expr, &mut ctx).map(|t| t.to_string()),
            Ok("{Bool | __elem == (1 < 2)}".to_string())
        );
    }

    // -----------------------------------------------------------------------
    // Predicate refinement tests
    // -----------------------------------------------------------------------

    #[test]
    fn test_infer_cast_yields_refined_domain() {
        // Refinements ride the type lattice, introduced by `cast`:
        //   cast(λ x : Int → x, target = {Int | True} ⇒ Int)
        // The cast Apply arm must *construct* the refined result, so inference
        // yields `Fun(Refinement(Int, _), Int)`. The target's predicate is a
        // bare Bool over the implicit refinement binder.
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let int = || Type::Base(BaseType::Int);
        let value = Expr::lambda(
            "x",
            Occurrence::mint(),
            int(),
            Expr::var("x").with_ty(int()),
        )
        .with_ty(Type::fun(int(), int()));
        let predicate = Expr::lit(Lit::Bool(true));
        let target = crate::ccl::ccl_utils::refined_data_fun(
            int(),
            predicate,
            int(),
            crate::ccl::ty::FunKind::fresh_data(),
        );
        let mut expr = crate::ccl::ccl_utils::make_cast(value, target);
        let ty = infer(&mut expr, &mut ctx).unwrap();
        match ty {
            Type::Fun {
                domain, codomain, ..
            } => {
                assert_eq!(*codomain, Type::Base(BaseType::Int));
                match *domain {
                    Type::Refinement(inner, _) => {
                        assert_eq!(*inner, Type::Base(BaseType::Int));
                    }
                    other => panic!("expected Refinement domain, got {other:?}"),
                }
            }
            other => panic!("expected Fun, got {other:?}"),
        }
    }

    // -----------------------------------------------------------------------
    // Aggregate type inference tests
    // -----------------------------------------------------------------------

    /// `Sum` over a list of ints: `sum([1, 2, 3])` → `Int`.
    ///
    /// The input list infers as `Fun(UIntRange(3), Int)`; the constraint
    /// `input = Fun(_, Int)` together with `Sum`'s fixed output type `Int`
    /// resolves the result to `Int`.
    #[test]
    fn test_infer_aggregate_sum_int_list() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::aggregate(
            Expr::list(vec![
                Expr::lit(Lit::int(1)),
                Expr::lit(Lit::int(2)),
                Expr::lit(Lit::int(3)),
            ]),
            AggregateKind::Sum,
        );
        assert_eq!(infer(&mut expr, &mut ctx), Ok(Type::Base(BaseType::Int)));
    }

    /// `Max` over a list of ints: `max([10, 20])` → `Int`.
    ///
    /// `Max` has no fixed output type; the result equals the input element
    /// type (the codomain of the input function), which here is `Int`.
    #[test]
    fn test_infer_aggregate_max_int_list() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::aggregate(
            Expr::list(vec![Expr::lit(Lit::int(10)), Expr::lit(Lit::int(20))]),
            AggregateKind::Max,
        );
        assert_eq!(infer(&mut expr, &mut ctx), Ok(Type::Base(BaseType::Int)));
    }

    /// `Max` over a list of strings: `max(["a", "b"])` → `String`.
    ///
    /// `Max` is defined for any base type; codomain of the list is `String`.
    #[test]
    fn test_infer_aggregate_max_string_list() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::aggregate(
            Expr::list(vec![
                Expr::lit(Lit::String("a".into())),
                Expr::lit(Lit::String("b".into())),
            ]),
            AggregateKind::Max,
        );
        assert_eq!(infer(&mut expr, &mut ctx), Ok(Type::Base(BaseType::String)));
    }

    /// `Sum` over a list of strings → type error.
    ///
    /// `Sum` has a fixed output type of `Int`; the constraint approach catches
    /// the mismatch as `TypeMismatch` (String ≠ Int) rather than `Unsupported`.
    #[test]
    fn test_infer_aggregate_sum_string_unsupported() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::aggregate(
            Expr::list(vec![
                Expr::lit(Lit::String("x".into())),
                Expr::lit(Lit::String("y".into())),
            ]),
            AggregateKind::Sum,
        );
        assert!(
            infer_bare(&mut expr, &mut ctx).is_err_and(|errs| errs
                .iter()
                .any(|e| matches!(e, InferError::TypeMismatch { .. }))),
            "Sum over String should be a type error"
        );
    }

    /// `Sum` with a non-function input → `ExpectedFunction`: `Sum` expects a collection
    /// `𝛼 ⤇ Int`, and the input `42` is an `Int`.
    #[test]
    fn test_infer_aggregate_non_function_input_mismatch() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::aggregate(Expr::lit(Lit::int(42)), AggregateKind::Sum);
        // `map_constrain_err` reports a non-function where a function is expected as
        // `ExpectedFunction`.
        let errs =
            infer_bare(&mut expr, &mut ctx).expect_err("expected error for non-function input");
        assert!(
            errs.iter()
                .any(|e| matches!(e, InferError::ExpectedFunction { .. })),
            "expected ExpectedFunction, got {errs:?}"
        );
    }

    /// `Sum` wrapping a list-comprehension lambda: `sum([x for x in [1, 2]])`.
    ///
    /// The unannotated lambda's domain/codomain are inferred; its kind is stamped
    /// `Data` by the `data_fun` provenance annotation lowering puts on every
    /// comprehension (a comprehension *is* a data collection). Its type is then
    /// `0..2 ⤇ Int`, which `Sum` accepts, returning `Int`.
    #[test]
    fn test_infer_aggregate_sum_over_list_comp() {
        let solver = &mut Solver::new();
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // The list-comp CCL: λ __list_comp_var → __list_comp_var ▷ [1, 2] ▷ (λ x → x)
        let comp = list_comp_unannotated(
            solver,
            Expr::list(vec![Expr::lit(Lit::int(1)), Expr::lit(Lit::int(2))]),
            "x",
            Expr::var("x"),
        )
        .with_user_annotation(Type::data_fun(Type::Hole, Type::Hole));
        let mut expr = Expr::aggregate(comp, AggregateKind::Sum);
        assert_eq!(infer(&mut expr, &mut ctx), Ok(Type::Base(BaseType::Int)));
    }

    /// `let total = λ xs → sum(xs) in total([1, 2, 3])` — aggregate in a let-bound function.
    ///
    /// `total` is generalized, so the `Aggregate` arm meets `xs` as an unsolved variable and
    /// bounds it from above by `Sum`'s input, a collection of `Int`. The use
    /// `total([1, 2, 3])` instantiates `total` at the list's type `0..3 ⤇ Int`.
    #[test]
    fn test_infer_aggregate_input_type_inferred_from_call_site() {
        let solver = &mut Solver::new();
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // let total = λ xs → sum(xs) in total([1, 2, 3])
        let total_fn = Expr::lambda(
            "xs",
            Occurrence::mint(),
            Type::infer(solver),
            Expr::aggregate(Expr::var("xs"), AggregateKind::Sum),
        );
        let call = Expr::apply(
            Expr::list(vec![
                Expr::lit(Lit::int(1)),
                Expr::lit(Lit::int(2)),
                Expr::lit(Lit::int(3)),
            ]),
            Expr::var("total"),
        );
        let mut expr = Expr::let_bind("total", Occurrence::mint(), total_fn, call);
        assert_eq!(infer(&mut expr, &mut ctx), Ok(Type::Base(BaseType::Int)));
    }

    // -----------------------------------------------------------------------
    // Open-record (projection) inference via body usage
    // -----------------------------------------------------------------------

    /// `λ p → f(p._0) + g(p._2)` where f : Int → Int and g : Bool → Bool.
    ///
    /// Body usage constrains `p` to an open record with `Int` at index 0 and
    /// `Bool` at index 2 (via the two projection sites). The body then fails
    /// with a type error from the `BoolLogic(And)` operator (Int vs Bool).
    #[test]
    fn test_tuple_field_gap_infers_from_projections() {
        let solver = &mut Solver::new();
        let f = Expr::lambda(
            "a",
            Occurrence::mint(),
            Type::Base(BaseType::Int),
            Expr::var("a"),
        );
        let g = Expr::lambda(
            "b",
            Occurrence::mint(),
            Type::Base(BaseType::Bool),
            Expr::var("b"),
        );
        let mut expr = Expr::lambda(
            "p",
            Occurrence::mint(),
            Type::infer(solver),
            Expr::binop(
                Expr::apply(Expr::apply(Expr::var("p"), Expr::proj_index(0)), f),
                BinOpKind::BoolLogic(LogicKind::And),
                Expr::apply(Expr::apply(Expr::var("p"), Expr::proj_index(2)), g),
            ),
        );
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // Body inference constrains p, but the And of Int and Bool is a type error.
        assert!(infer_bare(&mut expr, &mut ctx).is_err_and(|errs| {
            errs.iter()
                .any(|e| matches!(e, InferError::TypeMismatch { .. }))
        }));
    }

    /// `λ p → f(p._0) and g(p._0)` where `f : Int ⇒ Bool` and `g : String ⇒ Bool`.
    ///
    /// The two projections bound `p._0` from above by `Int` and by `String`, which have no meet,
    /// so inference reports `IncompatibleBounds` on the upper bounds. Both functions return
    /// `Bool`, so the `and` accepts its operands and the conflict on `p._0` is the only error.
    #[test]
    fn test_tuple_field_conflict_returns_incompatible_bounds() {
        let solver = &mut Solver::new();
        let f = Expr::lambda(
            "a",
            Occurrence::mint(),
            Type::Base(BaseType::Int),
            Expr::binop(
                Expr::var("a"),
                BinOpKind::Compare(CompareKind::Equals),
                Expr::lit(Lit::int(0)),
            ),
        );
        let g = Expr::lambda(
            "b",
            Occurrence::mint(),
            Type::Base(BaseType::String),
            Expr::binop(
                Expr::var("b"),
                BinOpKind::Compare(CompareKind::Equals),
                Expr::lit(Lit::String("".into())),
            ),
        );
        let mut expr = Expr::lambda(
            "p",
            Occurrence::mint(),
            Type::infer(solver),
            Expr::binop(
                Expr::apply(Expr::apply(Expr::var("p"), Expr::proj_index(0)), f),
                BinOpKind::BoolLogic(LogicKind::And),
                Expr::apply(Expr::apply(Expr::var("p"), Expr::proj_index(0)), g),
            ),
        );
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let errs = infer_bare(&mut expr, &mut ctx).expect_err("no type meets Int and String");
        let [
            InferError::IncompatibleBounds {
                polarity: false,
                conflicting,
                ..
            },
        ] = errs.as_slice()
        else {
            panic!("expected one upper-bound IncompatibleBounds, got {errs:?}");
        };
        // The order of the conflicting types is not part of the result.
        let mut types: Vec<&str> = conflicting.split(" | ").collect();
        types.sort_unstable();
        assert_eq!(types, ["Int", "String"], "conflicting types: {conflicting}");
    }

    // -----------------------------------------------------------------------
    // Parameter types fixed by specialization at a use
    // -----------------------------------------------------------------------

    /// `let g = λ x → x in let f = λ t → (t.0 ▷ g, t.2 ▷ g) in (0, 1, 2) ▷ f`
    ///
    /// `g` and `f` are generalized, and nothing in their bodies fixes their parameter types.
    /// The use `(0, 1, 2) ▷ f` specializes `f` at that tuple, and each use of `g` inside it
    /// at that tuple's element. The whole expression infers as `(Int, Int)`.
    #[test]
    fn test_lambda_type_inferred_from_call_site() {
        let solver = &mut Solver::new();
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let g_lambda = Expr::lambda("x", Occurrence::mint(), Type::infer(solver), Expr::var("x"));
        let t0g = Expr::apply(
            Expr::apply(Expr::var("t"), Expr::proj_index(0)),
            Expr::var("g"),
        );
        let t2g = Expr::apply(
            Expr::apply(Expr::var("t"), Expr::proj_index(2)),
            Expr::var("g"),
        );
        let f_lambda = Expr::lambda(
            "t",
            Occurrence::mint(),
            Type::infer(solver),
            Expr::tuple(vec![t0g, t2g]),
        );
        let tuple_012 = Expr::tuple(vec![
            Expr::lit(Lit::int(0)),
            Expr::lit(Lit::int(1)),
            Expr::lit(Lit::int(2)),
        ]);
        let inner = Expr::let_bind(
            "f",
            Occurrence::mint(),
            f_lambda,
            Expr::apply(tuple_012, Expr::var("f")),
        );
        let mut expr = Expr::let_bind("g", Occurrence::mint(), g_lambda, inner);
        let ty = infer(&mut expr, &mut ctx).expect("should infer successfully");
        assert_eq!(
            ty,
            Type::Tuple(vec![Type::Base(BaseType::Int), Type::Base(BaseType::Int)])
        );
    }

    // -----------------------------------------------------------------------
    // Param annotation conflicts (caught at the use site)
    // -----------------------------------------------------------------------

    /// A parameter annotation conflicting with the body's demand is caught, and
    /// **which** error it is follows from the annotation's form.
    ///
    /// `λ [x : Int] → x(λ s : String → s)`: the body uses `x` where a `String` is
    /// expected, while the annotation says `Int`.
    ///
    /// Under the **exact** form the parameter *is* `Int` — a concrete type, not a
    /// variable — so the body's demand fails immediately at the application, naming
    /// both types. Under the **bounded** form the parameter is a variable carrying
    /// `Int` as an upper bound, so `Int` and `String` accumulate on that one
    /// variable and the conflict surfaces at coalesce as `IncompatibleBounds`.
    /// Neither is more correct; the exact form simply localizes the blame to the
    /// use, because there is no variable for the two demands to meet on.
    #[test]
    fn test_infer_param_annotation_conflict() {
        let solver = &mut Solver::new();
        let mut param_annotation = |ann: Type| {
            let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
            let inner = Expr::lambda(
                "s",
                Occurrence::mint(),
                Type::Base(BaseType::String),
                Expr::var("s"),
            );
            let mut expr = TypedExpr::new(TypedExprNode::Lambda {
                params: vec![TypedBinding {
                    parameter_mode: Default::default(),
                    occurrence: Occurrence::mint(),
                    name: "x".into(),
                    ty: Type::infer(solver),
                    user_annotation: Some(Annotation::new(ann, Occurrence::mint())),
                    transparency: BindingTransparency::Transparent,
                    site: None,
                }],
                body: Box::new(Expr::apply(Expr::var("x"), inner)),
            });
            infer_bare(&mut expr, &mut ctx).expect_err("Int and String cannot meet")
        };

        let exact = param_annotation(Type::Base(BaseType::Int));
        assert!(
            exact
                .iter()
                .any(|e| matches!(e, InferError::TypeMismatch { .. })),
            "an exact param is the concrete type, so the body's demand fails at the \
             use; got {exact:?}"
        );

        let bounded = param_annotation(Type::BoundedHole(Box::new(Type::Base(BaseType::Int))));
        assert!(
            bounded
                .iter()
                .any(|e| matches!(e, InferError::IncompatibleBounds { .. })),
            "a bounded param is a variable, so the two demands collide on it at \
             coalesce; got {bounded:?}"
        );
    }

    // -----------------------------------------------------------------------
    // AnnotationMismatch in Apply position
    // -----------------------------------------------------------------------

    /// `Apply(λ [x : annotated String] → x, 42)` — argument is Int but annotation says String.
    ///
    /// The annotation pins the param to String; the Apply then fails to constrain
    /// `Int ≤ String` and surfaces as `TypeMismatch{Apply, Int, String}`.
    #[test]
    fn test_infer_apply_annotation_mismatch() {
        let solver = &mut Solver::new();
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = TypedExpr::new(TypedExprNode::Apply {
            function: Box::new(TypedExpr::new(TypedExprNode::Lambda {
                params: vec![TypedBinding {
                    parameter_mode: Default::default(),
                    occurrence: Occurrence::mint(),
                    name: "x".into(),
                    ty: Type::infer(solver),
                    user_annotation: Some(Annotation::new(
                        Type::Base(BaseType::String),
                        Occurrence::mint(),
                    )),
                    transparency: BindingTransparency::Transparent,
                    site: None,
                }],
                body: Box::new(Expr::var("x")),
            })),
            argument: Box::new(Expr::lit(Lit::int(42))),
        });
        let errs = infer_bare(&mut expr, &mut ctx).expect_err("expected error under inference");
        assert!(
            errs.iter()
                .any(|e| matches!(e, InferError::TypeMismatch { .. })),
            "expected TypeMismatch from annotation/arg conflict, got {errs:?}"
        );
    }

    // -----------------------------------------------------------------------
    // user_annotation used as fallback when body provides no constraint
    // -----------------------------------------------------------------------

    /// `λ [x : annotated Int] → unit` — body does not reference x, so
    /// inference has nothing to constrain. The annotation must be accepted
    /// as the param type.
    #[test]
    fn test_infer_annotation_used_when_no_body_constraint() {
        let solver = &mut Solver::new();
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = TypedExpr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "x".into(),
                ty: Type::infer(solver),
                user_annotation: Some(Annotation::new(
                    Type::Base(BaseType::Int),
                    Occurrence::mint(),
                )),
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(Expr::lit(Lit::Unit)),
        });
        let ty = infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(
            ty,
            Type::Fun {
                binder: crate::ccl::FunBinder::None,
                fun_kind: crate::ccl::ty::FunKind::Compute,
                domain: Box::new(Type::Base(BaseType::Int)),
                codomain: Box::new(Type::Base(BaseType::Unit)),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            }
        );
        if let TypedExprNode::Lambda { params, .. } = &expr.node {
            let param = &params[0];
            assert_eq!(param.ty, Type::Base(BaseType::Int));
        }
    }

    // -----------------------------------------------------------------------
    // Source inference tests
    // -----------------------------------------------------------------------

    /// A registered `Expr::Source` infers to the type it was registered with.
    #[test]
    fn test_infer_source_returns_registered_type() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        ctx.register_source_type("mystream", Type::Base(BaseType::String));
        // Registration constructs the source's data function from the element type.
        let source_ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::ty::FunKind::Data(None),
            domain: Box::new(Type::DataSource("mystream".into())),
            codomain: Box::new(Type::Base(BaseType::String)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        let mut expr = Expr::new(TypedExprNode::Source("mystream".into(), Vec::new()));
        assert_eq!(infer(&mut expr, &mut ctx), Ok(source_ty));
    }

    /// An `Expr::Source` whose name was never registered produces `UnboundVariable`.
    #[test]
    fn test_infer_source_unregistered_is_unbound() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::new(TypedExprNode::Source("ghost".into(), Vec::new()));
        assert_eq!(
            infer_bare(&mut expr, &mut ctx),
            Err(vec![InferError::UnboundVariable("ghost".into())])
        );
    }

    /// A projected source is typed by the post-planning check, against the registered type:
    /// `source(pairs, 1)` of `(Int, String)` values is the `String` collection.
    fn projected_pairs(
        paths: Vec<Vec<crate::ccl::ProjKey>>,
        stamped: Type,
    ) -> (Expr, TypeInferenceContext) {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        ctx.register_source_type(
            "pairs",
            Type::Tuple(vec![
                Type::Base(BaseType::Int),
                Type::Base(BaseType::String),
            ]),
        );
        let ty = Type::data_fun(Type::DataSource("pairs".into()), stamped);
        (
            Expr::new(TypedExprNode::Source("pairs".into(), paths)).with_ty(ty),
            ctx,
        )
    }

    #[test]
    fn test_typecheck_projected_source_has_the_type_of_its_leaf() {
        let one = vec![vec![crate::ccl::ProjKey::Index(1)]];
        let (expr, ctx) = projected_pairs(one.clone(), Type::Base(BaseType::String));
        assert_eq!(
            typecheck_planned_against_std(&expr, ctx.source_types()),
            Ok(())
        );

        // A stamped type that is not the leaf's is rejected as a mismatch.
        let (expr, ctx) = projected_pairs(one, Type::Base(BaseType::Int));
        let errs = typecheck_planned_against_std(&expr, ctx.source_types())
            .expect_err("a `String` leaf is not stamped as `Int`");
        assert!(
            errs.iter()
                .any(|e| matches!(e, InferError::TypeMismatch { .. })),
            "expected a type mismatch, got {errs:?}"
        );

        // Two leaves are the tuple of their types, in the order of the paths.
        let both = vec![
            vec![crate::ccl::ProjKey::Index(0)],
            vec![crate::ccl::ProjKey::Index(1)],
        ];
        let tuple = Type::Tuple(vec![
            Type::Base(BaseType::Int),
            Type::Base(BaseType::String),
        ]);
        let (expr, ctx) = projected_pairs(both, tuple);
        assert_eq!(
            typecheck_planned_against_std(&expr, ctx.source_types()),
            Ok(())
        );
    }

    /// Paths reach nested tuples and records, and `ProjKey::Field("_0")` names position 0 of a
    /// tuple. A stamped type that is a different type from the leaf's is rejected as a mismatch,
    /// and a field the record lacks as a missing field.
    #[test]
    fn test_typecheck_projected_source_follows_nested_paths() {
        use crate::ccl::ProjKey;
        let int = || Type::Base(BaseType::Int);
        let string = || Type::Base(BaseType::String);
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // `(Int, {name: String, age: Int})`.
        ctx.register_source_type(
            "people",
            Type::Tuple(vec![
                int(),
                Type::Record(vec![("name".into(), string()), ("age".into(), int())]),
            ]),
        );
        let source = |paths: Vec<Vec<ProjKey>>, stamped: Type| {
            Expr::new(TypedExprNode::Source("people".into(), paths))
                .with_ty(Type::data_fun(Type::DataSource("people".into()), stamped))
        };
        let nested = vec![ProjKey::Index(1), ProjKey::Field("name".into())];
        let by_position = vec![ProjKey::Field("_0".into())];
        let leaves = Type::Tuple(vec![string(), int()]);
        assert_eq!(
            typecheck_planned_against_std(
                &source(vec![nested.clone(), by_position], leaves),
                ctx.source_types()
            ),
            Ok(())
        );

        let errs = typecheck_planned_against_std(&source(vec![nested], int()), ctx.source_types())
            .expect_err("a `String` leaf is not stamped as `Int`");
        assert!(
            errs.iter()
                .any(|e| matches!(e, InferError::TypeMismatch { .. })),
            "expected a type mismatch, got {errs:?}"
        );

        let missing = vec![ProjKey::Index(1), ProjKey::Field("height".into())];
        let errs = typecheck_planned_against_std(&source(vec![missing], int()), ctx.source_types())
            .expect_err("a record without the field is reported");
        assert!(
            errs.iter()
                .any(|e| matches!(e, InferError::MissingField { .. })),
            "expected MissingField, got {errs:?}"
        );
    }

    /// The paths of a projected source are non-empty, sorted and none inside another: the reader
    /// moves each leaf out of the value once. A tree that breaks this is a pass bug, which the
    /// check names where it runs with assertions on.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "non-empty, sorted, and none inside another")]
    fn test_typecheck_projected_source_with_overlapping_paths_is_a_bug() {
        use crate::ccl::ProjKey;
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        ctx.register_source_type(
            "nested",
            Type::Tuple(vec![Type::Tuple(vec![Type::Base(BaseType::Int); 2])]),
        );
        let inner = Type::Tuple(vec![Type::Base(BaseType::Int); 2]);
        let overlapping = vec![
            vec![ProjKey::Index(0)],
            vec![ProjKey::Index(0), ProjKey::Index(1)],
        ];
        let expr =
            Expr::new(TypedExprNode::Source("nested".into(), overlapping)).with_ty(Type::data_fun(
                Type::DataSource("nested".into()),
                Type::Tuple(vec![inner, Type::Base(BaseType::Int)]),
            ));
        let _ = typecheck_planned_against_std(&expr, ctx.source_types());
    }

    /// A path through a field the registered type does not carry is a missing field, and a
    /// projected source that was never registered is unbound.
    #[test]
    fn test_typecheck_projected_source_with_a_bad_path_is_rejected() {
        let (expr, ctx) = projected_pairs(
            vec![vec![crate::ccl::ProjKey::Index(5)]],
            Type::Base(BaseType::Int),
        );
        let errs = typecheck_planned_against_std(&expr, ctx.source_types())
            .expect_err("a position the source's values lack is reported");
        assert!(
            errs.iter()
                .any(|e| matches!(e, InferError::MissingField { .. })),
            "expected MissingField, got {errs:?}"
        );

        let ghost = Expr::new(TypedExprNode::Source(
            "ghost".into(),
            vec![vec![crate::ccl::ProjKey::Index(1)]],
        ))
        .with_ty(Type::data_fun(
            Type::DataSource("ghost".into()),
            Type::Base(BaseType::Int),
        ));
        assert_eq!(
            typecheck_planned_against_std(&ghost, &HashMap::new()),
            Err(vec![InferError::UnboundVariable("ghost".into())])
        );
    }

    /// Multiple distinct sources can coexist in the registry and each resolves
    /// to its own type independently.
    #[test]
    fn test_infer_multiple_sources_resolve_independently() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        ctx.register_source_type("ints", Type::Base(BaseType::Int));
        ctx.register_source_type("strs", Type::Base(BaseType::String));
        let int_ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::ty::FunKind::Data(None),
            domain: Box::new(Type::DataSource("ints".into())),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        let str_ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::ty::FunKind::Data(None),
            domain: Box::new(Type::DataSource("strs".into())),
            codomain: Box::new(Type::Base(BaseType::String)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };

        let mut e1 = Expr::new(TypedExprNode::Source("ints".into(), Vec::new()));
        let mut e2 = Expr::new(TypedExprNode::Source("strs".into(), Vec::new()));
        assert_eq!(infer(&mut e1, &mut ctx), Ok(int_ty));
        assert_eq!(infer(&mut e2, &mut ctx), Ok(str_ty));
    }

    // -----------------------------------------------------------------------
    // UnaryOp type rule tests
    // -----------------------------------------------------------------------

    #[test]
    fn test_unary_neg_int() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        use crate::ccl::UnaryOpKind;
        let mut expr = Expr::unary(UnaryOpKind::Neg, Expr::lit(Lit::int(5)));
        assert_eq!(infer(&mut expr, &mut ctx), Ok(Type::Base(BaseType::Int)));
    }

    #[test]
    fn test_unary_not_bool() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        use crate::ccl::UnaryOpKind;
        let mut expr = Expr::unary(UnaryOpKind::Not, Expr::lit(Lit::Bool(true)));
        assert_eq!(infer(&mut expr, &mut ctx), Ok(Type::Base(BaseType::Bool)));
    }

    #[test]
    fn test_unary_not_bool_with_caret_operators() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        use crate::ccl::UnaryOpKind;
        let mut expr = Expr::unary(UnaryOpKind::NotRefined, Expr::lit(Lit::Bool(true)));
        // TODO: pinned on `^not`, whose result records its operation. Restate what this test
        // checks once the refined operators land.
        assert_eq!(
            infer(&mut expr, &mut ctx).map(|t| t.to_string()),
            Ok("{Bool | __elem == (not true)}".to_string())
        );
    }

    #[test]
    fn test_unary_neg_wrong_type() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        use crate::ccl::UnaryOpKind;
        // `-true`: negation states `Negatable`, so the rejection names the trait and
        // the type it will not accept rather than reporting a mismatch against a
        // hardcoded `Int` domain.
        let mut expr = Expr::unary(UnaryOpKind::Neg, Expr::lit(Lit::Bool(true)));
        let errs = infer_bare(&mut expr, &mut ctx).expect_err("Bool is not negatable");
        assert!(
            errs.iter().any(|e| matches!(
                e,
                InferError::NoTraitInstance { trait_, position, found, .. }
                    if trait_ == "Negatable"
                        && *position == 0
                        && **found == Type::Base(BaseType::Bool)
            )),
            "expected NoTraitInstance for Negatable at a Bool operand, got {errs:?}"
        );
    }

    // -----------------------------------------------------------------------
    // Record inference tests
    // -----------------------------------------------------------------------

    /// A record literal `{x: 1, y: "hi"}` infers field-wise, each field keeping its
    /// value's own type — so the literals' singletons, not their bases.
    #[test]
    fn test_infer_record_literal() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::new(TypedExprNode::Record(vec![
            RecordEntry::new("x", Occurrence::mint(), Expr::lit(Lit::int(1))),
            RecordEntry::new("y", Occurrence::mint(), Expr::lit(Lit::String("hi".into()))),
        ]));
        let ty = infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(
            ty,
            Type::Record(vec![
                ("x".into(), int_lit_ty(1)),
                ("y".into(), str_lit_ty("hi"))
            ])
        );
    }

    /// An empty product is `Unit`, whichever syntax built it. The solver cannot
    /// distinguish an empty `Record` from an empty `Tuple` at coalesce time
    /// (both compact to a `CompactType` with an empty field map) — and does not
    /// have to, because they are the same type: `Tuple([])` and `Record([])` are
    /// not valid types (`docs/chl-spec.md`, "6.6 The empty product is unit").
    #[test]
    fn test_infer_record_empty() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::new(TypedExprNode::Record(vec![]));
        let ty = infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(ty, Type::Base(BaseType::Unit));
    }

    /// The empty *tuple* term reaches the same type by the same route. That the
    /// two spellings agree is what lets `()` past the post-inference
    /// consistency wall: the wall compares a node's recorded type against one
    /// rebuilt from its children, so a `Record([])`/`Tuple([])` split here
    /// would reject the node with the self-contradictory
    /// "expected (), found ()".
    #[test]
    fn test_infer_tuple_empty_is_unit() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::new(TypedExprNode::Tuple(vec![]));
        let ty = infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(ty, Type::Base(BaseType::Unit));
    }

    // -----------------------------------------------------------------------
    // Case inference tests
    // -----------------------------------------------------------------------

    /// A `Case` arm that uses a `Let` binding in its body: variable `x` is
    /// bound via `Let` and used in arithmetic — the arm result is `Int`.
    #[test]
    fn test_infer_case_let_binding_in_arm() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // { true → let x = 42 in x + 1 }
        let mut expr = Expr::new(TypedExprNode::Case {
            scrutinee: None,
            branches: vec![Branch {
                pattern: None,
                guard: Expr::lit(Lit::Bool(true)),
                body: Expr::let_bind(
                    "x",
                    Occurrence::mint(),
                    Expr::lit(Lit::int(42)),
                    Expr::binop(
                        Expr::var("x"),
                        BinOpKind::Arithmetic(ArithmeticKind::Add),
                        Expr::lit(Lit::int(1)),
                    ),
                ),
            }],
            refuted: Default::default(),
        });
        let ty = infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(ty, Type::Base(BaseType::Int));
    }

    #[test]
    fn test_infer_case_let_binding_in_arm_with_caret_operators() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // { true → let x = 42 in x ^+ 1 }
        let mut expr = Expr::new(TypedExprNode::Case {
            scrutinee: None,
            branches: vec![Branch {
                pattern: None,
                guard: Expr::lit(Lit::Bool(true)),
                body: Expr::let_bind(
                    "x",
                    Occurrence::mint(),
                    Expr::lit(Lit::int(42)),
                    Expr::binop(
                        Expr::var("x"),
                        BinOpKind::Arithmetic(ArithmeticKind::AddRefined),
                        Expr::lit(Lit::int(1)),
                    ),
                ),
            }],
            refuted: Default::default(),
        });
        let ty = infer(&mut expr, &mut ctx).unwrap();
        // TODO: pinned on `^+`: the arm's type records the sum, with `x` discharged to its
        // definiens.
        assert_eq!(ty.to_string(), "{Int | __elem == 42 + 1}");
    }

    /// A `Case`'s type is the join of its branch types: branches `1` and `2` join to `Int`.
    #[test]
    fn test_infer_case_branches_unified() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // { true → 1; true → 2 }
        let mut expr = Expr::new(TypedExprNode::Case {
            scrutinee: None,
            branches: vec![
                Branch {
                    pattern: None,
                    guard: Expr::lit(Lit::Bool(true)),
                    body: Expr::lit(Lit::int(1)),
                },
                Branch {
                    pattern: None,
                    guard: Expr::lit(Lit::Bool(true)),
                    body: Expr::lit(Lit::int(2)),
                },
            ],
            refuted: Default::default(),
        });
        let ty = infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(ty, Type::Base(BaseType::Int));
    }

    /// An empty `Case` (no branches) is a malformed AST; inference returns [`InferError::EmptyCase`].
    #[test]
    fn test_infer_case_no_branches() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::new(TypedExprNode::Case {
            scrutinee: None,
            branches: vec![],
            refuted: Default::default(),
        });
        assert!(matches!(
            infer_bare(&mut expr, &mut ctx),
            Err(ref errs) if errs.iter().any(|e| matches!(e, InferError::EmptyCase { .. }))
        ));
    }

    // -----------------------------------------------------------------------
    // check_fully_typed unit tests
    // -----------------------------------------------------------------------

    /// A literal with a concrete type passes the fully-typed check.
    #[test]
    fn test_check_fully_typed_ok_literal() {
        let expr = Expr::lit(Lit::int(42)).with_ty(Type::Base(BaseType::Int));
        assert_eq!(check_fully_typed(&expr), Ok(()));
    }

    /// A nested expression where every node has a concrete type passes.
    ///
    /// `Apply(λ x : Int → x, 42)` — all three nodes are given concrete types
    /// directly, simulating a fully-resolved tree.
    #[test]
    fn test_check_fully_typed_ok_nested() {
        let lambda = Expr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "x".into(),
                ty: Type::Base(BaseType::Int),
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(Expr::lit(Lit::int(0)).with_ty(Type::Base(BaseType::Int))),
        })
        .with_ty(Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::ty::FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        });
        let expr = Expr::new(TypedExprNode::Apply {
            function: Box::new(lambda),
            argument: Box::new(Expr::lit(Lit::int(42)).with_ty(Type::Base(BaseType::Int))),
        })
        .with_ty(Type::Base(BaseType::Int));
        assert_eq!(check_fully_typed(&expr), Ok(()));
    }

    /// A `Type::BoundedHole` surviving inference fails with `UnresolvedBoundedHole`.
    ///
    /// A backstop, like `UnresolvedHole`: `normalize_annotation` erases every
    /// `BoundedHole` it is handed, and a bounded annotation that somehow reaches the
    /// solver un-normalized is rejected earlier (nothing can be constrained against
    /// a `BoundedHole`, so it surfaces as an `AnnotationMismatch`). This pins the check
    /// itself, which the pipeline therefore cannot reach.
    #[test]
    fn test_check_fully_typed_bounded_hole_survivor() {
        let expr =
            Expr::lit(Lit::int(1)).with_ty(Type::BoundedHole(Box::new(Type::Base(BaseType::Int))));
        assert_eq!(
            check_fully_typed(&expr),
            Err(vec![InferError::UnresolvedBoundedHole { at: "1".into() }])
        );
    }

    /// A `Poly` or `BoundedHole` survivor is reported once; the walk does not descend
    /// into its body or bound, so a `Hole` there is not reported a second time.
    #[test]
    fn test_check_fully_typed_survivor_children_not_reported() {
        let poly = Type::Poly(Rc::new(crate::ccl::ty::PolyType {
            params: vec![],
            requires: vec![],
            body: Type::Hole,
        }));
        let expr = Expr::lit(Lit::int(1)).with_ty(Type::tuple(vec![
            Type::BoundedHole(Box::new(Type::Hole)),
            poly,
        ]));
        assert_eq!(
            check_fully_typed(&expr),
            Err(vec![
                InferError::UnresolvedBoundedHole { at: "1".into() },
                InferError::Unsupported(
                    "polymorphic type `forall () _` survived inference at `1`".into()
                ),
            ])
        );
    }

    /// A `Type::Hole` on the root node fails with `UnresolvedHole`.
    ///
    /// The context string is the symbolic representation of the offending expression,
    /// which for a literal `1` is just `"1"`.
    #[test]
    fn test_check_fully_typed_hole_on_root() {
        // TypedExpr::new sets ty: Type::Hole — don't call with_ty.
        let expr = Expr::lit(Lit::int(1));
        assert_eq!(
            check_fully_typed(&expr),
            Err(vec![InferError::UnresolvedHole { at: "1".into() }])
        );
    }

    /// A `Type::Hole` buried in a child node is caught by the depth-first walk.
    ///
    /// The context names the offending child (`"42"`), not the outer Apply node.
    #[test]
    fn test_check_fully_typed_hole_in_child() {
        // The Apply node itself has a concrete type, but the argument still has Hole.
        let arg = Expr::lit(Lit::int(42)); // ty: Hole
        let func = Expr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "x".into(),
                ty: Type::Hole,
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(Expr::lit(Lit::int(0)).with_ty(Type::Base(BaseType::Int))),
        })
        .with_ty(Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::ty::FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        });
        let expr = Expr::new(TypedExprNode::Apply {
            function: Box::new(func),
            argument: Box::new(arg),
        })
        .with_ty(Type::Base(BaseType::Int));
        assert_eq!(
            check_fully_typed(&expr),
            Err(vec![
                InferError::UnresolvedHole { at: "x".into() },
                InferError::UnresolvedHole { at: "42".into() }
            ])
        );
    }

    /// A [`Type::Undetermined`] on the root node fails with `UnresolvedInfer`.
    ///
    /// The context string is the symbolic representation of the offending expression
    /// (`"1"`), and the id is the one the type carries.
    #[test]
    fn test_check_fully_typed_infer_on_root() {
        let id = crate::ccl::infer_var::next_infer_var_id();
        let expr = Expr::lit(Lit::int(1)).with_ty(Type::Undetermined(id));
        assert_eq!(
            check_fully_typed(&expr),
            Err(vec![InferError::UnresolvedInfer { id, at: "1".into() }])
        );
    }

    /// A [`Type::Undetermined`] inside a lambda parameter binding is caught.
    ///
    /// The context string is the parameter name (`"x"`), not the whole lambda,
    /// because `check_fully_typed` passes `|| param.name.clone()` for param checks.
    #[test]
    fn test_check_fully_typed_infer_in_lambda_param() {
        let id = crate::ccl::infer_var::next_infer_var_id();
        // The lambda's own type is concrete, but the param's is undetermined.
        let expr = Expr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "x".into(),
                ty: Type::Undetermined(id),
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(Expr::lit(Lit::int(0)).with_ty(Type::Base(BaseType::Int))),
        })
        .with_ty(Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::ty::FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        });
        assert_eq!(
            check_fully_typed(&expr),
            Err(vec![InferError::UnresolvedInfer { id, at: "x".into() }])
        );
    }

    /// A `Type::Hole` nested inside a `Fun` type (not just at a node boundary)
    /// is caught by the recursive `collect_type_errors` walk.
    ///
    /// The context string is the symbolic form of the node whose type is malformed (`"1"`).
    #[test]
    fn test_check_fully_typed_hole_inside_fun_type() {
        // The node type is Fun(Hole, Int) — the Hole is inside the compound type.
        let expr = Expr::lit(Lit::int(1)).with_ty(Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::ty::FunKind::Compute,
            domain: Box::new(Type::Hole),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        });
        assert_eq!(
            check_fully_typed(&expr),
            Err(vec![InferError::UnresolvedHole { at: "1".into() }])
        );
    }

    // -----------------------------------------------------------------------
    // Proj inference tests
    // -----------------------------------------------------------------------

    /// `Proj(Index(2))` applied to a 3-tuple infers the third element type.
    #[test]
    fn test_infer_proj_index_2_on_3_tuple() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // Apply((1, "hello", true), .2)  =>  Bool
        let mut expr = Expr::apply(
            Expr::new(TypedExprNode::Tuple(vec![
                Expr::lit(Lit::int(1)),
                Expr::lit(Lit::String("hello".into())),
                Expr::lit(Lit::Bool(true)),
            ])),
            Expr::proj_index(2),
        );
        let ty = infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(ty, bool_lit_ty(true));
    }

    /// `Proj(Field("x"))` applied to a record infers the field type.
    #[test]
    fn test_infer_proj_field_on_record() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // Apply({x: 42, y: "hi"}, .x)  =>  42 — projection selects the field's type
        // whole, singleton included.
        let mut expr = Expr::apply(
            Expr::new(TypedExprNode::Record(vec![
                RecordEntry::new("x", Occurrence::mint(), Expr::lit(Lit::int(42))),
                RecordEntry::new("y", Occurrence::mint(), Expr::lit(Lit::String("hi".into()))),
            ])),
            Expr::proj_field("x"),
        );
        let ty = infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(ty, int_lit_ty(42));
    }

    // -----------------------------------------------------------------------
    // typecheck tests
    // -----------------------------------------------------------------------

    /// A valid fully-inferred expression passes `typecheck` without errors.
    #[test]
    fn test_typecheck_valid_arithmetic() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::binop(
            Expr::lit(Lit::int(1)),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            Expr::lit(Lit::int(2)),
        );
        infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(typecheck_against_std(&expr), Ok(()));
    }

    /// A valid boolean logic expression passes `typecheck`.
    #[test]
    fn test_typecheck_valid_bool_logic() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::binop(
            Expr::lit(Lit::Bool(true)),
            BinOpKind::BoolLogic(LogicKind::And),
            Expr::lit(Lit::Bool(false)),
        );
        infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(typecheck_against_std(&expr), Ok(()));
    }

    /// A valid comparison expression passes `typecheck`.
    #[test]
    fn test_typecheck_valid_compare() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::binop(
            Expr::lit(Lit::int(1)),
            BinOpKind::Compare(CompareKind::Less),
            Expr::lit(Lit::int(2)),
        );
        infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(typecheck_against_std(&expr), Ok(()));
    }

    /// A valid `not` expression passes `typecheck`.
    #[test]
    fn test_typecheck_valid_unary_not() {
        use crate::ccl::UnaryOpKind;
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::unary(UnaryOpKind::Not, Expr::lit(Lit::Bool(true)));
        infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(typecheck_against_std(&expr), Ok(()));
    }

    /// A valid negation expression passes `typecheck`.
    #[test]
    fn test_typecheck_valid_unary_neg() {
        use crate::ccl::UnaryOpKind;
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::unary(UnaryOpKind::Neg, Expr::lit(Lit::int(5)));
        infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(typecheck_against_std(&expr), Ok(()));
    }

    /// A homogeneous list passes `typecheck`.
    #[test]
    fn test_typecheck_valid_list() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::list(vec![
            Expr::lit(Lit::int(1)),
            Expr::lit(Lit::int(2)),
            Expr::lit(Lit::int(3)),
        ]);
        infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(typecheck_against_std(&expr), Ok(()));
    }

    /// A function application with matching types passes `typecheck`.
    #[test]
    fn test_typecheck_valid_apply() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::apply(
            Expr::lit(Lit::int(42)),
            Expr::lambda(
                "x",
                Occurrence::mint(),
                Type::Base(BaseType::Int),
                Expr::var("x"),
            ),
        );
        infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(typecheck_against_std(&expr), Ok(()));
    }

    /// Corrupting a `BinOp::BoolLogic` operand type to `Int` is caught by `typecheck`.
    ///
    /// After inference `true and false` is correctly typed; forcibly setting one
    /// operand's type to `Int` creates a node whose types are inconsistent.
    /// A rule that reports by **returning** `Err` rather than accumulating into the
    /// context must still surface. `check` runs most rules through `require_sub`,
    /// which records and keeps walking, but a few — `emit_case`'s `EmptyCase`,
    /// `emit_node`'s `UnboundVariable` — can only propagate. A driver that drops that
    /// return value loses those rules' reports.
    #[test]
    fn typecheck_surfaces_a_propagated_error() {
        let empty_case =
            Expr::match_expr(Expr::lit(Lit::int(1)), Vec::new()).with_ty(Type::Base(BaseType::Int));
        let errs = crate::ccl::infer::check_against_std(&empty_case)
            .expect_err("an empty Case must be reported, not silently accepted");
        assert!(
            errs.iter()
                .any(|e| matches!(e.error, InferError::EmptyCase { .. })),
            "expected EmptyCase, got {errs:?}"
        );
    }

    /// Corrupting a `BoolLogic` operand type away from `Bool` is caught by `typecheck`.
    #[test]
    fn test_typecheck_bool_logic_wrong_operand_type() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::binop(
            Expr::lit(Lit::Bool(true)),
            BinOpKind::BoolLogic(LogicKind::And),
            Expr::lit(Lit::Bool(false)),
        );
        infer(&mut expr, &mut ctx).unwrap();
        // Corrupt the left operand's type.
        if let TypedExprNode::BinOp { left, .. } = &mut expr.node {
            left.ty = Type::Base(BaseType::Int);
        }
        let result = typecheck_against_std(&expr);
        assert!(result.is_err(), "expected typecheck to report an error");
        let errs = result.unwrap_err();
        assert!(
            errs.iter()
                .any(|e| matches!(e, InferError::TypeMismatch { .. }))
        );
    }

    /// Corrupting a `Compare` result type away from `Bool` is caught by `typecheck`.
    #[test]
    fn test_typecheck_compare_wrong_result_type() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::binop(
            Expr::lit(Lit::int(1)),
            BinOpKind::Compare(CompareKind::Less),
            Expr::lit(Lit::int(2)),
        );
        infer(&mut expr, &mut ctx).unwrap();
        // Corrupt the node type to Int instead of Bool.
        expr.ty = Type::Base(BaseType::Int);
        let result = typecheck_against_std(&expr);
        assert!(result.is_err());
        let errs = result.unwrap_err();
        assert!(
            errs.iter()
                .any(|e| matches!(e, InferError::TypeMismatch { .. }))
        );
    }

    /// Corrupting the `Not` operand to a non-Bool type is caught by `typecheck`.
    #[test]
    fn test_typecheck_unary_not_wrong_operand_type() {
        use crate::ccl::UnaryOpKind;
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::unary(UnaryOpKind::Not, Expr::lit(Lit::Bool(true)));
        infer(&mut expr, &mut ctx).unwrap();
        if let TypedExprNode::UnaryOp(_, inner, _) = &mut expr.node {
            inner.ty = Type::Base(BaseType::Int);
        }
        let result = typecheck_against_std(&expr);
        assert!(result.is_err());
        assert!(
            result
                .unwrap_err()
                .iter()
                .any(|e| matches!(e, InferError::TypeMismatch { .. }))
        );
    }

    /// A heterogeneous list — where element types differ — is caught by `typecheck`.
    ///
    /// Inference silently drops errors for elements after the first, so
    /// `[1, "hello"]` passes `infer` but `typecheck` detects the mismatch.
    #[test]
    fn test_typecheck_list_heterogeneous() {
        // Build a list whose elements have different concrete types by
        // constructing the node directly with pre-typed children.
        let int_elem = Expr::lit(Lit::int(1)).with_ty(Type::Base(BaseType::Int));
        let str_elem = Expr::lit(Lit::String("hello".into())).with_ty(Type::Base(BaseType::String));
        let list_ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::ty::FunKind::Compute,
            domain: Box::new(Type::UIntRange(2)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        let expr = Expr::new(TypedExprNode::List(vec![int_elem, str_elem])).with_ty(list_ty);
        let result = typecheck_against_std(&expr);
        assert!(
            result.is_err(),
            "expected typecheck to catch heterogeneous list"
        );
        let errs = result.unwrap_err();
        assert!(
            errs.iter()
                .any(|e| matches!(e, InferError::TypeMismatch { .. }))
        );
    }

    /// A function application where the argument type does not match the
    /// function domain is caught by `typecheck`.
    #[test]
    fn test_typecheck_apply_argument_domain_mismatch() {
        // Construct Apply((λ x : String → x) : Fun(String, String), 42 : Int)
        // with the Apply node given type String.  The argument is Int but the
        // domain is String — typecheck must detect this.
        let lambda = Expr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "x".into(),
                ty: Type::Base(BaseType::String),
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(Expr::var("x").with_ty(Type::Base(BaseType::String))),
        })
        .with_ty(Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::ty::FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::String)),
            codomain: Box::new(Type::Base(BaseType::String)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        });
        let expr = Expr::new(TypedExprNode::Apply {
            function: Box::new(lambda),
            argument: Box::new(Expr::lit(Lit::int(42)).with_ty(Type::Base(BaseType::Int))),
        })
        .with_ty(Type::Base(BaseType::String));
        let result = typecheck_against_std(&expr);
        assert!(
            result.is_err(),
            "expected typecheck to catch domain mismatch"
        );
        let errs = result.unwrap_err();
        assert!(
            errs.iter()
                .any(|e| matches!(e, InferError::TypeMismatch { .. }))
        );
    }

    /// A valid lambda and application combination passes `typecheck` end-to-end.
    #[test]
    fn test_typecheck_lambda_and_apply_valid() {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        let mut expr = Expr::apply(
            Expr::lit(Lit::String("hello".into())),
            Expr::lambda(
                "s",
                Occurrence::mint(),
                Type::Base(BaseType::String),
                Expr::var("s"),
            ),
        );
        infer(&mut expr, &mut ctx).unwrap();
        assert_eq!(typecheck_against_std(&expr), Ok(()));
    }

    /// A lambda that applies two different projections to the same parameter infers an open
    /// tuple domain `(Int, ?b, ..)`: projections fix no width, and nothing applies the lambda.
    #[test]
    fn test_infer_lambda_two_proj_on_same_param() {
        let solver = &mut Solver::new();
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // λ p → ((p ► .0) + 0, p ► .1)
        // p ► .0 feeds into Int addition → p.0 : Int
        // p ► .1 is unconstrained
        // Expected domain: (Int, ?b, ..) — projections fix no width, and nothing
        // applies the lambda, so the domain stays open.
        let body = Expr::new(TypedExprNode::Tuple(vec![
            Expr::new(TypedExprNode::BinOp {
                op: BinOpKind::Arithmetic(ArithmeticKind::Add),
                left: Box::new(Expr::apply(Expr::var("p"), Expr::proj_index(0))),
                right: Box::new(Expr::lit(Lit::int(0))),
                obligation: Default::default(),
            }),
            Expr::apply(Expr::var("p"), Expr::proj_index(1)),
        ]));
        let mut expr = Expr::lambda("p", Occurrence::mint(), Type::infer(solver), body);
        let ty = infer(&mut expr, &mut ctx).unwrap();
        if let Type::Fun { domain, .. } = ty {
            match *domain {
                Type::OpenTuple(ref elts) if elts.len() == 2 => {
                    assert_eq!(
                        elts[0],
                        Type::Base(BaseType::Int),
                        "expected p[0] : Int, got {}",
                        elts[0]
                    );
                    // elts[1] remains as an unconstrained infer variable
                }
                ref other => panic!("expected an open 2-position domain for p, got {other}"),
            }
        } else {
            panic!("expected Fun type for lambda");
        }
    }

    /// **A mismatch whose two sides render identically still says where they differ.**
    ///
    /// A sum prints its witness as `σ` whatever binder it names, so two sums built by
    /// different derivations render identically while comparing unequal — the α-invariance
    /// cost that naming the binder buys, recorded in
    /// `src/ccl/design/type-inference.md`, "Consuming a sum: pinning the consumer's kind". A mismatch
    /// between them reads as "expected 𝑇, found 𝑇": a message that states the two agree
    /// while reporting that they do not, which sends a reader looking anywhere but at the
    /// binder.
    #[test]
    fn a_mismatch_that_renders_identically_says_where_it_differs() {
        use crate::ccl::infer_var::fresh_witness_binder_id;
        use crate::ccl::ty::{Type, TypeKind, Witness};

        let sum = || {
            let binder = fresh_witness_binder_id();
            let w = Witness::bound_to(binder, TypeKind::Enumerated(vec![Type::UIntRange(2)]));
            let occurrence = Type::WitnessRef(*w.id());
            Type::sum_binding(w, Type::data_fun(occurrence, Type::Base(BaseType::Int)))
        };
        let (a, b) = (sum(), sum());
        assert_eq!(
            chl_type(&a),
            chl_type(&b),
            "the premise: these must render identically"
        );
        assert_ne!(a, b, "the premise: these must actually differ");

        let rendered = format!(
            "{:?}",
            InferError::TypeMismatch {
                ctx: "type of x".to_string(),
                found: Box::new(a),
                expected: Some(Box::new(b)),
            }
        );
        assert!(
            rendered.contains("render identically"),
            "no hint that the rendering is lossy: {rendered}"
        );
        assert!(
            rendered.contains("First structural difference"),
            "no structural excerpt: {rendered}"
        );
        assert!(
            rendered.contains("σ@"),
            "the excerpt does not show what differs: {rendered}"
        );
    }

    /// The index hint fires for a present-key domain and stays silent otherwise.
    ///
    /// The silent half is the one that bites: every literal's type is a singleton
    /// refinement, so a test for "carries a refinement" reports the literal's own type as
    /// a collection's domain and advises a checked lookup on a mismatch that is not a
    /// lookup at all.
    #[test]
    fn index_hint_names_only_a_present_key_domain() {
        // `{Int | __elem ▷ (m ▷ collection_contains)}` — what `present_key_domain` builds.
        let morphism = Expr::apply(
            Expr::var("m"),
            Expr::builtin(crate::ccl::Builtin::CollectionContains),
        );
        let key_domain = Type::refined_one(
            Type::Base(BaseType::Int),
            crate::ccl::ty::Refinement::born(Rc::new(Expr::apply(
                Expr::var(Name::elem()),
                morphism,
            ))),
        );
        let hint =
            undischarged_index_hint(&key_domain, &Type::Base(BaseType::Int), &Default::default())
                .expect("a bare index against a present-key domain is an undischarged lookup");
        assert!(
            hint.contains("Write `c[k]` to get `some(v)` or `none`"),
            "the hint names the checked form: {hint}"
        );

        // A literal on one side of an ordinary mismatch is not a lookup.
        assert_eq!(
            undischarged_index_hint(
                &int_lit_ty(7),
                &Type::Base(BaseType::String),
                &Default::default()
            ),
            None
        );
        assert_eq!(
            undischarged_index_hint(
                &str_lit_ty("nope"),
                &Type::Base(BaseType::Int),
                &Default::default()
            ),
            None
        );
    }

    /// A predicate holding a `defer` is source form until planning lifts it: the check
    /// between channelize and planning takes it, and the check of planning's output reports
    /// the feed place it binds.
    #[test]
    fn a_defer_in_a_predicate_is_an_error_only_after_planning() {
        let feed = Type::feed(Type::UIntRange(3), Type::Base(BaseType::Int));
        let defer = Expr::new(TypedExprNode::Defer).with_ty(feed);
        let truth = Expr::lit(Lit::Bool(true)).with_ty(Type::Base(BaseType::Bool));
        let predicate = Expr::let_bind("d", Occurrence::mint(), defer, truth)
            .with_ty(Type::Base(BaseType::Bool));
        let refined = Type::refined_one(
            Type::UIntRange(3),
            crate::ccl::ty::Refinement::born(Rc::new(predicate)),
        );
        let tree = Expr::lambda(
            "x",
            Occurrence::mint(),
            refined,
            Expr::lit(Lit::int(1)).with_ty(int_lit_ty(1)),
        );
        typecheck_against_std(&tree)
            .expect("before planning, a predicate holding a `defer` is source form");
        let errs = typecheck_planned_against_std(&tree, &HashMap::new())
            .expect_err("a feed place in a predicate passed");
        assert!(
            errs.iter()
                .any(|e| format!("{e:?}").contains("feed place type survived channelize")),
            "{errs:?}"
        );
    }

    /// The check of planning's output holds a `let` whose body type reads its binder to the
    /// body's type closed over the definition.
    #[test]
    fn a_planned_let_reading_its_binder_is_checked_against_its_body() {
        let int = Type::Base(BaseType::Int);
        let elem = Expr::var(Name::elem()).with_ty(int.clone());
        let y = Expr::var("y").with_ty(int.clone());
        let at_y = Expr::binop(elem, BinOpKind::Compare(CompareKind::Equals), y)
            .with_ty(Type::Base(BaseType::Bool));
        let body_ty =
            Type::refined_one(int.clone(), crate::ccl::ty::Refinement::born(Rc::new(at_y)));
        let body = Expr::lit(Lit::int(1)).with_ty(body_ty);
        let bound = Expr::lit(Lit::int(1)).with_ty(int_lit_ty(1));
        let tree = Expr::let_bind("y", Occurrence::mint(), bound, body)
            .with_ty(Type::Base(BaseType::String));
        let errs = typecheck_planned_against_std(&tree, &HashMap::new());
        assert!(
            errs.is_err(),
            "a `let` typed `String` over an `Int` body passed the check"
        );
    }

    /// The check of planning's output compares a dependent result's refinements, not only its
    /// base: `let y = 1 in (1 : {Int | __elem == y})` closes to `{Int | __elem == 1}`, so a
    /// recorded `{Int | __elem == 2}` is rejected.
    #[test]
    fn a_planned_let_recording_another_refinement_is_rejected() {
        let int = Type::Base(BaseType::Int);
        let equals = |right: Expr| {
            let elem = Expr::var(Name::elem()).with_ty(int.clone());
            let predicate = Expr::binop(elem, BinOpKind::Compare(CompareKind::Equals), right)
                .with_ty(Type::Base(BaseType::Bool));
            Type::refined_one(
                int.clone(),
                crate::ccl::ty::Refinement::born(Rc::new(predicate)),
            )
        };
        let body = Expr::lit(Lit::int(1)).with_ty(equals(Expr::var("y").with_ty(int.clone())));
        let bound = Expr::lit(Lit::int(1)).with_ty(int_lit_ty(1));
        let let_bound = |recorded: Type| {
            Expr::let_bind("y", Occurrence::mint(), bound.duplicate(), body.duplicate())
                .with_ty(recorded)
        };
        let check = |tree: &Expr| typecheck_planned_against_std(tree, &HashMap::new());
        let one = Expr::lit(Lit::int(1)).with_ty(int_lit_ty(1));
        let two = Expr::lit(Lit::int(2)).with_ty(int_lit_ty(2));
        check(&let_bound(equals(one))).expect("the closed body type is the recorded one");
        assert!(
            check(&let_bound(equals(two))).is_err(),
            "a `let` recording `{{Int | __elem == 2}}` over a body closing to \
             `{{Int | __elem == 1}}` passed the check"
        );
    }
    #[test]
    fn identical_type_hint_keeps_expected_and_found_sides() {
        use crate::ccl::infer_var::fresh_witness_binder_id;
        use crate::ccl::ty::{TypeKind, Witness};
        let sum = || {
            let witness = Witness::bound_to(
                fresh_witness_binder_id(),
                TypeKind::Enumerated(vec![Type::UIntRange(2)]),
            );
            let marker = format!("{:?}", witness.id());
            let occurrence = Type::WitnessRef(*witness.id());
            (
                Type::sum_binding(
                    witness,
                    Type::data_fun(occurrence, Type::Base(BaseType::Int)),
                ),
                marker,
            )
        };
        let ((found, found_marker), (expected, expected_marker)) = (sum(), sum());
        let rendered = format!(
            "{:?}",
            InferError::TypeMismatch {
                ctx: "this call".into(),
                found: Box::new(found),
                expected: Some(Box::new(expected)),
            }
        );
        let expected_line = rendered
            .lines()
            .find(|line| line.trim_start().starts_with("expected:"))
            .unwrap_or_else(|| panic!("missing expected excerpt: {rendered}"));
        let found_line = rendered
            .lines()
            .find(|line| line.trim_start().starts_with("found:"))
            .unwrap_or_else(|| panic!("missing found excerpt: {rendered}"));
        assert!(
            expected_line.contains(&expected_marker),
            "expected excerpt must contain {expected_marker}, found excerpt must contain {found_marker}: {rendered}"
        );
        assert!(found_line.contains(&found_marker), "{rendered}");
    }
}
