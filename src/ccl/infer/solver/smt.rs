//! Semantic refinement subtyping, discharged to an SMT solver.
//!
//! Refinement subtyping in [`super::constrain`] matches refinements by structural
//! predicate equality, which is sound and incomplete: `{Int | __elem == 1 + 3 + 2}`
//! and `{Int | __elem == 1 + 5}` denote one set and compare unequal. This module
//! decides the leftover cases by asking whether the lhs predicates entail the rhs
//! ones.
//!
//! The encoded fragment includes linear integer arithmetic, Boolean logic and string
//! equality. A product has no sort of its own. Each field read names a [`Path`]
//! with its own SMT constant.
//!
//! A value of a nominal type has no sort of its own either, and is reached through two kinds
//! of [`Key`] ("Nominal values" below): its constructor tag and the payload of each
//! constructor.
//!
//! The fragment is over **surface-syntax** predicate shapes: a variable, a field
//! read, a literal, a unary or a binary operator, and the `Int`/`UInt` equality
//! `(𝑎, 𝑏) ▷ int_eq_uint` ([`Encode::expr`]). `lambda_elim`
//! rewrites every predicate point-free — `__elem == 1` becomes
//! `__elem ▷ ((id, 1 ▷ const) ▷ zip ≫ eq)` — so no predicate at or after that pass
//! is encodable, and every check from there on decides its deficits structurally.
//! The reach of the fallback is therefore inference and [`crate::ccl::inline`], not
//! the whole pipeline.
//!
//! # Nominal values
//!
//! A value `𝑜` of a nominal type `N` with `𝑛` constructors is two kinds of path:
//!
//! - `𝑜.#tag`, a constant at `0..𝑛`: the position of the constructor that built `𝑜`. The range
//!   alone states that each value has exactly one constructor. `𝑜 ▷ ctor_is(N::c)` encodes as
//!   `𝑜.#tag == 𝑖`, for `𝑖` the position of `c`.
//! - `𝑜.c`, the payload `c` took, at the payload's own type: `𝑜 ▷ ctor_payload(N::c)`. A record
//!   payload, a nested nominal value or a `UInt` payload is then a path like any other.
//!
//! What the payload's type states holds only of a value `c` built. Every assumption the types
//! along a path through `𝑜.c` carry, and the sort constraint of a constant on it, is assumed
//! under `𝑜.#tag == 𝑖`. Otherwise an `Option({Int | false})` would make `none` contradictory.
//!
//! # Structural variants
//!
//! A closed structural variant has the same tag and payload paths as a nominal value.
//! Each tag has one integer identity within the query, independent of its position in any
//! variant type. The tag constant belongs to the set of identities admitted by its type.
//! Equality requires equal tags and equal payloads under each shared tag. Payload membership
//! and refinements hold only under their tag, as for nominal values.
//!
//! # Antecedents outside the fragment
//!
//! An antecedent the encoding cannot translate weakens the query rather than defeating it.
//! Each atom of an lhs refinement, of an assumption and of a fact ([`ScopeEnv::facts`]) that has
//! no encoding is a fresh `Bool` constant, universally quantified like every other constant: an
//! entailment that holds for every truth value of the atom holds for its actual one. A goal
//! that has no encoding is [`Entailment::Unreadable`].
//!
//! Every query answers an [`Entailment`], and this module alone decides what each solver
//! outcome means. `smt_sub` answers [`Entailment::Refuted`] for one reason: the solver found a
//! model of `⋀lhs ∧ ¬⋀rhs`, a value of the base satisfying every lhs predicate and violating an
//! rhs one. A query outside the fragment (a base that is neither a scalar nor a product, floor
//! division, a product of two unknowns, a predicate mentioning an application that is neither a
//! projection nor `int_eq_uint`) is [`Entailment::Unreadable`], and an `unknown` is
//! [`Entailment::NotProven`]. Neither decided the entailment. A script the solver rejects is a
//! misencoding in this module, and the query panics.
//!
//! # The solver
//!
//! Z3, linked into the compiler, decides each query in process. A query is one
//! self-contained SMT-LIB script: the `declare-sort` and `declare-const` commands for what it
//! reads, its assertions, and one `check-sat`. `easy_smt` builds the script's s-expressions and
//! renders them as text, which Z3 parses and decides ([`decide`]). No state carries
//! from one query to the next. The contexts both run in belong to the typing run's [`Solver`]
//! ([`Smt`]), so they are dropped with the run.
//!
//! The scripts use quantifier-free linear integer arithmetic, `Bool`, uninterpreted sorts with
//! equality, and Z3's built-in `String` sort.

use crate::ccl::infer::solver::Solver;
use crate::int::Int;
use std::collections::{HashMap, HashSet};

use easy_smt::{Context, ContextBuilder, SExpr};

use crate::ccl::Duplicate;
use crate::ccl::scope::{Binders, ScopedItem, for_each_scoped_item};
use crate::ccl::symbolic::symbolic;
use smol_str::SmolStr;

use crate::ccl::{
    ArithmeticKind, BaseType, BinOpKind, Builtin, CompareKind, FieldKey, Lit, LogicKind, Name,
    Openness, ProjKey, Refinement, Type, TypedExpr, TypedExprNode, UnaryOpKind,
};

/// The answer to an entailment query, the only outcome a caller sees.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Entailment {
    /// The solver proved the entailment.
    Proven,
    /// The solver found a counterexample.
    Refuted,
    /// A predicate or base outside the encoded fragment, so the query was not asked.
    Unreadable,
    /// The solver answered `unknown`, which is neither a proof nor a counterexample.
    NotProven(Undecided),
}

impl Entailment {
    /// Whether the entailment was proven.
    pub fn proven(&self) -> bool {
        *self == Entailment::Proven
    }

    /// The answer to a query [`check`] decided. A script the solver rejected is a misencoding
    /// in this module, not a property of the program, so it panics here, once for every caller.
    fn of(answer: Result<bool, SmtError>) -> Self {
        match answer {
            Ok(true) => Entailment::Proven,
            Ok(false) => Entailment::Refuted,
            Err(SmtError::Encoding { .. }) => Entailment::Unreadable,
            Err(SmtError::Unknown(why)) => Entailment::NotProven(why),
            Err(error @ SmtError::SolverError { .. }) => panic!("{error}"),
        }
    }
}

/// Why the solver answered `unknown`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Undecided {
    /// The query used up its resource limit, [`RLIMIT`].
    ResourceLimit,
    /// The solver gave up for the reason it names (Z3's `:reason-unknown`), such as an
    /// incomplete theory.
    Incomplete(String),
}

/// Why a query went unasked or unanswered, before [`Entailment::of`] reads it.
#[derive(Debug, Clone)]
enum SmtError {
    /// A type or term outside the encoded fragment. Translation stops at the
    /// first body it cannot read, so a second such body is not reported.
    Encoding {
        /// The refinement whose predicate has no encoding.
        body: Refinement,
        /// Description of the encoding failure.
        message: String,
    },
    /// The solver answered `unknown`, which is neither an entailment proof nor a
    /// counterexample.
    Unknown(Undecided),
    /// The solver rejected the query's script: a construct its front end does not
    /// parse or does not support. That is a misencoding on this side.
    SolverError {
        /// The solver's report.
        message: String,
    },
}

/// The report a caller prints for a query that went unasked or unanswered.
impl std::fmt::Display for SmtError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SmtError::Encoding { body, message } => write!(
                f,
                "the refinement predicate {} is outside the supported SMT encoding ({message})",
                symbolic(&body.predicate)
            ),
            SmtError::Unknown(why) => write!(f, "the SMT solver answered `unknown`: {why:?}"),
            SmtError::SolverError { message } => {
                write!(f, "the SMT solver rejected the query: {message}")
            }
        }
    }
}

/// SMT representations of Cambra types. If a refinement base type is
/// encountered that cannot be represented by `Sort`, the check fails
/// fast.
#[derive(Debug, Clone)]
pub enum Sort {
    Bool,
    Int,
    /// Represented as `Int` where `0 <= _ <= u64::MAX`.
    UInt,
    /// Represented as `Int` where `_ >= 0 && _ < n`.
    UIntRange(u64),
    /// Represented as an integer belonging to a finite set of tag identities.
    TagSet(Vec<usize>),
    /// String equality uses Z3's built-in string sort.
    String,
    /// The sort of a value whose type is an unsolved inference variable: one uninterpreted sort,
    /// [`UNSOLVED_SORT`], shared by every such variable, which [`script`] declares with
    /// `declare-sort`. Values of two unsolved types meet where the program compares them at a
    /// common supertype, as two `Ref(Int)` parameters' allocation sites do, and every value has
    /// equality with every other. A value of it has equality and nothing else, so a term ordering
    /// it, computing with it or using it as a proposition has no encoding ([`Encode::expr`]).
    Uninterpreted,
}

/// The name [`script`] declares [`Sort::Uninterpreted`] by.
const UNSOLVED_SORT: &str = "Unsolved";

impl Sort {
    /// The commands declaring a constant of this sort, and asserting its constraint
    /// ([`Sort::membership`]) when `constrained`.
    fn declare(self, sym: String, constrained: bool, ctx: &Context) -> Vec<SExpr> {
        let sym_atom = ctx.atom(sym);
        let constraint = self.membership(sym_atom, ctx).filter(|_| constrained);
        let sort_atom = match self {
            Self::Bool => ctx.bool_sort(),
            Self::Int | Self::UInt | Self::UIntRange(_) | Self::TagSet(_) => ctx.int_sort(),
            Self::String => ctx.atom("String"),
            Self::Uninterpreted => ctx.atom(UNSOLVED_SORT),
        };
        let atoms = ctx.atoms();
        let mut commands = vec![ctx.list(vec![atoms.declare_const, sym_atom, sort_atom])];
        commands.extend(constraint.map(|c| ctx.list(vec![atoms.assert, c])));
        commands
    }

    /// The constraint pinning `x`, a constant of this sort's SMT sort, to the Cambra type
    /// the sort encodes, or `None` when the SMT sort is exactly that type.
    fn membership(&self, x: SExpr, ctx: &Context) -> Option<SExpr> {
        let non_neg = ctx.gte(x, ctx.numeral(0));
        match self {
            Self::Bool | Self::Int | Self::String | Self::Uninterpreted => None,
            Self::UInt => Some(ctx.and(non_neg, ctx.lte(x, ctx.numeral(u64::MAX)))),
            Self::UIntRange(n) => Some(ctx.and(non_neg, ctx.lt(x, ctx.numeral(*n)))),
            Self::TagSet(tags) => Some(
                ctx.or_many(
                    tags.iter()
                        .map(|tag| ctx.eq(x, ctx.numeral(*tag)))
                        .chain([ctx.false_()]),
                ),
            ),
        }
    }
}

/// The lexical scope a solver query runs in — the `Γ` of `Γ ⊢ ⋀lhs ⇒ ⋀rhs`.
///
/// A lookup rather than an enumeration, because that is the whole of what the
/// encoding needs: it meets a free name while translating a predicate and asks
/// what the scope binds it at. Enumerating instead would declare every binder in
/// scope, and a binder nothing mentions can still change the answer — a
/// contradictory one would prove the entailment outright.
///
/// Three implementors answer: inference's lexical scope (`InferCtx`'s `ScopeStack`,
/// `src/ccl/infer/context.rs`), and the Γ the post-inference check (`CheckCtx`,
/// `src/ccl/infer/check.rs`) and inlining (`src/ccl/inline.rs`) build from the tree they
/// walk. Each states a transparent binder's definition as well as its type
/// ([`defined_as`]). [`NoScope`] is the empty environment, for a caller holding no tree's
/// binders. See
/// `src/ccl/design/type-inference.md`, "The scope a query runs in".
pub trait ScopeEnv {
    /// The type a value has given `name` here, or `None` when this scope does not
    /// bind it or nothing has settled it.
    ///
    /// Owned, because during emission the slot a binder holds is an inference
    /// variable and answering means resolving it — there is no settled `Type` in
    /// the scope to hand out a borrow of.
    fn binder_type(&self, solver: &mut Solver, name: &Name) -> Option<Type>;
    /// Transparent definitions that can expose a literal collection or one of its fields.
    fn literal_bindings(&self) -> LiteralBindings {
        LiteralBindings::new()
    }
    /// The definition of a transparent `let` binder the scope binds as `name`, or `None` where
    /// the binder is opaque or not this scope's.
    fn definition(&self, _name: &Name) -> Option<std::rc::Rc<TypedExpr>> {
        None
    }
    /// What the scope knows beyond its binders' types: `Bool` terms over the names it binds,
    /// each of which holds wherever the query runs. A `match` arm's facts about the value it
    /// matched are the case (`src/ccl/design/type-inference.md`, "Arm facts").
    fn facts(&self) -> Vec<TypedExpr> {
        Vec::new()
    }
    /// Whether a subtyping comparison carrying this environment decides a
    /// refinement deficit structurally, without raising a query at all.
    ///
    /// Caller policy read by the deficit rule and by deferred membership replay.
    fn is_skip_smt(&self) -> bool;
}

pub type LiteralBindings = std::collections::BTreeMap<Name, std::rc::Rc<TypedExpr>>;

/// A lambda applied where it stands binds its value parameter to the argument.
pub(crate) fn application_argument_fact(
    function: &TypedExpr,
    argument: &TypedExpr,
) -> Option<TypedExpr> {
    let TypedExprNode::Lambda { params, .. } = &function.node else {
        return None;
    };
    let [parameter] = params.as_slice() else {
        return None;
    };
    if argument.ty.is_place()
        || parameter.parameter_mode == crate::ccl::place::ParameterMode::Borrow
    {
        return None;
    }
    Some(
        TypedExpr::throwaway(TypedExprNode::BinOp {
            left: Box::new(
                TypedExpr::throwaway(TypedExprNode::Var(parameter.name.clone()))
                    .with_ty(argument.ty.clone()),
            ),
            op: BinOpKind::Compare(CompareKind::SameValue),
            right: Box::new(argument.clone_preserving_ids()),
            obligation: Default::default(),
        })
        .with_ty(Type::Base(BaseType::Bool)),
    )
}

pub(crate) fn is_literal_binding(e: &TypedExpr) -> bool {
    matches!(
        e.node,
        TypedExprNode::List(_)
            | TypedExprNode::Tuple(_)
            | TypedExprNode::Record(_)
            | TypedExprNode::Var(_)
            | TypedExprNode::Lit(_)
    ) && !e.ty.is_place()
}

/// The binders in scope where a query runs, each at the type the query assumes: the type it is
/// bound at, and for a transparent `let` its definition as well ([`defined_as`]). A pass walking
/// a typed tree builds one: coalescing, the borrow and ordering checks, and inlining. A
/// refinement inference discharged with a binder's facts is then decided there with the same
/// facts.
///
/// [`BinderScope::enter`] is the one place a binder comes into scope, from the
/// [`Binders`] that [`for_each_scoped_item`] states for the child being walked
/// (`src/ccl/design/type-inference.md`, "A walk enters binders through one function"). A walk
/// that visits a node's children itself passes the same value for the child it enters.
///
/// A query reads only binders the walk entered, which [`BinderScope::assert_binds`] checks in
/// a debug build. An opaque binder's type is kept past its scope: a type lifted past the binder
/// keeps its name. A `match` arm's facts are tracked ([`BinderScope::assuming`]).
pub struct BinderScope {
    /// The walk that builds the scope, for [`Self::assert_binds`]'s message.
    walk: &'static str,
    frames: Vec<Frame>,
    opaque_binders: HashMap<Name, Type>,
    /// The facts in scope ([`ScopeEnv::facts`]), innermost last.
    facts: Vec<TypedExpr>,
}

/// One binder in a [`BinderScope`]: the type it is bound at, and for a transparent `let` the
/// definition that refines it. The refinement is computed when a query first reads the binder:
/// most binders a walk enters are never queried, and [`defined_as`] normalizes the definition.
struct Frame {
    name: Name,
    /// `None` for a loop's position whose source's type states no domain: the name is in
    /// scope and a query assumes nothing about it.
    ty: Option<Type>,
    definition: Option<std::rc::Rc<TypedExpr>>,
    /// Whether the binder's type is kept past its scope.
    opaque: bool,
    assumed: std::cell::OnceCell<Type>,
}

impl Frame {
    fn new(name: &Name, ty: Option<Type>) -> Self {
        Frame {
            name: name.clone(),
            ty,
            definition: None,
            opaque: false,
            assumed: std::cell::OnceCell::new(),
        }
    }

    /// A `let`'s binder: at its definition where it is transparent and `definition` states one,
    /// and kept past its scope where it is opaque.
    fn of_let(binding: &crate::ccl::TypedBinding, definition: Option<&TypedExpr>) -> Self {
        let transparent = binding.transparency == crate::ccl::BindingTransparency::Transparent;
        Frame {
            definition: definition
                .filter(|_| transparent)
                .map(|e| std::rc::Rc::new(e.clone_preserving_ids())),
            opaque: !transparent,
            ..Frame::new(&binding.name, Some(binding.ty.clone()))
        }
    }

    /// A loop's position, at the domain of the loop's source.
    fn of_position(position: &Name, source: &TypedExpr) -> Self {
        Frame::new(position, source.ty.domain())
    }

    /// The frames `binders` brings into scope, innermost last.
    fn of(binders: Binders<'_>, out: &mut Vec<Frame>) {
        let at_type = |b: &crate::ccl::TypedBinding| Frame::new(&b.name, Some(b.ty.clone()));
        match binders {
            Binders::Ambient => {}
            Binders::One(binding) => out.push(at_type(binding)),
            Binders::Let(binding, definition) => out.push(Frame::of_let(binding, Some(definition))),
            Binders::Params(params) => out.extend(params.iter().map(at_type)),
            Binders::Loop(position, target, source) => {
                out.push(Frame::of_position(position, source));
                out.push(at_type(target));
            }
            Binders::Position(position, source) => out.push(Frame::of_position(position, source)),
            // A member's definition reads the group, so it is not stated as an equation.
            Binders::Group(group) => out.extend(group.iter().map(|(b, _)| at_type(b))),
            Binders::Generators(generators) => {
                out.extend(generators.iter().map(|g| at_type(&g.target)))
            }
            Binders::Fed(fed) => out.extend(fed.iter().map(|(b, _)| at_type(b))),
        }
    }

    /// The type a query assumes for the binder.
    fn assumed(&self, solver: &mut Solver) -> Option<&Type> {
        let ty = self.ty.as_ref()?;
        Some(match &self.definition {
            None => ty,
            Some(definition) => self
                .assumed
                .get_or_init(|| defined_as(solver, ty.clone(), definition)),
        })
    }
}

impl BinderScope {
    /// The scope at a tree's root, for the walk named `walk`.
    pub fn new(walk: &'static str) -> Self {
        BinderScope {
            walk,
            frames: Vec::new(),
            opaque_binders: HashMap::new(),
            facts: Vec::new(),
        }
    }

    /// A binder in the current lexical environment. A key denotes a value in this
    /// activation; the opaque type facts retained after scope exit do not name that value.
    pub(crate) fn lexical_type(&self, solver: &mut Solver, name: &Name) -> Option<Type> {
        self.lexical_frame(name)?.assumed(solver).cloned()
    }

    pub(crate) fn contains_lexical(&self, name: &Name) -> bool {
        self.lexical_frame(name).is_some()
    }

    fn lexical_frame(&self, name: &Name) -> Option<&Frame> {
        self.frames.iter().rev().find(|f| &f.name == name)
    }

    /// The type a query assumes for `name`. `None` where the walk entered no binder of that
    /// name, or entered one at no type: the query then assumes nothing about it.
    pub(crate) fn assumed_type(&self, solver: &mut Solver, name: &Name) -> Option<Type> {
        self.lexical_type(solver, name)
            .or_else(|| self.opaque_binders.get(name).cloned())
    }

    /// Check that the walk entered `name`, which a query reads.
    ///
    /// A name the walk did not enter answers [`Self::assumed_type`] with `None`, as a name
    /// about which nothing is known does. A proof that needed the binder's facts then fails
    /// far from the construct whose binder the walk left out.
    #[track_caller]
    pub(crate) fn assert_binds(&self, name: &Name) {
        debug_assert!(
            self.contains_lexical(name) || self.opaque_binders.contains_key(name),
            "a query during {} reads `{name}`, which the walk did not enter; in scope: [{}]",
            self.walk,
            self.frames
                .iter()
                .map(|f| f.name.to_string())
                .collect::<Vec<_>>()
                .join(", "),
        );
    }

    /// The number of binders in scope, for [`Self::leave`].
    pub fn depth(&self) -> usize {
        self.frames.len()
    }

    /// Enter `binders`. Returns the depth [`Self::leave`] restores.
    pub fn enter(&mut self, binders: Binders<'_>) -> usize {
        let depth = self.frames.len();
        Frame::of(binders, &mut self.frames);
        self.keep_opaque(depth);
        depth
    }

    /// Enter `name` at `ty`, for a name the caller states without a node's [`Binders`]: a
    /// parameter of a function the walk builds in place, and a binder a typing run enters
    /// (`Typing::scoped`). Returns the depth [`Self::leave`] restores.
    pub fn enter_built(&mut self, name: &Name, ty: Type) -> usize {
        let depth = self.frames.len();
        self.frames.push(Frame::new(name, Some(ty)));
        depth
    }

    /// Enter a `let`'s binder as a typing run states it (`Typing::scoped_let`), with no
    /// `definition` where the right-hand side did not type. Returns the depth [`Self::leave`]
    /// restores.
    pub fn enter_let(
        &mut self,
        binding: &crate::ccl::TypedBinding,
        definition: Option<&TypedExpr>,
    ) -> usize {
        let depth = self.frames.len();
        self.frames.push(Frame::of_let(binding, definition));
        self.keep_opaque(depth);
        depth
    }

    /// Record the opaque binders among the frames from `depth` on, whose types outlive
    /// their scope.
    fn keep_opaque(&mut self, depth: usize) {
        for frame in &self.frames[depth..] {
            if let (true, Some(ty)) = (frame.opaque, &frame.ty) {
                self.opaque_binders.insert(frame.name.clone(), ty.clone());
            }
        }
    }

    /// Leave every binder entered since `depth`.
    pub fn leave(&mut self, depth: usize) {
        self.frames.truncate(depth);
    }

    /// `f` under `binders`.
    pub fn under<R>(&mut self, binders: Binders<'_>, f: impl FnOnce(&mut Self) -> R) -> R {
        let depth = self.enter(binders);
        let out = f(self);
        self.leave(depth);
        out
    }

    /// Replace each child of `expr` with `f` of it, under the binders `expr` puts over that
    /// child ([`for_each_scoped_item`]). A `let`'s binder is entered at the definition `expr`
    /// holds before `f` maps it.
    pub fn map_children(
        &mut self,
        expr: &mut TypedExpr,
        mut f: impl FnMut(TypedExpr, &mut Self) -> TypedExpr,
    ) {
        if !expr.binds_any() {
            expr.map_children(|child| f(child, self));
            return;
        }
        // Each run of children under one scope, as its first child's index and its frames.
        // A scope's children are consecutive, so one set of frames serves the run.
        let mut runs: Vec<(usize, Vec<Frame>)> = Vec::new();
        let mut children = 0usize;
        let mut previous: Option<Binders<'_>> = None;
        for_each_scoped_item(&*expr, &mut |item| {
            if let ScopedItem::Child { binders, .. } = item {
                if !previous.is_some_and(|p| p.is_same_scope(binders)) {
                    let mut frames = Vec::new();
                    Frame::of(binders, &mut frames);
                    runs.push((children, frames));
                    previous = Some(binders);
                }
                children += 1;
            }
        });
        let outer = self.frames.len();
        let mut runs = runs.into_iter().peekable();
        let mut at = 0usize;
        expr.map_children(|child| {
            if let Some((_, frames)) = runs.next_if(|(start, _)| *start == at) {
                self.leave(outer);
                self.frames.extend(frames);
                self.keep_opaque(outer);
            }
            at += 1;
            f(child, self)
        });
        self.leave(outer);
        debug_assert_eq!(
            at, children,
            "`map_children` and `for_each_scoped_item` enumerate the same children: each \
             scope's frames are paired with its children by position"
        );
    }

    /// `f` with `facts` holding, in addition to those already in scope: a `match` arm's
    /// facts about the value it matched ([`crate::ccl::nominal::typed_case_facts`]).
    pub fn assuming<R>(&mut self, facts: Vec<TypedExpr>, f: impl FnOnce(&mut Self) -> R) -> R {
        let depth = self.facts.len();
        self.facts.extend(facts);
        let out = f(self);
        self.facts.truncate(depth);
        out
    }

    /// The number of facts in scope, for [`Self::truncate_facts`].
    pub fn facts_len(&self) -> usize {
        self.facts.len()
    }

    /// Add `facts` to those in scope, until [`Self::truncate_facts`] removes them: for a walk
    /// whose recursion does not run inside [`Self::assuming`]'s closure.
    pub fn extend_facts(&mut self, facts: Vec<TypedExpr>) {
        self.facts.extend(facts);
    }

    /// Keep only the first `depth` facts in scope.
    pub fn truncate_facts(&mut self, depth: usize) {
        self.facts.truncate(depth);
    }
}

impl ScopeEnv for BinderScope {
    fn binder_type(&self, solver: &mut Solver, name: &Name) -> Option<Type> {
        self.assert_binds(name);
        self.assumed_type(solver, name)
    }
    fn facts(&self) -> Vec<TypedExpr> {
        self.facts
            .iter()
            .map(TypedExpr::clone_preserving_ids)
            .collect()
    }
    fn literal_bindings(&self) -> LiteralBindings {
        let mut bindings = LiteralBindings::new();
        for frame in &self.frames {
            if let Some(definition) = &frame.definition
                && is_literal_binding(definition)
            {
                bindings.insert(frame.name.clone(), std::rc::Rc::clone(definition));
            } else {
                bindings.remove(&frame.name);
            }
        }
        bindings
    }
    fn definition(&self, name: &Name) -> Option<std::rc::Rc<TypedExpr>> {
        self.frames
            .iter()
            .rev()
            .find(|frame| &frame.name == name)?
            .definition
            .clone()
    }
    fn is_skip_smt(&self) -> bool {
        false
    }
}

/// The empty scope: no name is bound, so every free name in a query is
/// universally quantified with nothing assumed about it.
pub struct NoScope;

impl ScopeEnv for NoScope {
    fn binder_type(&self, _solver: &mut Solver, _name: &Name) -> Option<Type> {
        None
    }
    fn is_skip_smt(&self) -> bool {
        false
    }
}

/// What a scope knows about a transparent binder: the type it is bound at, refined by
/// `__elem == definition`.
///
/// A transparent binding carries its definiens, so the binder equals it wherever the binder is in
/// scope. A type leaving the scope has the definiens substituted for the binder
/// (`src/ccl/design/type-inference.md`, "`let` binders and scope exit"); this is the same fact, stated while the
/// binder is still in scope, where a type names the binder instead. Only a definition built from
/// the forms [`Encode::expr`] translates is stated, since the encoding would drop any other one.
///
/// The definition is read in its normal form ([`normal_form`]), the spelling predicates are
/// compared in. Lambda elimination spells `x + 1` as `(x, 1) ▷ add`, and the normal form reads it
/// back, so a check after that pass assumes what inference assumed.
///
/// [`normal_form`]: crate::ccl::ccl_utils::normal_form
pub fn defined_as(solver: &mut Solver, ty: Type, definition: &TypedExpr) -> Type {
    let definition = if in_term_fragment(definition) {
        definition.clone_preserving_ids()
    } else {
        let normal = crate::ccl::ccl_utils::normal_form_in(solver, definition);
        // A record or tuple built in place states each component, as a check of one reads it
        // ([`equal_to_term`]). The binder is read at the product's own type where its type is
        // a variable that product bounds.
        if matches!(
            normal.node,
            TypedExprNode::Record(_) | TypedExprNode::Tuple(_)
        ) {
            let at = match ty.peel_refinements() {
                Type::Record(_) | Type::Tuple(_) => &ty,
                _ => &normal.ty,
            };
            return equal_to_term_under(solver, &normal, &ty, at, true, Mint::Throwaway);
        }
        if !in_term_fragment(&normal) {
            return ty;
        }
        normal
    };
    // Throwaway nodes and an id-preserving copy: the only reader of a scope's answer is the
    // encoding, which reads the predicate and keeps nothing of it.
    let predicate = TypedExpr::throwaway(TypedExprNode::BinOp {
        left: Box::new(
            TypedExpr::throwaway(TypedExprNode::Var(Name::elem()))
                .with_ty(ty.peel_refinements().clone()),
        ),
        op: BinOpKind::Compare(CompareKind::Equals),
        right: Box::new(definition),
        obligation: crate::ccl::expr::CallObligation::default(),
    })
    .with_ty(Type::Base(BaseType::Bool));
    Type::refined_one(ty, Refinement::born(std::rc::Rc::new(predicate)))
}

/// Whether `e` consists of encodable literals, paths and unary or binary operators.
/// An unsupported operator drops the assumption when [`Encode::expr`] reads it.
fn in_term_fragment(e: &TypedExpr) -> bool {
    crate::util::ensure_sufficient_stack(|| match &e.node {
        TypedExprNode::Lit(lit) => SmtSort::of_literal(lit).is_some(),
        TypedExprNode::Var(_) => true,
        TypedExprNode::Apply { .. } => Path::of(e).is_some(),
        TypedExprNode::UnaryOp(_, operand, _) => in_term_fragment(operand),
        TypedExprNode::BinOp { left, right, .. } => {
            in_term_fragment(left) && in_term_fragment(right)
        }
        _ => false,
    })
}

/// An access path: a root and the projections read through it.
///
/// The unit an SMT constant is minted for. The encoded fragment is over scalars,
/// so a product-typed name denotes no constant of its own — each scalar leaf a
/// predicate reads out of it does, and keying that constant by the path is what
/// makes two occurrences of `x.b` one constant. A bare root is the path that reads
/// nothing.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Path {
    /// What the reads start from.
    root: Root,
    /// The reads, in reading order: `x.a.b` keys `[a, b]`.
    keys: Vec<Key>,
}

/// What a [`Path`] reads from.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Root {
    /// A name the scope binds, or the subject of the predicate being translated.
    Name(Name),
    /// A checked lookup `(𝑐, 𝑘) ▷ lookup?` whose operands mention no refinement element: an
    /// uninterpreted function of the collection and the key. The index is the term's position in
    /// [`Encode::atoms`], so two structurally equal lookups in one query are one value, and its
    /// own type states what is known of that value.
    Lookup(usize),
}

impl std::fmt::Display for Root {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Root::Name(name) => write!(f, "{name}"),
            Root::Lookup(index) => write!(f, "lookup#{index}"),
        }
    }
}

/// One read along a [`Path`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Key {
    /// A field or position of a product.
    Proj(ProjKey),
    /// The constructor tag of a nominal value ("Nominal values").
    Tag,
    /// The payload of the named constructor of a nominal value ("Nominal values").
    Payload(SmolStr),
    /// The payload of a closed structural variant under one tag ("Structural variants"). No
    /// term reads one yet: only an equality between variants builds the path
    /// ([`Encode::paths_equal`]).
    VariantPayload(FieldKey),
}

impl std::fmt::Display for Key {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Key::Proj(key) => write!(f, "{key}"),
            Key::Tag => f.write_str("#tag"),
            Key::Payload(ctor) => f.write_str(ctor),
            Key::VariantPayload(tag) => write!(f, "{tag}"),
        }
    }
}

impl Path {
    /// The path that reads nothing out of `root`.
    fn root(root: Name) -> Self {
        Path {
            root: Root::Name(root),
            keys: Vec::new(),
        }
    }

    /// The path [`REFINEMENT_BINDER`] addresses: the query's subject, unread.
    ///
    /// [`REFINEMENT_BINDER`]: crate::ccl::REFINEMENT_BINDER
    fn subject() -> Self {
        Path::root(Name::elem())
    }

    /// Whether this path reads the subject of the predicate it appears in rather
    /// than a name the scope binds.
    fn rooted_at_subject(&self) -> bool {
        self.root == Root::Name(Name::elem())
    }

    /// The path a term addresses: a name under zero or more projections. `None`
    /// for any other term, which is then outside the fragment.
    fn of(e: &TypedExpr) -> Option<Self> {
        Path::of_with(e, &mut |_| None)
    }

    /// [`Path::of`], where `atom` roots a term that is neither a name nor a read through one.
    fn of_with(e: &TypedExpr, atom: &mut dyn FnMut(&TypedExpr) -> Option<Root>) -> Option<Self> {
        crate::util::ensure_sufficient_stack(|| {
            match &e.node {
                TypedExprNode::Var(name) => Some(Path::root(name.clone())),
                // A field or position read is `Apply(Proj(k), r)`, so a chain of them
                // is a chain of `Apply`s and the keys accumulate innermost-first.
                TypedExprNode::Apply { function, argument } => {
                    if let TypedExprNode::Proj(key) = &function.node
                        && let Some(component) = literal_component(argument, key)
                    {
                        return Path::of_with(component, atom);
                    }
                    if let TypedExprNode::Builtin(Builtin::CtorPayload(c)) = &function.node
                        && let TypedExprNode::NominalCtor { ctor, payload, .. } = &argument.node
                        && *ctor == c.ctor
                    {
                        return Path::of_with(payload, atom);
                    }
                    let key = match &function.node {
                        TypedExprNode::Proj(key) => Key::Proj(key.clone()),
                        TypedExprNode::Builtin(Builtin::CtorPayload(c)) => {
                            Key::Payload(c.ctor.clone())
                        }
                        _ => {
                            return atom(e).map(|root| Path {
                                root,
                                keys: Vec::new(),
                            });
                        }
                    };
                    let mut path = Path::of_with(argument, atom)?;
                    path.keys.push(key);
                    Some(path)
                }
                _ => None,
            }
        })
    }

    /// This path read once more through `key`.
    fn then(&self, key: Key) -> Path {
        let mut path = self.clone();
        path.keys.push(key);
        path
    }
}

impl std::fmt::Display for Path {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.root)?;
        for key in &self.keys {
            write!(f, ".{key}")?;
        }
        Ok(())
    }
}

/// The component `key` reads of `product`, where `product` is a tuple or record literal: a read
/// of `(𝑎, 𝑏).0` is a read of `𝑎`. A path reads through a constructor's payload the same way:
/// `N::c(𝑎) ▷ ctor_payload(N::c)` is `𝑎` ([`Path::of`]). Inlining writes an argument tuple where the function read its
/// parameter, so this is what keeps a path a path through a call that was inlined.
fn literal_component<'e>(product: &'e TypedExpr, key: &ProjKey) -> Option<&'e TypedExpr> {
    match (&product.node, key) {
        (TypedExprNode::Tuple(elems), ProjKey::Index(i)) => elems.get(*i),
        (TypedExprNode::Record(entries), ProjKey::Field(name)) => entries
            .iter()
            .find(|entry| entry.label == *name)
            .map(|entry| &entry.value),
        _ => None,
    }
}

/// Whether a type may state `e`: a name, a literal, a tuple, record or list of expressions a type
/// may state, a constructor or `box` applied to one, a field or position read, an operator, a
/// constructor's observer applied to one, or a checked lookup of expressions a type may state.
///
/// The grammar is closed under substituting an expression in it for a name, which is what
/// inlining does to a type a call's argument reaches, so whether a type may state an expression
/// does not change between the type inference records and the type a later check derives. Where
/// inlining moves a definiens outside the grammar into the list elements that read its binder, it
/// drops what types state of the binder (`inline::forget_in_types`). The grammar is wider than
/// what the encoding reads ([`in_term_fragment`]): the encoding drops what it cannot read of an
/// antecedent.
pub(crate) fn type_may_state(e: &TypedExpr) -> bool {
    crate::util::ensure_sufficient_stack(|| match &e.node {
        TypedExprNode::Var(_) | TypedExprNode::Lit(_) => true,
        TypedExprNode::Tuple(elems) | TypedExprNode::List(elems) => {
            elems.iter().all(type_may_state)
        }
        TypedExprNode::Record(entries) => entries.iter().all(|entry| type_may_state(&entry.value)),
        TypedExprNode::NominalCtor { payload, .. } => type_may_state(payload),
        TypedExprNode::UnaryOp(_, operand, _) => type_may_state(operand),
        TypedExprNode::BinOp { left, right, .. } => type_may_state(left) && type_may_state(right),
        TypedExprNode::Apply { function, argument } => {
            matches!(
                function.node,
                TypedExprNode::Proj(_)
                    | TypedExprNode::Builtin(
                        Builtin::CtorIs(_)
                            | Builtin::CtorPayload(_)
                            | Builtin::Box
                            | Builtin::IntToUint
                            | Builtin::LookupChecked
                    )
            ) && type_may_state(argument)
        }
        _ => false,
    })
}

/// A guard that can be restated as a fact while checking its arm's body.
pub(crate) fn guard_facts(
    vars: &mut dyn crate::ccl::infer::solver::Vars,
    guard: &TypedExpr,
) -> Vec<TypedExpr> {
    if matches!(guard.node, TypedExprNode::Lit(Lit::Bool(true))) {
        return Vec::new();
    }
    let guard = crate::ccl::ccl_utils::normal_form_in(vars, guard);
    (type_may_state(&guard) && !reads_place(&guard))
        .then_some(guard)
        .into_iter()
        .collect()
}

fn reads_place(e: &TypedExpr) -> bool {
    crate::util::ensure_sufficient_stack(|| e.ty.is_place() || e.any_child(reads_place))
}

/// Whether `e` reads a refinement's element. Such a term denotes a different value under each
/// subject, so it roots no [`Root::Lookup`] path.
fn reads_an_element(e: &TypedExpr) -> bool {
    crate::util::ensure_sufficient_stack(|| {
        matches!(&e.node, TypedExprNode::Var(name) if name.elem_index().is_some())
            || e.any_child(reads_an_element)
    })
}

/// How a reading of a term mints the nodes it builds: [`equal_to_term`]'s predicates, and the
/// record a copy is read as ([`copy_as_record`](crate::ccl::ccl_utils::copy_as_record)).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Mint {
    /// As nodes of the program, under the caller's provenance recording: for a type a typing run
    /// keeps in a bound.
    Recorded,
    /// As throwaway nodes: for a type only a query reads.
    Throwaway,
}

/// `__elem == term`: the refinement that strengthens a term's type to the term's own value.
/// What a query reads of it is through `term`'s paths, so it links the query's subject to what
/// the scope states of them.
fn equal_to(term: &TypedExpr, mint: Mint) -> Refinement {
    Refinement::born(std::rc::Rc::new(mint.equals_elem(term)))
}

impl Mint {
    fn node(self, node: TypedExprNode) -> TypedExpr {
        match self {
            Mint::Recorded => TypedExpr::new(node),
            Mint::Throwaway => TypedExpr::throwaway(node),
        }
    }

    fn binop(self, left: TypedExpr, op: BinOpKind, right: TypedExpr) -> TypedExpr {
        self.node(TypedExprNode::BinOp {
            left: Box::new(left),
            op,
            right: Box::new(right),
            obligation: crate::ccl::expr::CallObligation::default(),
        })
        .with_ty(Type::Base(BaseType::Bool))
    }

    /// `__elem == term`.
    fn equals_elem(self, term: &TypedExpr) -> TypedExpr {
        let elem = self
            .node(TypedExprNode::Var(Name::elem()))
            .with_ty(term.ty.clone());
        let mut term = term.clone_preserving_ids();
        if self == Mint::Recorded {
            mint_built_nodes(&mut term);
        }
        self.binop(elem, BinOpKind::Compare(CompareKind::Equals), term)
    }
}

/// Mint each node of `term` that a reduction built. A normal form builds its nodes as throwaways
/// ([`TypedExpr::throwaway`]), which a type the program keeps must not hold: a copy of one has an
/// identity no recording explains.
fn mint_built_nodes(term: &mut TypedExpr) {
    term.walk_children_mut(mint_built_nodes);
    if let TypedExprNode::Record(entries) = &mut term.node {
        for entry in entries {
            if entry.label_occurrence.id() == crate::ccl::provenance::NodeId::PLACEHOLDER {
                entry.label_occurrence = crate::ccl::Occurrence::mint();
            }
        }
    }
    if term.node_id() == crate::ccl::provenance::NodeId::PLACEHOLDER {
        let built = std::mem::take(term);
        *term = TypedExpr::new(built.node).with_ty(built.ty);
    }
}

/// What a conditional with the guard-only `branches` states of its value: the disjunction over
/// its branches of the branch's guard, the negation of each guard before it, and
/// `__elem == body`, the first branch whose guard holds giving the value. `None` when a guard or
/// a body is no term ([`type_may_state`]). A `match` over a nominal value states the same of its arms
/// (`src/ccl/design/type-inference.md`, "Arm facts").
fn conditional_refinement(
    solver: &mut Solver,
    branches: &[crate::ccl::Branch],
    ty: &Type,
    mint: Mint,
) -> Option<Refinement> {
    use crate::ccl::LogicKind;
    let and = |l: TypedExpr, r: TypedExpr| mint.binop(l, BinOpKind::BoolLogic(LogicKind::And), r);
    let mut earlier: Vec<&TypedExpr> = Vec::new();
    let mut disjuncts = Vec::new();
    for branch in branches {
        if branch.pattern.is_some() || !type_may_state(&branch.guard) {
            return None;
        }
        let normal;
        let body = if type_may_state(&branch.body) {
            &branch.body
        } else {
            normal = crate::ccl::ccl_utils::normal_form_in(solver, &branch.body);
            &normal
        };
        if !type_may_state(body) {
            return None;
        }
        let mut body = body.clone_preserving_ids();
        body.ty = ty.peel_refinements().clone();
        body.user_annotation = None;
        let holds = earlier
            .iter()
            .fold(branch.guard.clone_preserving_ids(), |holds, guard| {
                let not = mint
                    .node(TypedExprNode::UnaryOp(
                        UnaryOpKind::Not,
                        Box::new((*guard).clone_preserving_ids()),
                        crate::ccl::expr::CallObligation::default(),
                    ))
                    .with_ty(Type::Base(BaseType::Bool));
                and(not, holds)
            });
        disjuncts.push(and(holds, mint.equals_elem(&body)));
        earlier.push(&branch.guard);
    }
    let or = |l: TypedExpr, r: TypedExpr| mint.binop(l, BinOpKind::BoolLogic(LogicKind::Or), r);
    disjuncts
        .into_iter()
        .reduce(or)
        .map(|predicate| Refinement::born(std::rc::Rc::new(predicate)))
}

/// `ty`, the type of `term`, refined to equal `term` where `demand` holds a refinement, for
/// checking `term` against `demand`: the check then reads `term`'s value as the term, and what
/// the scope states of the paths it reads holds of it
/// (`src/ccl/design/type-inference.md`, "A check reads a term as its value").
///
/// A record, a tuple or a call's argument list built in place is refined component by component,
/// each by its own term, which the encoding assumes of a read of that component. A conditional
/// is refined by what its branches state ([`conditional_refinement`]). Any other expression is
/// read in its normal form ([`normal_form_in`]), as a scope reads a binder's definition
/// ([`defined_as`]), so a block is its last expression with the bindings ahead of it discharged,
/// and a record copy is the record it makes. `ty` is returned as it is for what [`type_may_state`]
/// does not admit, for a type no query states anything of ([`has_subject`]), and at a position
/// `demand` leaves to a variable, which would take the term as a bound.
///
/// [`normal_form_in`]: crate::ccl::ccl_utils::normal_form_in
pub(crate) fn equal_to_term(
    solver: &mut Solver,
    term: &TypedExpr,
    ty: &Type,
    demand: &Type,
    mint: Mint,
) -> Type {
    equal_to_term_under(solver, term, ty, demand, false, mint)
}

/// [`equal_to_term`] at a component of a product: `refined_above` says a product around it is
/// refined, so a refinement reads this component.
fn equal_to_term_under(
    solver: &mut Solver,
    term: &TypedExpr,
    ty: &Type,
    demand: &Type,
    refined_above: bool,
    mint: Mint,
) -> Type {
    if !refined_above && !holds_refinement(demand) {
        return ty.clone();
    }
    let refined = refined_above || !demand.refinements().is_empty();
    let normal;
    let term = match &term.node {
        TypedExprNode::Record(_) | TypedExprNode::Tuple(_) | TypedExprNode::Arguments(_) => term,
        _ if type_may_state(term) => term,
        _ => {
            normal = crate::ccl::ccl_utils::normal_form_in(solver, term);
            &normal
        }
    };
    let term = read_through_literals(term);
    let demand_base = demand.peel_refinements();
    if matches!(
        demand_base,
        Type::Infer(_) | Type::Hole | Type::BoundedHole(_)
    ) {
        return ty.clone();
    }
    // A conditional is read as its branches.
    if let TypedExprNode::Case {
        scrutinee: None,
        branches,
        ..
    } = &term.node
    {
        return match conditional_refinement(solver, branches, ty, mint) {
            Some(stated) if has_subject(ty) => Type::refined_one(ty.clone(), stated),
            _ => ty.clone(),
        };
    }
    // A block's type is a variable its last expression's type bounds from below. A record or
    // tuple it ends in is read at that expression's own type, which has the components.
    let ty = match (
        &term.node,
        ty.peel_refinements(),
        term.ty.peel_refinements(),
    ) {
        (
            TypedExprNode::Record(_) | TypedExprNode::Tuple(_),
            Type::Infer(_),
            Type::Record(_) | Type::Tuple(_),
        ) => &term.ty,
        _ => ty,
    };
    let rewrap = |base: Type| Type::refined(base, ty.refinements().iter().cloned().collect());
    match (&term.node, ty.peel_refinements(), demand_base) {
        (TypedExprNode::Record(entries), Type::Record(fields), Type::Record(demanded)) => {
            rewrap(Type::Record(
                fields
                    .iter()
                    .map(|(label, field)| {
                        let entry = entries.iter().find(|e| &e.label == label);
                        let at = demanded.iter().find(|(l, _)| l == label);
                        let field = match (entry, at) {
                            (Some(entry), Some((_, at))) => {
                                equal_to_term_under(solver, &entry.value, field, at, refined, mint)
                            }
                            _ => field.clone(),
                        };
                        (label.clone(), field)
                    })
                    .collect(),
            ))
        }
        (TypedExprNode::Tuple(elems) | TypedExprNode::Arguments(elems), Type::Tuple(tys), _)
            if let Some(demanded) = positions(demand_base)
                && elems.len() == tys.len()
                && tys.len() == demanded.len() =>
        {
            rewrap(Type::Tuple(
                elems
                    .iter()
                    .zip(tys)
                    .zip(demanded)
                    .map(|((e, t), d)| equal_to_term_under(solver, e, t, d, refined, mint))
                    .collect(),
            ))
        }
        (
            TypedExprNode::Record(_) | TypedExprNode::Tuple(_) | TypedExprNode::Arguments(_),
            _,
            _,
        ) => ty.clone(),
        _ if type_may_state(term) && has_subject(ty) => {
            let mut term = term.clone_preserving_ids();
            term.ty = ty.peel_refinements().clone();
            term.user_annotation = None;
            Type::refined_one(ty.clone(), equal_to(&term, mint))
        }
        _ => ty.clone(),
    }
}

/// Whether `ty` holds a refinement at its top or at a component of the product it is.
fn holds_refinement(ty: &Type) -> bool {
    !ty.refinements().is_empty()
        || match ty.peel_refinements() {
            Type::Record(fields) => fields.iter().any(|(_, field)| holds_refinement(field)),
            base => positions(base).is_some_and(|parts| parts.into_iter().any(holds_refinement)),
        }
}

/// The types at the positions of a tuple type, or of the telescope a function of several
/// parameters takes.
fn positions(ty: &Type) -> Option<Vec<&Type>> {
    match ty {
        Type::Tuple(parts) => Some(parts.iter().collect()),
        Type::DepTuple(parts) => Some(parts.iter().map(|(_, part)| part).collect()),
        _ => None,
    }
}

/// Whether a query can state something of a value of `ty`: its base has an SMT sort, or is one
/// whose scalars a predicate reaches by projection ([`Encode::declare_subject`]). A variable is
/// one: it resolves to such a base or takes the query as a guarded bound.
fn has_subject(ty: &Type) -> bool {
    matches!(
        ty.peel_refinements(),
        Type::Base(BaseType::Int | BaseType::UInt | BaseType::Bool | BaseType::String)
            | Type::UIntRange(_)
            | Type::Infer(_)
            | Type::Record(_)
            | Type::Tuple(_)
            | Type::Nominal(..)
            | Type::Variant(_, Openness::Closed)
    )
}

/// `term` with each read of a component of a tuple or record literal replaced by that component's
/// term, outermost first: `(a: 1, b: 2).a` is `1`. Inlining leaves such reads where a function
/// read a field of its parameter.
fn read_through_literals(term: &TypedExpr) -> &TypedExpr {
    if let TypedExprNode::Apply { function, argument } = &term.node
        && let TypedExprNode::Proj(key) = &function.node
        && let Some(component) = literal_component(read_through_literals(argument), key)
    {
        return read_through_literals(component);
    }
    term
}

/// The type at `key` of a product, a nominal value or a closed variant, or `None` when `ty`
/// carries no such read. A refinement layer states a fact about the value as a whole and addresses no part
/// of it, so the walk peels through it.
///
/// A constructor's payload is read at the declaration's own payload type, refinements
/// included: what [`Encode::assume_along`] assumes of it, under the constructor's tag.
fn field_type(solver: &mut Solver, ty: &Type, key: &Key) -> Option<Type> {
    match (ty.peel_refinements(), key) {
        (Type::Record(fields), Key::Proj(ProjKey::Field(name))) => fields
            .iter()
            .find(|(field, _)| field == name)
            .map(|(_, ty)| ty.clone()),
        (Type::Tuple(elems), Key::Proj(ProjKey::Index(i))) => elems.get(*i).cloned(),
        (Type::Nominal(decl, _), Key::Tag) => Some(Type::UIntRange(decl.ctor_count() as u64)),
        (Type::Nominal(decl, args), Key::Payload(ctor)) => {
            Some(decl.instantiate(solver, &decl.ctor(ctor)?.destructured(), args))
        }
        (Type::Variant(arms, _), Key::VariantPayload(tag)) => arms
            .iter()
            .find(|(key, _)| key == tag)
            .map(|(_, ty)| ty.clone()),
        _ => None,
    }
}

/// The position of the constructor `ctor` of the nominal type `ty`.
fn ctor_position(ty: &Type, ctor: &str) -> Option<usize> {
    match ty.peel_refinements() {
        Type::Nominal(decl, _) => decl.ctor_index(ctor),
        _ => None,
    }
}

/// Whether every value of `base` satisfying all of `lhs` satisfies all of `rhs`.
///
/// [`REFINEMENT_BINDER`] is declared once at `base`'s sort and shared by both
/// sides, so the query is `∀ __elem. ⋀lhs ⇒ ⋀rhs`, decided by checking
/// `⋀lhs ∧ ¬⋀rhs` unsatisfiable. A `base` that is a product declares nothing
/// instead: it has no sort, and a predicate reaches its scalars by projection, so
/// each such [`Path`] is declared where it is read.
///
/// Every other leaf a predicate reads is declared at a sort too and is therefore
/// universally quantified as well; what is assumed about it comes from `scope`. A
/// path rooted at a name `scope` binds is declared at the sort its type gives it,
/// and the refinements the types along it carry join the antecedent, restated about
/// the path. Any other path is declared at the sort of the node reading it, with
/// the refinements its own type carries dropped — an assumption left out only
/// weakens the antecedent.
///
/// Both sides' predicates must already be transported into one frame — this
/// compares terms, so a name meaning two different things across the two sides
/// makes the answer meaningless.
///
/// [`Entailment::Refuted`] is a counterexample the solver produced.
///
/// [`REFINEMENT_BINDER`]: crate::ccl::REFINEMENT_BINDER
pub fn smt_sub(
    solver: &mut Solver,
    base: &Type,
    lhs: &[Refinement],
    rhs: &[Refinement],
    scope: &dyn ScopeEnv,
) -> Entailment {
    Entailment::of(try_sub(solver, base, lhs, rhs, scope))
}

/// [`smt_sub`] before [`Entailment::of`] reads it.
fn try_sub(
    solver: &mut Solver,
    base: &Type,
    lhs: &[Refinement],
    rhs: &[Refinement],
    scope: &dyn ScopeEnv,
) -> Result<bool, SmtError> {
    try_sub_guarded(solver, base, lhs, &[], rhs, scope)
}

/// [`smt_sub`] for a guarded bound's check (`src/ccl/design/type-inference.md`, "A variable
/// base takes a guarded bound"): the subject also satisfies `guard`. A guard predicate outside
/// the encoded fragment is left out of the antecedent rather than failing the query, as a
/// scope assumption is: `{Int | __elem == 1}` under the guard `__elem in kvs` is below
/// `{Int | __elem > 0}` by its own predicate, and the membership has no encoding.
pub fn smt_sub_guarded(
    solver: &mut Solver,
    base: &Type,
    lhs: &[Refinement],
    guard: &[Refinement],
    rhs: &[Refinement],
    scope: &dyn ScopeEnv,
) -> Entailment {
    Entailment::of(try_sub_guarded(solver, base, lhs, guard, rhs, scope))
}

/// [`smt_sub_guarded`] before [`Entailment::of`] reads it.
fn try_sub_guarded(
    solver: &mut Solver,
    base: &Type,
    lhs: &[Refinement],
    guard: &[Refinement],
    rhs: &[Refinement],
    scope: &dyn ScopeEnv,
) -> Result<bool, SmtError> {
    if rhs.is_empty() {
        return Ok(true);
    }
    with_smt(solver, |solver, smt| {
        check(solver, smt, base, None, lhs, guard, rhs, scope)
    })
}

/// Whether every value of `base` satisfying all of `lhs` is a value of `target` satisfying
/// all of `rhs`: [`smt_sub`] with membership in `target` joining the goal.
///
/// The subject is declared at `base`'s sort, so `base` is what the antecedent assumes of
/// it; `target`'s sort constraint ([`Sort::membership`]) is what the goal demands. Both
/// encode at one SMT sort, so a `target` whose sort differs from `base`'s in its SMT sort
/// is [`Entailment::Unreadable`]. `{UInt | 𝑝} <: 0..𝑛` is the query this answers: the
/// subject is a `UInt` assumed to satisfy `𝑝` and demanded to be below `𝑛`.
pub fn smt_sub_at(
    solver: &mut Solver,
    base: &Type,
    target: &Type,
    lhs: &[Refinement],
    rhs: &[Refinement],
    scope: &dyn ScopeEnv,
) -> Entailment {
    Entailment::of(try_sub_at(solver, base, target, lhs, rhs, scope))
}

/// [`smt_sub_at`] before [`Entailment::of`] reads it.
fn try_sub_at(
    solver: &mut Solver,
    base: &Type,
    target: &Type,
    lhs: &[Refinement],
    rhs: &[Refinement],
    scope: &dyn ScopeEnv,
) -> Result<bool, SmtError> {
    with_smt(solver, |solver, smt| {
        check(solver, smt, base, Some(target), lhs, &[], rhs, scope)
    })
}

/// Whether the lexical facts establish membership for this key in this domain. A refuted
/// query, and one outside the encoded fragment, establish nothing; an `unknown` is the solver's
/// reason.
pub(super) fn proves_membership(
    solver: &mut Solver,
    key: &TypedExpr,
    domain: &Type,
    scope: &dyn ScopeEnv,
) -> Result<bool, Undecided> {
    if scope.is_skip_smt() {
        return Ok(false);
    }
    let key_ty =
        crate::ccl::infer::solve::value_type(solver, &key.ty).unwrap_or_else(|| key.ty.clone());
    let goal = TypedExpr::throwaway(TypedExprNode::Member {
        key: Box::new(key.clone_preserving_ids().with_ty(key_ty)),
        collection: None,
        domain: domain.clone(),
        source: None,
    })
    .with_ty(Type::Base(BaseType::Bool));
    let goal = Refinement::born(std::rc::Rc::new(goal));
    match smt_sub(solver, &Type::Base(BaseType::Bool), &[], &[goal], scope) {
        Entailment::Proven => Ok(true),
        Entailment::Refuted | Entailment::Unreadable => Ok(false),
        Entailment::NotProven(why) => Err(why),
    }
}

/// A membership demand can outlive the check that encounters it. Its proof reads the
/// key and facts in the scope of that check, including during specialization replay.
pub(super) struct MembershipProof {
    pub(super) key: TypedExpr,
    pub(super) facts: Vec<TypedExpr>,
    pub(super) binders: std::collections::BTreeMap<Name, Type>,
    pub(super) literals: LiteralBindings,
    pub(super) definitions: LiteralBindings,
    pub(super) skip_smt: bool,
}

impl MembershipProof {
    pub(super) fn capture(solver: &mut Solver, key: &TypedExpr, scope: &dyn ScopeEnv) -> Self {
        let facts = scope.facts();
        let mut names = crate::ccl::ccl_utils::free_names(key);
        for fact in &facts {
            names.extend(crate::ccl::ccl_utils::free_names(fact));
        }
        let mut binders = std::collections::BTreeMap::new();
        let mut definitions = LiteralBindings::new();
        let mut visited = std::collections::BTreeSet::new();
        while let Some(name) = names.pop_first() {
            if !visited.insert(name.clone()) {
                continue;
            }
            if let Some(ty) = scope.binder_type(solver, &name) {
                names.extend(crate::ccl::subst::type_free_vars(&ty));
                binders.insert(name.clone(), ty);
            }
            if let Some(definition) = scope.definition(&name)
                && (name.is_anf_temp() || is_literal_binding(&definition))
            {
                names.extend(crate::ccl::ccl_utils::free_names(&definition));
                definitions.insert(name, definition);
            }
        }
        Self {
            key: key.clone_preserving_ids(),
            facts,
            binders,
            literals: scope.literal_bindings(),
            definitions,
            skip_smt: scope.is_skip_smt(),
        }
    }
}

impl ScopeEnv for MembershipProof {
    fn binder_type(&self, _solver: &mut Solver, name: &Name) -> Option<Type> {
        self.binders.get(name).cloned()
    }

    fn facts(&self) -> Vec<TypedExpr> {
        self.facts
            .iter()
            .map(TypedExpr::clone_preserving_ids)
            .collect()
    }

    fn literal_bindings(&self) -> LiteralBindings {
        self.literals.clone()
    }
    fn definition(&self, name: &Name) -> Option<std::rc::Rc<TypedExpr>> {
        self.definitions.get(name).cloned()
    }

    fn is_skip_smt(&self) -> bool {
        self.skip_smt
    }
}

/// Whether `scope`'s binders and facts are contradictory: whether `Γ` entails `false`.
///
/// [`Entailment::Proven`] is the solver's proof that no value reaches a position under `scope`.
/// What `Γ` holds is demand-driven, as in every query: the facts are translated first, and the
/// types of the names they read join `Γ` as they are read.
pub fn refuted(solver: &mut Solver, scope: &dyn ScopeEnv) -> Entailment {
    Entailment::of(try_refuted(solver, scope))
}

/// [`refuted`] before [`Entailment::of`] reads it.
fn try_refuted(solver: &mut Solver, scope: &dyn ScopeEnv) -> Result<bool, SmtError> {
    let goal = TypedExpr::throwaway(TypedExprNode::Lit(Lit::Bool(false)))
        .with_ty(Type::Base(BaseType::Bool));
    let goal = Refinement::born(std::rc::Rc::new(goal));
    let base = Type::Base(BaseType::Bool);
    with_smt(solver, |solver, smt| {
        check(
            solver,
            smt,
            &base,
            None,
            &[],
            &[],
            std::slice::from_ref(&goal),
            scope,
        )
    })
}

/// `inner` with `facts` added to the ones it holds.
pub struct WithFacts<'a> {
    pub inner: &'a dyn ScopeEnv,
    pub facts: &'a [TypedExpr],
}

impl ScopeEnv for WithFacts<'_> {
    fn binder_type(&self, solver: &mut Solver, name: &Name) -> Option<Type> {
        self.inner.binder_type(solver, name)
    }
    fn facts(&self) -> Vec<TypedExpr> {
        let mut facts = self.inner.facts();
        facts.extend(self.facts.iter().map(TypedExpr::clone_preserving_ids));
        facts
    }
    fn is_skip_smt(&self) -> bool {
        self.inner.is_skip_smt()
    }
    fn literal_bindings(&self) -> LiteralBindings {
        self.inner.literal_bindings()
    }
    fn definition(&self, name: &Name) -> Option<std::rc::Rc<TypedExpr>> {
        self.inner.definition(name)
    }
}

/// One query: encode it, render it as a script ("The solver"), and decide the script.
#[expect(
    clippy::too_many_arguments,
    reason = "the run's solver, its SMT state, and the query's base, target and three \
              refinement lists"
)]
fn check(
    solver: &mut Solver,
    smt: &mut Smt,
    base: &Type,
    target: Option<&Type>,
    lhs: &[Refinement],
    assumed: &[Refinement],
    rhs: &[Refinement],
    scope: &dyn ScopeEnv,
) -> Result<bool, SmtError> {
    let ctx = &mut smt.sexprs;
    let mut enc = Encode::new(ctx, scope, base);
    let formula = enc.query(solver, target, lhs, assumed, rhs)?;
    let decls = enc.decls;
    let commands = script(ctx, decls, formula);
    let text = render(ctx, &commands);
    log::debug!("check\n{text}");
    decide(&smt.z3, &text)
}

/// The query's commands, without the `check-sat`: the `declare-sort` of [`UNSOLVED_SORT`] where
/// a constant uses it, the constants' declarations, and the assertion of `formula`.
fn script(ctx: &Context, decls: Vec<Decl>, formula: SExpr) -> Vec<SExpr> {
    let atoms = ctx.atoms();
    let mut commands = Vec::new();
    if decls
        .iter()
        .any(|decl| matches!(decl.sort, Sort::Uninterpreted))
    {
        commands.push(ctx.list(vec![
            atoms.declare_sort,
            ctx.atom(UNSOLVED_SORT),
            ctx.numeral(0),
        ]));
    }
    for Decl {
        symbol,
        sort,
        constrained,
    } in decls
    {
        commands.extend(sort.declare(symbol, constrained, ctx));
    }
    commands.push(ctx.list(vec![atoms.assert, formula]));
    commands
}

/// `commands` as an SMT-LIB script ending in one `check-sat`.
fn render(ctx: &Context, commands: &[SExpr]) -> String {
    let mut text = String::new();
    for command in commands {
        text.push_str(&ctx.display(*command).to_string());
        text.push('\n');
    }
    text.push_str("(check-sat)\n");
    text
}

/// Decide a script [`render`] produced: `Ok(true)` when it is unsatisfiable, which proves the
/// entailment, and `Ok(false)` when it is satisfiable.
///
/// The script runs on the run's Z3 context ([`Smt::z3`]) between a `(push)` and a `(pop)`. The
/// `pop` removes every declaration and assertion the script made (SMT-LIB 2.6, with
/// `:global-declarations` off), so no query sees another's. The reason for an `unknown` is read
/// before the `pop`, which clears it. A script Z3 rejects, or answers with anything but one
/// verdict and its reason, may leave the scope stack anywhere, so the context is `(reset)`
/// after one.
fn decide(z3: &Z3Context, script: &str) -> Result<bool, SmtError> {
    let message = match z3.eval(&format!(
        "(push)\n{script}(get-info :reason-unknown)\n(pop)\n"
    )) {
        Ok(output) => {
            let mut lines = output.lines().map(str::trim).filter(|l| !l.is_empty());
            let verdict = lines.next();
            let reason = lines
                .next()
                .and_then(|l| l.strip_prefix("(:reason-unknown \""))
                .and_then(|l| l.strip_suffix("\")"));
            match (verdict, reason, lines.next()) {
                (Some("unsat"), Some(_), None) => return Ok(true),
                (Some("sat"), Some(_), None) => return Ok(false),
                // The resource limit is the only cancellation a query has, and Z3 reports
                // reaching it as `canceled`.
                (Some("unknown"), Some("canceled"), None) => {
                    return Err(SmtError::Unknown(Undecided::ResourceLimit));
                }
                (Some("unknown"), Some(reason), None) => {
                    return Err(SmtError::Unknown(Undecided::Incomplete(reason.to_string())));
                }
                _ => output,
            }
        }
        Err(message) => message,
    };
    z3.reset();
    Err(SmtError::SolverError { message })
}

/// The resource limit of one `check-sat`, in Z3's deterministic resource units (`:rlimit`).
/// The largest query the test suite raised, when this limit was set, used under 500; a query
/// past the limit answers `unknown`.
pub(crate) const RLIMIT: u64 = 1_000_000;

/// The state every SMT query of one typing run shares, held by the run's [`Solver`]
/// ([`with_smt`]) and dropped with it.
pub(crate) struct Smt {
    /// The context each query builds its s-expressions in. Its arena interns every atom and
    /// list once, so later queries of the run reuse what earlier ones built.
    sexprs: Context,
    /// The Z3 context that decides each query ([`decide`]).
    z3: Z3Context,
}

impl Smt {
    fn new() -> Self {
        Smt {
            sexprs: ContextBuilder::new()
                .without_solver()
                .build()
                .expect("a context without a solver spawns no process, which is all that can fail"),
            z3: Z3Context::new(),
        }
    }
}

/// Run `f` against `solver`'s SMT state, which the run's first query creates.
///
/// The state is taken out of the solver for the call, since `f` needs both mutably. A query
/// does not raise another query, so no call nests inside `f`.
fn with_smt<T>(solver: &mut Solver, f: impl FnOnce(&mut Solver, &mut Smt) -> T) -> T {
    let mut smt = solver.smt.take().unwrap_or_else(|| Box::new(Smt::new()));
    let out = f(solver, &mut smt);
    debug_assert!(solver.smt.is_none(), "an SMT query nested inside another");
    solver.smt = Some(smt);
    out
}

/// A Z3 context that evaluates SMT-LIB text (`Z3_eval_smtlib2_string`).
struct Z3Context(z3_sys::Z3_context);

impl Z3Context {
    fn new() -> Self {
        // SAFETY: a fresh config is passed to a fresh context and deleted after; the context
        // reports errors through its error code once the handler is cleared.
        unsafe {
            let config = z3_sys::Z3_mk_config().expect("Z3 allocates a config");
            let context = z3_sys::Z3_mk_context_rc(config).expect("Z3 allocates a context");
            z3_sys::Z3_del_config(config);
            z3_sys::Z3_set_error_handler(context, None);
            let z3 = Z3Context(context);
            z3.reset();
            z3
        }
    }

    /// Clear every scope, declaration and assertion, and set the per-query resource limit.
    fn reset(&self) {
        self.eval(&format!("(reset)\n(set-option :rlimit {RLIMIT})\n"))
            .expect("Z3 accepts a reset and a resource limit");
    }

    /// Z3's output for `script`, or its error message.
    fn eval(&self, script: &str) -> Result<String, String> {
        let script = std::ffi::CString::new(script).expect("a rendered script has no NUL");
        // SAFETY: the context is live and has one owner; the returned string is Z3's
        // and valid until the next call on the context, so it is copied before returning.
        unsafe {
            let output = z3_sys::Z3_eval_smtlib2_string(self.0, script.as_ptr());
            let code = z3_sys::Z3_get_error_code(self.0);
            let text = if output.is_null() {
                String::new()
            } else {
                std::ffi::CStr::from_ptr(output)
                    .to_string_lossy()
                    .into_owned()
            };
            if code != z3_sys::ErrorCode::Ok {
                let message = std::ffi::CStr::from_ptr(z3_sys::Z3_get_error_msg(self.0, code));
                return Err(format!("{} {text}", message.to_string_lossy()));
            }
            if text.contains("(error") {
                return Err(text);
            }
            Ok(text)
        }
    }
}

impl Drop for Z3Context {
    fn drop(&mut self) {
        // SAFETY: the context is deleted once, by its only owner.
        unsafe { z3_sys::Z3_del_context(self.0) }
    }
}

/// The SMT sort a [`Sort`] declares its constants at: every integral sort is SMT `Int`.
#[derive(Debug, Clone, PartialEq, Eq)]
enum SmtSort {
    Bool,
    Int,
    String,
    Uninterpreted,
}

impl SmtSort {
    fn of(sort: &Sort) -> Self {
        match sort {
            Sort::Bool => SmtSort::Bool,
            Sort::Int | Sort::UInt | Sort::UIntRange(_) | Sort::TagSet(_) => SmtSort::Int,
            Sort::String => SmtSort::String,
            Sort::Uninterpreted => SmtSort::Uninterpreted,
        }
    }

    fn of_literal(lit: &Lit) -> Option<Self> {
        match lit {
            Lit::Bool(_) => Some(Self::Bool),
            Lit::Int(_) => Some(Self::Int),
            Lit::String(_) => Some(Self::String),
            Lit::Unit => None,
        }
    }
}

/// One constant a query declares.
struct Decl {
    symbol: String,
    sort: Sort,
    /// Whether the sort's constraint ([`Sort::membership`]) is asserted with the declaration.
    /// A constant on a path through a constructor's payload is not: the constraint is an
    /// assumption under the constructor's tag ("Nominal values").
    constrained: bool,
}

/// Translation from a refinement predicate to an s-expression, plus the constant
/// declarations the result depends on.
///
/// `Context` is borrowed immutably: building s-expressions is pure. The commands
/// declaring the constants are built afterwards, by [`script`], from `decls`.
struct Encode<'a> {
    ctx: &'a Context,
    /// The scope consulted for each free name met while translating.
    scope: &'a dyn ScopeEnv,
    /// The type the query's subject is refined at. What
    /// [`REFINEMENT_BINDER`](crate::ccl::REFINEMENT_BINDER) is typed by, and so
    /// what a read through it is typed by.
    base: &'a Type,
    /// The path the subject of the predicate being translated addresses. `None`
    /// while translating `lhs`/`rhs`, whose subject is the query's own; `Some(p)`
    /// while translating the refinements carried by the type at `p`, whose subject
    /// is that value.
    subject: Option<Path>,
    /// Leaves encoded so far, keyed by [`Path`] so that one leaf is one SMT
    /// constant across both sides of the query.
    vars: HashMap<Path, SExpr>,
    /// Identity of a variant tag across all closed variant types in the query.
    variant_tags: HashMap<FieldKey, usize>,
    /// The paths whose types have already been read for assumptions. Separate
    /// from `vars` because a path with no constant of its own still carries
    /// refinements — a product's own predicate reads its fields — and because a
    /// refinement mentioning the value it rides must not send the walk back
    /// through it.
    assumed: HashSet<Path>,
    /// One per entry of `vars`, and one per atom [`Encode::claim`] abstracted, in declaration
    /// order.
    decls: Vec<Decl>,
    /// The SMT sort of each constant declared so far, for [`Encode::smt_sort_of`].
    constant_sorts: HashMap<SExpr, SmtSort>,
    /// The checked lookups read so far, each the root of [`Root::Lookup`] paths.
    atoms: Vec<TypedExpr>,
    /// `Γ`: what the scope claims about the leaves met so far, in the order they
    /// were met. Collected as translation goes rather than up front, because a
    /// leaf is only known to be part of the query once a predicate reads it.
    assumptions: Vec<SExpr>,
}

impl<'a> Encode<'a> {
    fn new(ctx: &'a Context, scope: &'a dyn ScopeEnv, base: &'a Type) -> Self {
        Encode {
            ctx,
            scope,
            base,
            subject: None,
            vars: HashMap::new(),
            variant_tags: HashMap::new(),
            assumed: HashSet::new(),
            decls: Vec::new(),
            constant_sorts: HashMap::new(),
            atoms: Vec::new(),
            assumptions: Vec::new(),
        }
    }

    /// The path `e` addresses, rooted at a name or at a checked lookup ([`Root::Lookup`]).
    fn path_of(&mut self, e: &TypedExpr) -> Option<Path> {
        let atoms = &mut self.atoms;
        Path::of_with(e, &mut |term| {
            let TypedExprNode::Apply { function, argument } = &term.node else {
                return None;
            };
            if !matches!(
                function.node,
                TypedExprNode::Builtin(Builtin::LookupChecked)
            ) || !type_may_state(argument)
                || reads_an_element(argument)
            {
                return None;
            }
            let index = match atoms
                .iter()
                .position(|atom| crate::ccl::ty::eq_term_modulo_ty_slots(atom, term))
            {
                Some(index) => index,
                None => {
                    atoms.push(term.clone_preserving_ids());
                    atoms.len() - 1
                }
            };
            Some(Root::Lookup(index))
        })
    }

    /// `⋀Γ ∧ ⋀lhs ∧ ¬(⋀rhs ∧ 𝑡)` — unsatisfiable exactly when the entailment holds, where
    /// `𝑡` is the subject's membership in `target` ([`smt_sub_at`]), or `true` without one.
    fn query(
        &mut self,
        solver: &mut Solver,
        target: Option<&Type>,
        lhs: &[Refinement],
        assumed: &[Refinement],
        rhs: &[Refinement],
    ) -> Result<SExpr, SmtError> {
        self.declare_subject(solver, lhs, rhs)?;
        let mut conjuncts: Vec<SExpr> = lhs
            .iter()
            .map(|r| self.claim(solver, &r.predicate))
            .collect();
        conjuncts.extend(self.antecedent(solver, assumed));
        for fact in self.scope.facts() {
            let fact = self.claim(solver, &fact);
            self.assumptions.push(fact);
        }
        let mut goals = self.conjuncts(solver, rhs)?;
        if let Some(target) = target {
            goals.extend(self.target_membership(target, lhs, rhs)?);
        }
        let goal = self.ctx.not(self.ctx.and_many(goals));
        // Gathered after both sides are translated: `Γ` covers a binder first met
        // in the goal as much as one the antecedent mentions.
        conjuncts.append(&mut self.assumptions);
        conjuncts.push(goal);
        Ok(self.ctx.and_many(conjuncts))
    }

    /// The constraint putting the query's subject in `target`, or `None` when its sort
    /// constrains nothing. The subject is a constant of `base`'s SMT sort, so a `target`
    /// encoded at another one, or at none, has no membership to state about it.
    fn target_membership(
        &self,
        target: &Type,
        lhs: &[Refinement],
        rhs: &[Refinement],
    ) -> Result<Option<SExpr>, SmtError> {
        let fails = |message: String| {
            let body = lhs
                .first()
                .or_else(|| rhs.first())
                .expect("smt_sub_at queries only a refined side");
            SmtError::Encoding {
                body: body.clone(),
                message,
            }
        };
        let integral = |sort: &Sort| matches!(sort, Sort::Int | Sort::UInt | Sort::UIntRange(_));
        match (self.sort(self.base), self.sort(target)) {
            (Some(from), Some(to)) if integral(&from) && integral(&to) => {
                let subject = self.vars[&Path::subject()];
                Ok(to.membership(subject, self.ctx))
            }
            _ => Err(fails(format!(
                "the refined base {} and the demanded base {target} share no SMT sort",
                self.base
            ))),
        }
    }

    /// Declare the constant the query's subject denotes.
    ///
    /// A scalar base is one constant, declared here so that its sort comes from
    /// the base rather than from whatever a predicate's occurrence of `__elem`
    /// happens to be typed at.
    ///
    /// A product, nominal or closed variant base declares nothing: it has no sort, and a
    /// predicate reaches its scalars by projection, a nominal value's or a variant's tag among
    /// them, so each such path is declared where it is read ([`Encode::leaf`]). A base that is
    /// none of these defeats every predicate about it, so the first body reports it rather than
    /// each one failing on its own mention.
    fn declare_subject(
        &mut self,
        solver: &mut Solver,
        lhs: &[Refinement],
        rhs: &[Refinement],
    ) -> Result<(), SmtError> {
        match self.sort(self.base) {
            Some(sort) => {
                self.declare(solver, Path::subject(), sort);
                Ok(())
            }
            None if matches!(
                self.base.peel_refinements(),
                Type::Record(_)
                    | Type::Tuple(_)
                    | Type::Nominal(..)
                    | Type::Variant(_, Openness::Closed)
            ) =>
            {
                Ok(())
            }
            None => {
                let body = lhs
                    .first()
                    .or_else(|| rhs.first())
                    .expect("smt_sub queries only a non-empty demand");
                Err(SmtError::Encoding {
                    body: body.clone(),
                    message: format!("the refined base {} has no SMT sort", self.base),
                })
            }
        }
    }

    /// Assume everything the types along `path` claim, prefix by prefix.
    ///
    /// A refinement on a product states its predicate about the product, so the
    /// fact that `x.b` is `3` can be written on `x` (`{{b: Int} | __elem.b == 3}`)
    /// as much as on its `b` field (`{b: Int@3}`). Visiting every prefix and not
    /// the leaf alone is what makes those two spellings one assumption.
    fn assume_along(&mut self, solver: &mut Solver, path: &Path) {
        for len in 0..=path.keys.len() {
            let prefix = Path {
                root: path.root.clone(),
                keys: path.keys[..len].to_vec(),
            };
            // Marked before its refinements are translated, so a predicate reading
            // the value it rides terminates rather than re-entering here.
            if !self.assumed.insert(prefix.clone()) {
                continue;
            }
            let Some(ty) = self.path_type(solver, &prefix) else {
                continue;
            };
            // A prefix whose guard has no encoding assumes nothing: its refinements hold only
            // under that guard, and assuming them bare is unsound ("Nominal values").
            let Ok(guard) = self.payload_guard(solver, &prefix) else {
                continue;
            };
            let start = self.assumptions.len();
            self.assume_refinements(solver, &prefix, &ty);
            if let Some(guard) = guard {
                for assumption in &mut self.assumptions[start..] {
                    *assumption = self.ctx.imp(guard, *assumption);
                }
            }
        }
    }

    /// The condition under which what the types along `path` state holds: for each
    /// constructor payload `path` reads through, that its value's tag is that constructor's
    /// ("Nominal values"). `Ok(None)` for a path that reads through no payload. `Err` when a
    /// payload's value has no constructor tag to state the condition on.
    fn payload_guard(&mut self, solver: &mut Solver, path: &Path) -> Result<Option<SExpr>, String> {
        let mut guards = Vec::new();
        for (i, key) in path.keys.iter().enumerate() {
            let value = Path {
                root: path.root.clone(),
                keys: path.keys[..i].to_vec(),
            };
            let position = match key {
                Key::Payload(ctor) => self
                    .path_type(solver, &value)
                    .and_then(|ty| ctor_position(&ty, ctor))
                    .ok_or_else(|| format!("{value} has no constructor `{ctor}`"))?,
                Key::VariantPayload(tag) => self.variant_tag_id(tag),
                _ => continue,
            };
            let tag = self.tag(solver, value)?;
            guards.push(self.ctx.eq(tag, self.ctx.numeral(position)));
        }
        Ok((!guards.is_empty()).then(|| self.ctx.and_many(guards)))
    }

    fn variant_tag_id(&mut self, tag: &FieldKey) -> usize {
        let next = self.variant_tags.len();
        *self.variant_tags.entry(tag.clone()).or_insert(next)
    }

    /// The constant for the tag of the nominal or closed variant value at `value`.
    fn tag(&mut self, solver: &mut Solver, value: Path) -> Result<SExpr, String> {
        let tag = value.then(Key::Tag);
        if let Some(e) = self.vars.get(&tag) {
            return Ok(*e);
        }
        if let Some(ty) = self.path_type(solver, &value)
            && let Type::Variant(arms, Openness::Closed) = ty.peel_refinements()
        {
            let tags = arms
                .iter()
                .map(|(tag, _)| self.variant_tag_id(tag))
                .collect();
            let leaf = self.declare(solver, tag.clone(), Sort::TagSet(tags));
            self.assume_along(solver, &tag);
            return Ok(leaf);
        }
        let ty = self
            .path_type(solver, &tag)
            .ok_or_else(|| format!("{value} has no SMT tag encoding"))?;
        self.leaf_at(solver, tag, &ty)
    }

    /// Record what the type at `path` claims about it: each refinement that type
    /// carries, restated about `path` rather than about the query's subject.
    ///
    /// A refinement predicate is written about the value it rides, so translating
    /// these bodies makes `path` the subject: a bare `__elem` in one of them lands
    /// on the constant just declared, and a read through it lands on a path through
    /// that one. Restoring on the way out is what keeps a nested mention from
    /// leaving this value standing in for the query's subject.
    ///
    /// A body outside the fragment is dropped rather than reported. An assumption
    /// left out only weakens the antecedent, and a query the encoding can
    /// otherwise translate must not fail because of what else is in scope.
    fn assume_refinements(&mut self, solver: &mut Solver, path: &Path, ty: &Type) {
        let enclosing = self.subject.replace(path.clone());
        for r in ty.refinements() {
            let e = self.claim(solver, &r.predicate);
            self.assumptions.push(e);
        }
        self.subject = enclosing;
    }

    /// A `Bool` term that the query assumes, with each atom outside the fragment a fresh
    /// constant ("Antecedents outside the fragment"). The logical connectives are read
    /// through, so an atom the encoding has no rule for costs only itself.
    fn claim(&mut self, solver: &mut Solver, e: &TypedExpr) -> SExpr {
        crate::util::ensure_sufficient_stack(|| {
            match &e.node {
                TypedExprNode::UnaryOp(op, operand, _) if op.unrefined() == UnaryOpKind::Not => {
                    let operand = self.claim(solver, operand);
                    return self.ctx.not(operand);
                }
                TypedExprNode::BinOp {
                    left, op, right, ..
                } if matches!(op.unrefined(), BinOpKind::BoolLogic(_)) => {
                    let (l, r) = (self.claim(solver, left), self.claim(solver, right));
                    return self
                        .binop(*op, left, right, l, r)
                        .expect("a logical connective has an encoding");
                }
                _ => {}
            }
            match self.proposition(solver, e) {
                Ok(encoded) => encoded,
                Err(message) => {
                    log::debug!("abstracting an antecedent atom: {message}");
                    let symbol = format!("v!{}", self.decls.len());
                    let atom = self.ctx.atom(symbol.as_str());
                    self.decls.push(Decl {
                        symbol,
                        sort: Sort::Bool,
                        constrained: true,
                    });
                    atom
                }
            }
        })
    }

    /// One s-expression per refinement. [`Encode::expr`] reports the part it
    /// could not translate; this is where the body carrying it is known.
    /// A guarded bound's guard, as the query assumes it ([`smt_sub_guarded`]). A body outside
    /// the fragment is dropped, as [`assume_refinements`](Self::assume_refinements) drops one:
    /// an antecedent left out only weakens it, so a goal the rest proves is still proven.
    ///
    /// A body that fails can do so after it declared a leaf or gathered an assumption, so the
    /// encoder's state is put back as it was before that body: nothing a dropped body met
    /// reaches the query.
    fn antecedent(&mut self, solver: &mut Solver, refs: &[Refinement]) -> Vec<SExpr> {
        refs.iter()
            .filter_map(|r| {
                let (vars, assumed) = (self.vars.clone(), self.assumed.clone());
                let (decls, assumptions) = (self.decls.len(), self.assumptions.len());
                let encoded = self.proposition(solver, &r.predicate);
                if encoded.is_err() {
                    self.vars = vars;
                    self.assumed = assumed;
                    self.decls.truncate(decls);
                    self.assumptions.truncate(assumptions);
                }
                encoded.ok()
            })
            .collect()
    }

    fn conjuncts(
        &mut self,
        solver: &mut Solver,
        refs: &[Refinement],
    ) -> Result<Vec<SExpr>, SmtError> {
        refs.iter()
            .map(|r| {
                self.proposition(solver, &r.predicate)
                    .map_err(|message| SmtError::Encoding {
                        body: r.clone(),
                        message,
                    })
            })
            .collect()
    }

    /// The SMT sort a Cambra type is encoded at, or `None` outside the fragment.
    ///
    /// The sort a name is declared at carries the constraint pinning it to the
    /// Cambra type. [`Sort::declare`] asserts the lower and upper bounds for `UInt` and
    /// `UIntRange`.
    fn sort(&self, ty: &Type) -> Option<Sort> {
        match ty.peel_refinements() {
            Type::Base(BaseType::Int) => Some(Sort::Int),
            Type::Base(BaseType::UInt) => Some(Sort::UInt),
            Type::UIntRange(n) => Some(Sort::UIntRange(*n)),
            Type::Base(BaseType::Bool) => Some(Sort::Bool),
            Type::Base(BaseType::String) => Some(Sort::String),
            Type::History { .. } => self.sort(ty.history_parts()?.1),
            Type::Infer(_) => Some(Sort::Uninterpreted),
            _ => None,
        }
    }

    /// A predicate term as an s-expression, or a description of the part with no
    /// encoding. The caller pairs that description with the body it came from.
    fn expr(&mut self, solver: &mut Solver, e: &TypedExpr) -> Result<SExpr, String> {
        crate::util::ensure_sufficient_stack(|| {
            if let Some(equal) = self.structural_equality(solver, e) {
                return equal;
            }
            match &e.node {
                TypedExprNode::Lit(Lit::Int(n)) => Ok(self.numeral(n)),
                TypedExprNode::Lit(Lit::Bool(b)) => Ok(if *b {
                    self.ctx.true_()
                } else {
                    self.ctx.false_()
                }),
                TypedExprNode::Lit(Lit::String(s)) => Ok(self.string_literal(s)),
                // On its defined inputs int_to_uint preserves the integer.
                // Leave its partiality unasserted; treating a negative argument
                // as another integer only weakens facts about its result.
                TypedExprNode::Apply { function, argument }
                    if matches!(function.node, TypedExprNode::Builtin(Builtin::IntToUint)) =>
                {
                    let encoded = self.expr(solver, argument)?;
                    self.settled_operand(e, argument, encoded)?;
                    Ok(encoded)
                }
                // Both operands are SMT `Int`s, so the relation between an `Int` and a `UInt`
                // is the solver's `=`.
                TypedExprNode::Apply { function, argument }
                    if matches!(function.node, TypedExprNode::Builtin(Builtin::IntEqUint)) =>
                {
                    let TypedExprNode::Tuple(operands) = &argument.node else {
                        return Err(unencodable(e));
                    };
                    let [int, uint] = operands.as_slice() else {
                        return Err(unencodable(e));
                    };
                    let (int, uint) = (self.expr(solver, int)?, self.expr(solver, uint)?);
                    Ok(self.ctx.eq(int, uint))
                }
                TypedExprNode::Apply {
                    argument: key,
                    function,
                } if let TypedExprNode::Apply {
                    argument: collection,
                    function: contains,
                } = &function.node
                    && matches!(
                        contains.node,
                        TypedExprNode::Builtin(Builtin::CollectionContains)
                    ) =>
                {
                    if image_contains_at_a_read(solver, self.scope, collection, key) {
                        return Ok(self.ctx.true_());
                    }
                    let bindings = self.scope.literal_bindings();
                    let elements =
                        literal_image(solver, collection, &bindings).ok_or_else(|| {
                            format!(
                                "the image of {} is not available as a literal",
                                symbolic(collection)
                            )
                        })?;
                    let encoded_key = self.expr(solver, key)?;
                    let sort = self
                        .smt_sort_of(key, encoded_key)
                        .ok_or_else(|| unencodable(e))?;
                    let mut choices = Vec::new();
                    for element in elements {
                        let element =
                            resolve_literal(element, &bindings).ok_or_else(|| unencodable(e))?;
                        if !matches!(element.node, TypedExprNode::Lit(_)) {
                            return Err(unencodable(e));
                        }
                        let value = self.expr(solver, element)?;
                        if self.smt_sort_of(element, value).as_ref() != Some(&sort) {
                            return Err(unencodable(e));
                        }
                        choices.push(self.ctx.eq(encoded_key, value));
                    }
                    Ok(if choices.is_empty() {
                        self.ctx.false_()
                    } else {
                        self.ctx.or_many(choices)
                    })
                }
                // Which constructor built a nominal value: its tag ("Nominal values").
                TypedExprNode::Apply { function, argument }
                    if matches!(function.node, TypedExprNode::Builtin(Builtin::CtorIs(_))) =>
                {
                    let TypedExprNode::Builtin(Builtin::CtorIs(c)) = &function.node else {
                        unreachable!("the guard matched `ctor_is`")
                    };
                    // A constructor term states which constructor built it.
                    if let TypedExprNode::NominalCtor { ctor, .. } = &argument.node {
                        return Ok(if *ctor == c.ctor {
                            self.ctx.true_()
                        } else {
                            self.ctx.false_()
                        });
                    }
                    let value = self.path_of(argument).ok_or_else(|| unencodable(e))?;
                    let value = self.reroot(value);
                    let tag = self.tag(solver, value)?;
                    Ok(self.ctx.eq(tag, self.ctx.numeral(c.index())))
                }
                // A name, or a read through one: a field, a position or a constructor's payload.
                // Each addresses a leaf of the value the root denotes, and the path is what names
                // that leaf. An `Apply` that is not such a chain addresses no leaf and falls
                // through.
                TypedExprNode::Var(_) | TypedExprNode::Apply { .. } => match self.path_of(e) {
                    Some(path) => self.leaf(solver, path, &e.ty),
                    None => Err(unencodable(e)),
                },
                TypedExprNode::Member { key, domain, .. } => self.member(solver, key, domain),
                TypedExprNode::UnaryOp(op, inner, _) => {
                    let operand = self.expr(solver, inner)?;
                    self.settled_operand(e, inner, operand)?;
                    let want = match op.unrefined() {
                        UnaryOpKind::Neg => SmtSort::Int,
                        _ => SmtSort::Bool,
                    };
                    self.operand_of_sort(e, inner, operand, want)?;
                    // `^not` computes what `not` computes, as a binary `^` sibling does.
                    Ok(match op.unrefined() {
                        UnaryOpKind::Neg => self.ctx.negate(operand),
                        UnaryOpKind::Not => self.ctx.not(operand),
                        UnaryOpKind::NotRefined => {
                            unreachable!("`unrefined` answers no `NotRefined`")
                        }
                    })
                }
                TypedExprNode::BinOp {
                    left, op, right, ..
                } => {
                    let (l, r) = (self.expr(solver, left)?, self.expr(solver, right)?);
                    // The encoding supports equality on strings and unsolved types.
                    if !matches!(
                        op.logical_form().unrefined(),
                        BinOpKind::Compare(CompareKind::Equals | CompareKind::NotEquals)
                    ) {
                        self.settled_operand(e, left, l)?;
                        self.settled_operand(e, right, r)?;
                    }
                    // Arithmetic and order are on `Int`, and the connectives on `Bool`.
                    let want = match op.unrefined() {
                        BinOpKind::Arithmetic(_)
                        | BinOpKind::Compare(
                            CompareKind::Less
                            | CompareKind::LessOrEq
                            | CompareKind::Greater
                            | CompareKind::GreaterOrEq,
                        ) => Some(SmtSort::Int),
                        BinOpKind::BoolLogic(_) => Some(SmtSort::Bool),
                        _ => None,
                    };
                    if let Some(want) = want {
                        self.operand_of_sort(e, left, l, want.clone())?;
                        self.operand_of_sort(e, right, r, want)?;
                    }
                    if let BinOpKind::Compare(_) = op.unrefined()
                        && let (Some(ls), Some(rs)) =
                            (self.smt_sort_of(left, l), self.smt_sort_of(right, r))
                        && ls != rs
                    {
                        return Err(format!(
                            "{} compares an SMT {ls:?} with an SMT {rs:?}",
                            symbolic(e)
                        ));
                    }
                    self.binop(*op, left, right, l, r)
                }
                _ => Err(unencodable(e)),
            }
        })
    }

    /// State membership in a settled domain, without consulting a domain
    /// variable's current bounds. Lookup proof delivery constrains the key
    /// against the actual domain; this encoding gives later checks the same
    /// membership proposition.
    fn member(
        &mut self,
        solver: &mut Solver,
        key: &TypedExpr,
        domain: &Type,
    ) -> Result<SExpr, String> {
        if key.ty == *domain
            && !matches!(
                domain.peel_refinements(),
                Type::Infer(_) | Type::Hole | Type::Undetermined(_)
            )
        {
            return Ok(self.ctx.true_());
        }
        let mut conjuncts = Vec::new();
        match domain.peel_refinements() {
            Type::UIntRange(n)
                if matches!(
                    key.ty.peel_refinements(),
                    Type::Base(BaseType::UInt) | Type::UIntRange(_)
                ) =>
            {
                let k = self.expr(solver, key)?;
                self.settled_operand(key, key, k)?;
                conjuncts.push(self.ctx.gte(k, self.numeral(&Int::small(0))));
                conjuncts.push(self.ctx.lt(k, self.numeral(&Int::from(*n))));
            }
            base if key.ty.peel_refinements() == base
                && !matches!(base, Type::Infer(_) | Type::Hole | Type::Undetermined(_)) => {}
            other => return Err(format!("the domain {other} has no membership encoding")),
        }
        for r in domain.refinements() {
            if crate::ccl::subst::free_elem_indices(&r.predicate)
                .iter()
                .any(|&up| up != 0)
                || !crate::ccl::subst::free_elem_indices(key).is_empty()
            {
                return Err(format!(
                    "membership in {domain} reads an outer refinement element"
                ));
            }
            let stated =
                crate::ccl::subst::Subst::discharge(Name::elem(), key.clone_preserving_ids())
                    .copying(crate::ccl::Ids::Kept)
                    .apply_expr_in(solver, &r.predicate);
            conjuncts.push(self.proposition(solver, &stated)?);
        }
        Ok(if conjuncts.is_empty() {
            self.ctx.true_()
        } else {
            self.ctx.and_many(conjuncts)
        })
    }

    /// `𝑙 == 𝑟` or `𝑙 != 𝑟` for two paths to a product, nominal value or variant, which have no
    /// sort: equal reads at every leaf ([`Encode::paths_equal`]). `None` for any other term.
    fn structural_equality(
        &mut self,
        solver: &mut Solver,
        e: &TypedExpr,
    ) -> Option<Result<SExpr, String>> {
        let TypedExprNode::BinOp {
            left, op, right, ..
        } = &e.node
        else {
            return None;
        };
        let negated = match op.logical_form().unrefined() {
            BinOpKind::Compare(CompareKind::Equals) => false,
            BinOpKind::Compare(CompareKind::NotEquals) => true,
            _ => return None,
        };
        if let Some(equal) = self.literal_equality(solver, left, right) {
            return Some(equal.map(|equal| if negated { self.ctx.not(equal) } else { equal }));
        }
        let (l, r) = (self.path_of(left)?, self.path_of(right)?);
        let (l, r) = (self.reroot(l), self.reroot(r));
        let ty = self
            .path_type(solver, &l)
            .or_else(|| self.path_type(solver, &r))?;
        if !matches!(
            ty.peel_refinements(),
            Type::Record(_)
                | Type::Tuple(_)
                | Type::Nominal(..)
                | Type::Variant(_, Openness::Closed)
        ) {
            return None;
        }
        Some(
            self.paths_equal(solver, &l, &r, &ty)
                .map(|equal| if negated { self.ctx.not(equal) } else { equal }),
        )
    }

    /// `𝑙 == 𝑟` where one side is a record or tuple built in place: the other side's read of each
    /// component equals that component. Inlining writes such a literal where a predicate named a
    /// parameter. `None` when neither side is one.
    fn literal_equality(
        &mut self,
        solver: &mut Solver,
        left: &TypedExpr,
        right: &TypedExpr,
    ) -> Option<Result<SExpr, String>> {
        let is_literal =
            |e: &TypedExpr| matches!(e.node, TypedExprNode::Record(_) | TypedExprNode::Tuple(_));
        let (literal, other) = match (is_literal(left), is_literal(right)) {
            (_, true) => (right, left),
            (true, false) => (left, right),
            (false, false) => return None,
        };
        let components: Vec<(ProjKey, &TypedExpr)> = match &literal.node {
            TypedExprNode::Record(entries) => entries
                .iter()
                .map(|entry| (ProjKey::Field(entry.label.clone()), &entry.value))
                .collect(),
            TypedExprNode::Tuple(elems) => elems
                .iter()
                .enumerate()
                .map(|(i, elem)| (ProjKey::Index(i), elem))
                .collect(),
            _ => unreachable!("matched a record or tuple above"),
        };
        let mut conjuncts = vec![self.ctx.true_()];
        for (key, component) in components {
            let read = match literal_component(other, &key) {
                Some(read) => read.clone_preserving_ids(),
                None => TypedExpr::throwaway(TypedExprNode::Apply {
                    function: Box::new(
                        TypedExpr::throwaway(TypedExprNode::Proj(key))
                            .with_ty(Type::fun(other.ty.clone(), component.ty.clone())),
                    ),
                    argument: Box::new(other.clone_preserving_ids()),
                })
                .with_ty(component.ty.clone()),
            };
            let equal = TypedExpr::throwaway(TypedExprNode::BinOp {
                left: Box::new(read),
                op: BinOpKind::Compare(CompareKind::Equals),
                right: Box::new(component.clone_preserving_ids()),
                obligation: crate::ccl::expr::CallObligation::default(),
            })
            .with_ty(Type::Base(BaseType::Bool));
            match self.expr(solver, &equal) {
                Ok(equal) => conjuncts.push(equal),
                Err(e) => return Some(Err(e)),
            }
        }
        Some(Ok(self.ctx.and_many(conjuncts)))
    }

    /// That the values at the paths `l` and `r`, both of type `ty`, are equal: a product's
    /// components pairwise, a nominal or variant value's tags and, under each tag, that constructor's
    /// payloads, and a scalar's constants. Lowering refuses a declaration that reaches itself
    /// through its constructors, so the recursion ends.
    fn paths_equal(
        &mut self,
        solver: &mut Solver,
        l: &Path,
        r: &Path,
        ty: &Type,
    ) -> Result<SExpr, String> {
        let components: Vec<(Key, Type)> = match ty.peel_refinements() {
            Type::Record(fields) => fields
                .iter()
                .map(|(name, ty)| (Key::Proj(ProjKey::Field(name.clone())), ty.clone()))
                .collect(),
            Type::Tuple(elems) => elems
                .iter()
                .enumerate()
                .map(|(i, ty)| (Key::Proj(ProjKey::Index(i)), ty.clone()))
                .collect(),
            Type::Nominal(decl, args) => {
                let (lt, rt) = (self.tag(solver, l.clone())?, self.tag(solver, r.clone())?);
                let mut conjuncts = vec![self.ctx.eq(lt, rt)];
                for (position, ctor) in decl.body().ctors.iter().enumerate() {
                    if ctor.params.is_empty() {
                        continue;
                    }
                    let key = Key::Payload(ctor.name.clone());
                    let payload = decl.instantiate(solver, &ctor.destructured(), args);
                    let equal =
                        self.paths_equal(solver, &l.then(key.clone()), &r.then(key), &payload)?;
                    let built = self.ctx.eq(lt, self.ctx.numeral(position));
                    conjuncts.push(self.ctx.imp(built, equal));
                }
                return Ok(self.ctx.and_many(conjuncts));
            }
            Type::Variant(_, _) => {
                let (Some(left_ty), Some(right_ty)) =
                    (self.path_type(solver, l), self.path_type(solver, r))
                else {
                    return Err(format!("{l} == {r} has an unresolved variant type"));
                };
                let (Type::Variant(left, Openness::Closed), Type::Variant(right, Openness::Closed)) =
                    (left_ty.peel_refinements(), right_ty.peel_refinements())
                else {
                    return Err(format!("{l} == {r} compares non-closed variant types"));
                };
                let (lt, rt) = (self.tag(solver, l.clone())?, self.tag(solver, r.clone())?);
                let mut conjuncts = vec![self.ctx.eq(lt, rt)];
                for (tag, payload) in left {
                    if !right.iter().any(|(other, _)| other == tag) {
                        continue;
                    }
                    let key = Key::VariantPayload(tag.clone());
                    let equal =
                        self.paths_equal(solver, &l.then(key.clone()), &r.then(key), payload)?;
                    let built = self.ctx.eq(lt, self.ctx.numeral(self.variant_tag_id(tag)));
                    conjuncts.push(self.ctx.imp(built, equal));
                }
                return Ok(self.ctx.and_many(conjuncts));
            }
            Type::Base(BaseType::Unit) => {
                if !self
                    .path_type(solver, r)
                    .is_some_and(|ty| ty.peel_refinements() == &Type::Base(BaseType::Unit))
                {
                    return Err(format!("{l} == {r} compares a Unit with another type"));
                }
                self.assume_along(solver, l);
                self.assume_along(solver, r);
                return Ok(self.ctx.true_());
            }
            // Each leaf takes its sort from its own path, so an unsolved variable on one side
            // can sort a leaf whose counterpart is settled.
            _ => {
                let (lv, rv) = (
                    self.leaf_at(solver, l.clone(), ty)?,
                    self.leaf_at(solver, r.clone(), ty)?,
                );
                let (ls, rs) = (&self.constant_sorts[&lv], &self.constant_sorts[&rv]);
                if ls != rs {
                    return Err(format!(
                        "{l} == {r} compares an SMT {ls:?} with an SMT {rs:?}"
                    ));
                }
                return Ok(self.ctx.eq(lv, rv));
            }
        };
        let mut conjuncts = vec![self.ctx.true_()];
        for (key, ty) in components {
            conjuncts.push(self.paths_equal(solver, &l.then(key.clone()), &r.then(key), &ty)?);
        }
        Ok(self.ctx.and_many(conjuncts))
    }

    /// Reject a use of an equality-only operand in another operation.
    fn settled_operand(
        &self,
        term: &TypedExpr,
        operand: &TypedExpr,
        encoded: SExpr,
    ) -> Result<(), String> {
        match self.smt_sort_of(operand, encoded) {
            Some(SmtSort::Uninterpreted) => Err(format!(
                "{} reads {}, whose type is unsolved, as more than a value with equality",
                symbolic(term),
                symbolic(operand)
            )),
            Some(SmtSort::String) => Err(format!(
                "{} uses {} outside string equality",
                symbolic(term),
                symbolic(operand)
            )),
            _ => Ok(()),
        }
    }

    /// Whether `operand`, the encoding of an operand of `term`, can be read at `want`: an
    /// operand whose sort is known and differs has no encoding, rather than a script Z3
    /// rejects.
    fn operand_of_sort(
        &self,
        term: &TypedExpr,
        operand: &TypedExpr,
        encoded: SExpr,
        want: SmtSort,
    ) -> Result<(), String> {
        match self.smt_sort_of(operand, encoded) {
            Some(sort) if sort != want => Err(format!(
                "{} reads {} as an SMT {want:?}, and it is an SMT {sort:?}",
                symbolic(term),
                symbolic(operand)
            )),
            _ => Ok(()),
        }
    }

    /// [`Encode::expr`] for a term in a proposition's position: a refinement body or an
    /// operand of a logical connective. A term whose sort is known and is not `Bool` is not a
    /// proposition, and Z3 would reject the script, so it has no encoding.
    fn proposition(&mut self, solver: &mut Solver, e: &TypedExpr) -> Result<SExpr, String> {
        let encoded = self.expr(solver, e)?;
        self.settled_operand(e, e, encoded)?;
        match self.smt_sort_of(e, encoded) {
            Some(SmtSort::Bool) | None => Ok(encoded),
            Some(_) => Err(format!("{} is not a proposition", symbolic(e))),
        }
    }

    /// The SMT sort of `encoded`, the encoding of `e`, where it is known: a declared constant's,
    /// or a literal's or an operator's.
    fn smt_sort_of(&self, e: &TypedExpr, encoded: SExpr) -> Option<SmtSort> {
        if let Some(sort) = self.constant_sorts.get(&encoded) {
            return Some(sort.clone());
        }
        match &e.node {
            TypedExprNode::Lit(lit) => SmtSort::of_literal(lit),
            TypedExprNode::Member { .. } => Some(SmtSort::Bool),
            TypedExprNode::UnaryOp(op, _, _) => Some(match op.unrefined() {
                UnaryOpKind::Neg => SmtSort::Int,
                _ => SmtSort::Bool,
            }),
            TypedExprNode::BinOp { op, .. } => match op.unrefined() {
                BinOpKind::Arithmetic(_) => Some(SmtSort::Int),
                BinOpKind::Compare(_) | BinOpKind::BoolLogic(_) => Some(SmtSort::Bool),
                _ => None,
            },
            _ => None,
        }
    }

    fn binop(
        &self,
        op: BinOpKind,
        left: &TypedExpr,
        right: &TypedExpr,
        l: SExpr,
        r: SExpr,
    ) -> Result<SExpr, String> {
        let c = self.ctx;
        // A `^` sibling computes what its operator computes and differs only in its result
        // type (`src/ccl/ops.rs`), so both are one SMT operation.
        Ok(match op.logical_form().unrefined() {
            BinOpKind::Arithmetic(ArithmeticKind::Add) => c.plus(l, r),
            BinOpKind::Arithmetic(ArithmeticKind::Sub) => c.sub(l, r),
            // A product stays linear when one factor is a constant.
            BinOpKind::Arithmetic(ArithmeticKind::Mul)
                if is_int_literal(left) || is_int_literal(right) =>
            {
                c.times(l, r)
            }
            BinOpKind::Compare(CompareKind::Equals) => c.eq(l, r),
            BinOpKind::Compare(CompareKind::NotEquals) => c.not(c.eq(l, r)),
            BinOpKind::Compare(CompareKind::Less) => c.lt(l, r),
            BinOpKind::Compare(CompareKind::LessOrEq) => c.lte(l, r),
            BinOpKind::Compare(CompareKind::Greater) => c.gt(l, r),
            BinOpKind::Compare(CompareKind::GreaterOrEq) => c.gte(l, r),
            BinOpKind::BoolLogic(LogicKind::And) => c.and(l, r),
            BinOpKind::BoolLogic(LogicKind::Or) => c.or(l, r),
            BinOpKind::BoolLogic(LogicKind::Xor) => c.xor(l, r),
            BinOpKind::BoolLogic(LogicKind::Nand) => c.not(c.and(l, r)),
            BinOpKind::BoolLogic(LogicKind::Nor) => c.not(c.or(l, r)),
            BinOpKind::BoolLogic(LogicKind::Xnor) => c.eq(l, r),
            // Outside the fragment: a product of two unknowns is nonlinear, and
            // SMT-LIB's `div` is Euclidean rather than floor division, so `//`
            // would encode as something else at a negative divisor. `**` is a
            // repeated product, nonlinear for the reason `*` is, and SMT-LIB has
            // no integer exponentiation to state it with.
            BinOpKind::Arithmetic(
                ArithmeticKind::Mul | ArithmeticKind::FloorDiv | ArithmeticKind::Pow,
            )
            | BinOpKind::Concat => {
                return Err(format!(
                    "{} {} {} has no SMT encoding",
                    symbolic(left),
                    op.sym(),
                    symbolic(right)
                ));
            }
            refined => unreachable!("`unrefined` answers no `{refined:?}`"),
        })
    }

    /// SMT-LIB numerals are non-negative, so a negative literal encodes as a
    /// negation applied to its magnitude.
    /// `n` as an SMT-LIB numeral, of any size: a negative one is the negation of its magnitude,
    /// as SMT-LIB writes no negative numeral.
    fn numeral(&self, n: &Int) -> SExpr {
        let magnitude = self.ctx.atom(n.abs().to_string());
        if n.is_negative() {
            self.ctx.negate(magnitude)
        } else {
            magnitude
        }
    }

    /// Two lowercase hexadecimal digits per UTF-8 byte preserve equality for every string.
    /// Each encoded literal uses only ASCII digits and letters inside its SMT-LIB quotes.
    fn string_literal(&self, value: &str) -> SExpr {
        use std::fmt::Write;
        let mut literal = String::with_capacity(2 * value.len() + 2);
        literal.push('"');
        for byte in value.bytes() {
            write!(&mut literal, "{byte:02x}").expect("writing to a String is infallible");
        }
        literal.push('"');
        self.ctx.atom(literal)
    }

    /// The constant a leaf denotes, minting it on first read.
    ///
    /// The path's own type wins over `ty`, the slot on the term that read it. The
    /// path says what the value is — the subject at `base`, a binder at the type the
    /// scope binds it, a field at the type its product gives it — while the slot
    /// says what the position the read appears in demanded, which mid-emission is
    /// often an unresolved variable. A path type with no sort falls
    /// back to the slot and assumes nothing, on the same footing as a path nothing
    /// settles: declaring the leaf is what the surrounding predicate needs, and the
    /// assumption is the part that can be dropped. A path type that is an unsolved
    /// variable falls back the same way when the slot is settled, since the slot's sort
    /// says more than an uninterpreted one; when neither is settled, the leaf takes
    /// [`Sort::Uninterpreted`].
    fn leaf(&mut self, solver: &mut Solver, path: Path, ty: &Type) -> Result<SExpr, String> {
        let path = self.reroot(path);
        self.leaf_at(solver, path, ty)
    }

    /// [`Encode::leaf`] for a path already in the query's frame ([`Encode::reroot`]).
    fn leaf_at(&mut self, solver: &mut Solver, path: Path, ty: &Type) -> Result<SExpr, String> {
        if let Some(e) = self.vars.get(&path) {
            return Ok(*e);
        }
        let settled = |sort: &Sort| !matches!(sort, Sort::Uninterpreted);
        let path_sort = self
            .path_type(solver, &path)
            .and_then(|bound| self.sort(&bound));
        let path_sort = match path_sort {
            Some(sort) if !settled(&sort) && self.sort(ty).is_some_and(|s| settled(&s)) => None,
            other => other,
        };
        match path_sort {
            Some(sort) => {
                // Declared before the types along the path are read, so a scope
                // whose binders reference each other terminates rather than
                // recurring through this arm.
                let leaf = self.declare(solver, path.clone(), sort);
                self.assume_along(solver, &path);
                Ok(leaf)
            }
            None => {
                let sort = self
                    .sort(ty)
                    .ok_or_else(|| format!("{path} is typed {ty}, which has no SMT sort"))?;
                Ok(self.declare(solver, path, sort))
            }
        }
    }

    /// A path written inside a predicate, rewritten into the frame the query's
    /// constants live in.
    ///
    /// `__elem` addresses the subject of the predicate it appears in, which is the
    /// query's own subject in `lhs`/`rhs` and the value under
    /// [`Encode::assume_refinements`] elsewhere. Splicing the reads onto that
    /// value's path is what makes `__elem.b`, inside the refinement on `x`, the
    /// same leaf as `x.b`.
    fn reroot(&self, path: Path) -> Path {
        match &self.subject {
            Some(subject) if path.rooted_at_subject() => Path {
                root: subject.root.clone(),
                keys: [subject.keys.clone(), path.keys].concat(),
            },
            _ => path,
        }
    }

    /// The type a path denotes: the type its root is bound at, read once per key.
    /// `None` when nothing settles the root, or when a key addresses no field of
    /// what it reads.
    ///
    /// A subject-rooted path reaching here is the *query's* subject —
    /// [`Encode::reroot`] has already replaced any other — so the base is what
    /// types it.
    fn path_type(&self, solver: &mut Solver, path: &Path) -> Option<Type> {
        let mut ty = match &path.root {
            _ if path.rooted_at_subject() => self.base.clone(),
            Root::Name(name) => self.scope.binder_type(solver, name)?,
            Root::Lookup(index) => self.atoms[*index].ty.clone(),
        };
        // A mutable variable mention in a predicate is a *read*, so what the path
        // denotes is the value the history holds and the facts it carries are that
        // value's. Peeled here rather than in
        // [`Type::refinements`](crate::ccl::Type::refinements), whose contract is one
        // layer at this position — `refined(peel(t), refinements(t)) == t`, which
        // `channelize::join_refinements` rebuilds a type by.
        if let Some(value) = ty.mut_value_type() {
            ty = value.clone();
        }
        for key in &path.keys {
            ty = field_type(solver, &ty, key)?;
        }
        Some(ty)
    }

    /// Assign `path` a fresh constant at `sort`.
    ///
    /// The symbol is positional rather than the path's spelling: a [`Name`]'s
    /// identity is not its spelling (two `Unique`s share a `base`), and a spelling
    /// need not be a legal SMT-LIB symbol.
    ///
    /// A constant on a path through a constructor's payload is in its sort only under that
    /// constructor's tag ("Nominal values"), so its sort constraint joins `Γ` guarded.
    fn declare(&mut self, solver: &mut Solver, path: Path, sort: Sort) -> SExpr {
        let symbol = format!("v!{}", self.decls.len());
        let e = self.ctx.atom(symbol.as_str());
        let constrained = !path
            .keys
            .iter()
            .any(|k| matches!(k, Key::Payload(_) | Key::VariantPayload(_)));
        let membership = sort.membership(e, self.ctx);
        self.decls.push(Decl {
            symbol,
            sort,
            constrained,
        });
        self.vars.insert(path.clone(), e);
        self.constant_sorts.insert(
            e,
            SmtSort::of(&self.decls.last().expect("pushed above").sort),
        );
        // A path through a payload always has a guard; one with no encoding leaves the
        // constant outside its sort rather than asserting membership bare.
        if !constrained
            && let Some(membership) = membership
            && let Ok(Some(guard)) = self.payload_guard(solver, &path)
        {
            self.assumptions.push(self.ctx.imp(guard, membership));
        }
        e
    }
}

/// A read at a position in the image's domain supplies a witness for membership.
fn image_contains_at_a_read(
    solver: &mut Solver,
    scope: &dyn ScopeEnv,
    image: &TypedExpr,
    key: &TypedExpr,
) -> bool {
    let facts = scope.facts();
    let mut reads = Vec::new();
    for fact in &facts {
        let TypedExprNode::BinOp {
            left, op, right, ..
        } = &fact.node
        else {
            continue;
        };
        if *op != BinOpKind::Compare(CompareKind::SameValue) {
            continue;
        }
        if let TypedExprNode::Var(name) = &left.node {
            let mut read = right.as_ref().clone_preserving_ids();
            let mut visited = HashSet::new();
            while let TypedExprNode::Var(alias) = &read.node
                && visited.insert(alias.clone())
                && let Some(definition) = scope.definition(alias)
            {
                read = definition.clone_preserving_ids();
            }
            if matches!(&read.node, TypedExprNode::Apply { argument, .. }
                if matches!(argument.node, TypedExprNode::Var(_)))
            {
                reads.push((name, read));
            }
        }
    }
    if reads.is_empty() {
        return false;
    }
    let Some(domain) =
        crate::ccl::infer::solve::value_type(solver, &image.ty).and_then(|ty| ty.domain())
    else {
        return false;
    };
    if domain.holds_type(&|ty| matches!(ty, Type::Hole) || ty.is_unresolved_variable()) {
        return false;
    }
    let expanded = expand_image_operand(solver, scope, key);
    let needed = crate::ccl::ccl_utils::free_names(&expanded);
    for (name, read) in reads {
        if !needed.contains(name) {
            continue;
        }
        let TypedExprNode::Apply {
            argument: position,
            function: source,
        } = &read.node
        else {
            unreachable!("the retained value is a read at a position");
        };
        let Some(read_domain) =
            crate::ccl::infer::solve::value_type(solver, &source.ty).and_then(|ty| ty.domain())
        else {
            continue;
        };
        if !domain.same_with_witnesses(&read_domain) {
            continue;
        }
        let at_position = TypedExpr::throwaway(TypedExprNode::Apply {
            argument: position.copied(crate::ccl::Ids::Kept),
            function: Box::new(image.clone_preserving_ids()),
        });
        let read = expand_image_operand(solver, scope, &read);
        let key_at_position = crate::ccl::subst::Subst::discharge(name, read)
            .copying(crate::ccl::Ids::Kept)
            .apply_expr_in(solver, &expanded);
        let given = crate::ccl::ccl_utils::normal_form_in(solver, &key_at_position);
        let produced = expand_image_operand(solver, scope, &at_position);
        if crate::ccl::ty::eq_term_modulo_ty_slots(&given, &produced) {
            return true;
        }
        if let TypedExprNode::Var(position) = &position.node {
            let bindings = scope.literal_bindings();
            if let Some((source, projections)) = indexed_projection(&given, position)
                && let Some(keys) = project_literal_image(
                    solver, source, &projections, &domain, &bindings,
                )
                && let Some(members) = literal_image(solver, image, &bindings)
                && keys.len() == members.len()
                && keys.into_iter().zip(members).all(|(key, member)| {
                    let (Some(key), Some(member)) = (
                        resolve_literal(key, &bindings),
                        resolve_literal(member, &bindings),
                    ) else {
                        return false;
                    };
                    matches!((&key.node, &member.node), (TypedExprNode::Lit(key), TypedExprNode::Lit(member)) if key == member)
                })
            {
                return true;
            }
        }
    }
    false
}

fn expand_image_operand(solver: &mut Solver, scope: &dyn ScopeEnv, term: &TypedExpr) -> TypedExpr {
    fn visit(scope: &dyn ScopeEnv, term: &mut TypedExpr, active: &mut HashSet<Name>) {
        while let Some(argument) = crate::ccl::infer::solve::collection_rule_argument(term) {
            *term = argument;
        }
        if let TypedExprNode::Var(name) = &term.node
            && let Some(definition) = scope.definition(name)
            && (name.is_anf_temp() || is_literal_binding(&definition))
        {
            let name = name.clone();
            if active.insert(name.clone()) {
                *term = definition.clone_preserving_ids();
                visit(scope, term, active);
                active.remove(&name);
            }
            return;
        }
        term.walk_children_mut(|child| visit(scope, child, active));
    }
    let mut expanded = term.clone_preserving_ids();
    visit(scope, &mut expanded, &mut HashSet::new());
    crate::ccl::ccl_utils::normal_form_in(solver, &expanded)
}

/// Follow transparent aliases without evaluating a mutable read or arbitrary code.
fn resolve_literal<'a>(
    mut e: &'a TypedExpr,
    bindings: &'a LiteralBindings,
) -> Option<&'a TypedExpr> {
    let mut remaining = bindings.len();
    while let TypedExprNode::Var(name) = &e.node {
        remaining = remaining.checked_sub(1)?;
        e = bindings.get(name)?;
    }
    Some(e)
}

/// The product fields a pointwise projection reads, in order. Inlining can expose
/// the projection as a function over an explicit parameter.
fn projection_keys(stage: &TypedExpr) -> Option<Vec<ProjKey>> {
    match &stage.node {
        TypedExprNode::Proj(key) => Some(vec![key.clone()]),
        TypedExprNode::Lambda { params, body } if let [parameter] = params.as_slice() => {
            let path = Path::of(body)?;
            if path.root != Root::Name(parameter.name.clone()) {
                return None;
            }
            path.keys
                .into_iter()
                .map(|key| match key {
                    Key::Proj(key) => Some(key),
                    Key::Payload(_) | Key::VariantPayload(_) | Key::Tag => None,
                })
                .collect()
        }
        _ => None,
    }
}

/// A position read followed by structural projections.
fn indexed_projection<'a>(
    body: &'a TypedExpr,
    position: &Name,
) -> Option<(&'a TypedExpr, Vec<Vec<ProjKey>>)> {
    let mut projections = Vec::new();
    let mut read = body;
    while let TypedExprNode::Apply { function, argument } = &read.node
        && let Some(keys) = projection_keys(function)
    {
        projections.push(keys);
        read = argument;
    }
    let TypedExprNode::Apply { function, argument } = &read.node else {
        return None;
    };
    if !matches!(&argument.node, TypedExprNode::Var(name) if name == position) {
        return None;
    }
    projections.reverse();
    Some((function.as_ref(), projections))
}

/// The image of a list through structural projections. Elements stay in position order.
fn literal_image<'a>(
    solver: &mut Solver,
    source: &'a TypedExpr,
    bindings: &'a LiteralBindings,
) -> Option<Vec<&'a TypedExpr>> {
    let source = resolve_literal(source, bindings)?;
    let (input, projections) = match &source.node {
        TypedExprNode::List(elements) => return Some(elements.iter().collect()),
        TypedExprNode::Compose(stages) => {
            let (input, stages) = stages.split_first()?;
            let projections = stages
                .iter()
                .map(projection_keys)
                .collect::<Option<Vec<_>>>()?;
            (input, projections)
        }
        TypedExprNode::Lambda { params, body } if let [position] = params.as_slice() => {
            indexed_projection(body, &position.name)?
        }
        _ => return None,
    };
    // Resolve the data function as a value so its input is read in negative polarity.
    let domain = crate::ccl::infer::solve::value_type(solver, &source.ty)?.domain()?;
    project_literal_image(solver, input, &projections, &domain, bindings)
}

/// A projection can enumerate the whole source only when its index domain is unchanged.
fn project_literal_image<'a>(
    solver: &mut Solver,
    input: &'a TypedExpr,
    projections: &[Vec<ProjKey>],
    domain: &Type,
    bindings: &'a LiteralBindings,
) -> Option<Vec<&'a TypedExpr>> {
    let mut image = literal_image(solver, input, bindings)?;
    if *domain != Type::index_range(image.len()) {
        return None;
    }
    for key in projections.iter().flatten() {
        for element in &mut image {
            *element = literal_component(resolve_literal(element, bindings)?, key)?;
        }
    }
    Some(image)
}

/// Store an exact literal image with its membership predicate so the predicate
/// can be read after the collection's transparent definitions leave scope.
pub(crate) fn materialize_literal_image(
    solver: &mut Solver,
    predicate: &mut TypedExpr,
    bindings: impl FnOnce() -> LiteralBindings,
) {
    let TypedExprNode::Apply { function, .. } = &mut predicate.node else {
        return;
    };
    let TypedExprNode::Apply {
        function: contains,
        argument: source,
    } = &mut function.node
    else {
        return;
    };
    if !matches!(
        contains.node,
        TypedExprNode::Builtin(Builtin::CollectionContains)
    ) || matches!(source.node, TypedExprNode::List(_))
    {
        return;
    }
    let bindings = bindings();
    let Some(image) = literal_image(solver, source, &bindings) else {
        return;
    };
    let Some(keys) = image
        .into_iter()
        .map(|row| {
            let key = resolve_literal(row, &bindings)?;
            let TypedExprNode::Lit(lit) = &key.node else {
                return None;
            };
            SmtSort::of_literal(lit).map(|_| key)
        })
        .collect::<Option<Vec<_>>>()
    else {
        return;
    };
    // A key supplies the element type of the materialized list. An empty image
    // keeps the morphism that relates its key type to uses of the collection.
    if keys.is_empty() {
        return;
    }
    let _copies = crate::ccl::provenance::enter(
        source.node_id(),
        "infer.materialize_literal_image",
        crate::ccl::provenance::Nature::Machinery,
    );
    use crate::ccl::Duplicate;
    source.node = TypedExprNode::List(keys.into_iter().map(TypedExpr::duplicate).collect());
}

/// The report for a term the encoding does not cover.
fn unencodable(e: &TypedExpr) -> String {
    format!("the term {} has no SMT encoding", symbolic(e))
}

fn is_int_literal(e: &TypedExpr) -> bool {
    crate::util::ensure_sufficient_stack(|| match &e.node {
        TypedExprNode::Lit(Lit::Int(_)) => true,
        TypedExprNode::UnaryOp(UnaryOpKind::Neg, operand, _) => is_int_literal(operand),
        _ => false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::{ArithmeticKind, BinOpKind, CompareKind, TypedExpr};
    use std::rc::Rc;

    fn int() -> Type {
        Type::Base(BaseType::Int)
    }

    /// `__elem <op> rhs` as a refinement over `Int`.
    fn elem_cmp(op: CompareKind, rhs: TypedExpr) -> Refinement {
        Refinement::born(Rc::new(
            TypedExpr::binop(
                TypedExpr::var(Name::elem()).with_ty(int()),
                BinOpKind::Compare(op),
                rhs,
            )
            .with_ty(Type::Base(BaseType::Bool)),
        ))
    }

    fn lit(n: i64) -> TypedExpr {
        TypedExpr::lit(Lit::int(n)).with_ty(int())
    }

    fn add(l: TypedExpr, r: TypedExpr) -> TypedExpr {
        TypedExpr::binop(l, BinOpKind::Arithmetic(ArithmeticKind::Add), r).with_ty(int())
    }

    /// A query that reads a name the walk did not enter is reported with the walk's name.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(
        expected = "a query during a test reads `x`, which the walk did not enter; in scope: [y]"
    )]
    fn a_query_reads_only_binders_the_walk_entered() {
        let mut scope = BinderScope::new("a test");
        scope.enter_built(&Name::raw("y"), int());
        scope.binder_type(&mut Solver::new(), &Name::raw("x"));
    }

    /// A transparent `let`'s binder is assumed equal to its definition, and an opaque one's
    /// type is kept after the walk leaves it.
    #[test]
    fn a_let_is_entered_by_its_transparency() {
        use crate::ccl::{BindingTransparency, Occurrence, TypedBinding};
        let solver = &mut Solver::new();
        let binding = |name: &str, transparency| TypedBinding {
            ty: int(),
            transparency,
            ..TypedBinding::new_unannotated(Name::raw(name), Occurrence::mint())
        };
        let mut scope = BinderScope::new("a test");
        let (x, y) = (
            binding("x", BindingTransparency::Transparent),
            binding("y", BindingTransparency::Opaque),
        );
        let depth = scope.enter(Binders::Let(&x, &lit(2)));
        scope.enter(Binders::Let(&y, &lit(2)));
        let equals_x = [elem_cmp(
            CompareKind::Equals,
            TypedExpr::var(x.name.clone()).with_ty(int()),
        )];
        let equals_y = [elem_cmp(
            CompareKind::Equals,
            TypedExpr::var(y.name.clone()).with_ty(int()),
        )];
        let two = [elem_cmp(CompareKind::Equals, lit(2))];
        assert!(try_sub(solver, &int(), &equals_x, &two, &scope).unwrap());
        assert!(!try_sub(solver, &int(), &equals_y, &two, &scope).unwrap());
        scope.leave(depth);
        assert!(!scope.contains_lexical(&x.name) && !scope.contains_lexical(&y.name));
        assert_eq!(scope.binder_type(solver, &y.name), Some(int()));
    }

    /// A loop's position is bound at the domain of the loop's source. Where the source's
    /// type states no domain, the position is in scope and a query assumes nothing about it.
    #[test]
    fn a_loop_position_is_bound_at_its_sources_domain() {
        use crate::ccl::{Occurrence, TypedBinding};
        let solver = &mut Solver::new();
        let position = Name::raw("i");
        let target = TypedBinding {
            ty: int(),
            ..TypedBinding::new_unannotated(Name::raw("v"), Occurrence::mint())
        };
        let source = |ty: Type| TypedExpr::var(Name::raw("xs")).with_ty(ty);
        for (source, position_ty) in [
            (source(Type::fun(int(), int())), Some(int())),
            (source(Type::Hole), None),
        ] {
            let mut scope = BinderScope::new("a test");
            scope.enter(Binders::Loop(&position, &target, &source));
            assert_eq!(scope.binder_type(solver, &position), position_ty);
            assert_eq!(scope.binder_type(solver, &target.name), Some(int()));
        }
    }

    /// A `^` operator encodes as its unrefined sibling: `__elem == (𝑎 ^op 𝑏)` and
    /// `__elem == (𝑎 op 𝑏)` entail each other, for every operator with a `^` sibling.
    #[test]
    fn a_caret_operator_encodes_as_its_sibling() {
        let solver = &mut Solver::new();
        use crate::ccl::{LogicKind, UnaryOpKind};
        let boolean = || Type::Base(BaseType::Bool);
        let flag = |name: &str| TypedExpr::var(Name::raw(name)).with_ty(boolean());
        let equal_to = |base: Type, operation: TypedExpr| {
            Refinement::born(Rc::new(
                TypedExpr::binop(
                    TypedExpr::var(Name::elem()).with_ty(base.clone()),
                    BinOpKind::Compare(CompareKind::Equals),
                    operation.with_ty(base),
                )
                .with_ty(boolean()),
            ))
        };
        let binops = [
            ArithmeticKind::AddRefined,
            ArithmeticKind::SubRefined,
            ArithmeticKind::MulRefined,
        ]
        .map(|kind| (BinOpKind::Arithmetic(kind), int(), var("x"), lit(3)))
        .into_iter()
        .chain(
            [
                CompareKind::EqualsRefined,
                CompareKind::LessRefined,
                CompareKind::LessOrEqRefined,
                CompareKind::GreaterRefined,
                CompareKind::GreaterOrEqRefined,
            ]
            .map(|kind| (BinOpKind::Compare(kind), boolean(), var("x"), lit(3))),
        )
        .chain(
            [LogicKind::AndRefined, LogicKind::OrRefined]
                .map(|kind| (BinOpKind::BoolLogic(kind), boolean(), flag("p"), flag("q"))),
        );
        let mut cases: Vec<_> = binops
            .map(|(op, base, l, r)| {
                assert!(op.is_refined(), "{op:?} is a `^` operator");
                let at = |op| TypedExpr::binop(l.duplicate(), op, r.duplicate());
                (base, at(op), at(op.unrefined()))
            })
            .collect();
        let not = |op| TypedExpr::unary(op, flag("p"));
        cases.push((
            boolean(),
            not(UnaryOpKind::NotRefined),
            not(UnaryOpKind::Not),
        ));
        for (base, caret, plain) in cases {
            let caret = [equal_to(base.clone(), caret)];
            let plain = [equal_to(base.clone(), plain)];
            assert!(try_sub(solver, &base, &caret, &plain, &NoScope).unwrap());
            assert!(try_sub(solver, &base, &plain, &caret, &NoScope).unwrap());
        }
    }

    /// The case `constrain`'s structural matching cannot decide: two sums that
    /// compare unequal as terms and denote one value.
    #[test]
    fn equal_sums_entail_each_other() {
        let solver = &mut Solver::new();
        let lhs = [elem_cmp(
            CompareKind::Equals,
            add(add(lit(1), lit(3)), lit(2)),
        )];
        let rhs = [elem_cmp(CompareKind::Equals, add(lit(1), lit(5)))];
        assert!(try_sub(solver, &int(), &lhs, &rhs, &NoScope).unwrap());
        assert!(try_sub(solver, &int(), &rhs, &lhs, &NoScope).unwrap());
    }

    #[test]
    fn unequal_sums_entail_neither_way() {
        let solver = &mut Solver::new();
        let lhs = [elem_cmp(CompareKind::Equals, add(lit(1), lit(3)))];
        let rhs = [elem_cmp(CompareKind::Equals, add(lit(1), lit(5)))];
        assert!(!try_sub(solver, &int(), &lhs, &rhs, &NoScope).unwrap());
        assert!(!try_sub(solver, &int(), &rhs, &lhs, &NoScope).unwrap());
    }

    /// Whether `x == y` is contradictory with `x: left` and `y: right`.
    fn equality_refuted(left: Type, right: Type) -> bool {
        let solver = &mut Solver::new();
        let mut scope = BinderScope::new("a test");
        let x = Name::raw("x");
        let y = Name::raw("y");
        scope.enter_built(&x, left.clone());
        scope.enter_built(&y, right.clone());
        let facts = [TypedExpr::binop(
            TypedExpr::var(x).with_ty(left),
            BinOpKind::Compare(CompareKind::Equals),
            TypedExpr::var(y).with_ty(right),
        )
        .with_ty(Type::Base(BaseType::Bool))];
        try_refuted(
            solver,
            &WithFacts {
                inner: &scope,
                facts: &facts,
            },
        )
        .unwrap()
    }

    #[test]
    fn equality_of_variants_uses_tag_identity_across_types() {
        let variant = |tags: &[&str]| {
            Type::variant(
                tags.iter()
                    .map(|tag| (FieldKey::Name((*tag).into()), Type::Base(BaseType::Unit)))
                    .collect(),
            )
        };
        for (left, right, disjoint) in [
            (variant(&["a"]), variant(&["b"]), true),
            (variant(&["a", "b"]), variant(&["b", "c"]), false),
            (variant(&["a"]), variant(&["a", "b"]), false),
        ] {
            assert_eq!(equality_refuted(left, right), disjoint);
        }
    }

    #[test]
    fn variant_payload_equality_is_guarded_by_the_shared_tag() {
        let variant = |n, with_unit| {
            let mut arms = vec![(FieldKey::Name("a".into()), singleton(n))];
            if with_unit {
                arms.push((FieldKey::Name("b".into()), Type::Base(BaseType::Unit)));
            }
            Type::variant(arms)
        };
        for with_unit in [false, true] {
            assert_eq!(
                equality_refuted(variant(1, with_unit), variant(2, with_unit)),
                !with_unit
            );
        }
    }

    /// A closed variant base declares no constant, and a predicate about it reads its tag:
    /// `__elem == y` entails `__elem == z` when `y` and `z` both have only the tag `a`, and not
    /// when `z` may also be `b`.
    #[test]
    fn a_closed_variant_base_compares_through_its_tag() {
        let variant = |tags: &[&str]| {
            Type::variant(
                tags.iter()
                    .map(|tag| (FieldKey::Name((*tag).into()), Type::Base(BaseType::Unit)))
                    .collect(),
            )
        };
        for (z_ty, entailed) in [(variant(&["a"]), true), (variant(&["a", "b"]), false)] {
            let solver = &mut Solver::new();
            let mut scope = BinderScope::new("a test");
            let (y, z) = (Name::raw("y"), Name::raw("z"));
            scope.enter_built(&y, variant(&["a"]));
            scope.enter_built(&z, z_ty.clone());
            let lhs = [equal_to(
                &TypedExpr::var(y).with_ty(variant(&["a"])),
                Mint::Throwaway,
            )];
            let rhs = [equal_to(&TypedExpr::var(z).with_ty(z_ty), Mint::Throwaway)];
            assert_eq!(
                try_sub(solver, &variant(&["a"]), &lhs, &rhs, &scope).unwrap(),
                entailed
            );
        }
    }

    /// A `Unit` component is equal on both sides and needs no constant of its own, so a record
    /// holding one compares by its other fields.
    #[test]
    fn a_unit_component_compares_equal() {
        let record = |n| {
            Type::Record(vec![
                ("u".into(), Type::Base(BaseType::Unit)),
                ("n".into(), singleton(n)),
            ])
        };
        assert!(equality_refuted(record(1), record(2)));
        assert!(!equality_refuted(record(1), record(1)));
    }

    /// A singleton entails every bound it satisfies, and no bound it violates.
    #[test]
    fn a_singleton_entails_the_bounds_it_satisfies() {
        let solver = &mut Solver::new();
        let five = [elem_cmp(CompareKind::Equals, lit(5))];
        assert!(
            try_sub(
                solver,
                &int(),
                &five,
                &[elem_cmp(CompareKind::GreaterOrEq, lit(1))],
                &NoScope
            )
            .unwrap()
        );
        assert!(
            try_sub(
                solver,
                &int(),
                &five,
                &[elem_cmp(CompareKind::NotEquals, lit(0))],
                &NoScope
            )
            .unwrap()
        );
        assert!(
            !try_sub(
                solver,
                &int(),
                &five,
                &[elem_cmp(CompareKind::Less, lit(1))],
                &NoScope
            )
            .unwrap()
        );
    }

    /// Entailment is over the whole set on each side, conjunctively.
    #[test]
    fn both_sides_are_conjunctions() {
        let solver = &mut Solver::new();
        let bounded = [
            elem_cmp(CompareKind::GreaterOrEq, lit(3)),
            elem_cmp(CompareKind::LessOrEq, lit(4)),
        ];
        let weaker = [
            elem_cmp(CompareKind::NotEquals, lit(0)),
            elem_cmp(CompareKind::Less, lit(10)),
        ];
        assert!(try_sub(solver, &int(), &bounded, &weaker, &NoScope).unwrap());
        assert!(!try_sub(solver, &int(), &weaker, &bounded, &NoScope).unwrap());
    }

    /// A free name is universally quantified, so a claim that holds only for some
    /// of its values is not an entailment.
    #[test]
    fn a_free_name_is_universally_quantified() {
        let solver = &mut Solver::new();
        let t = TypedExpr::var(Name::raw("t")).with_ty(int());
        let lhs = [elem_cmp(CompareKind::Equals, add(t.duplicate(), lit(3)))];
        // `__elem == t + 3` gives `__elem > t`, and gives nothing about `__elem`
        // against a constant.
        assert!(
            try_sub(
                solver,
                &int(),
                &lhs,
                &[elem_cmp(CompareKind::Greater, t)],
                &NoScope
            )
            .unwrap()
        );
        assert!(
            !try_sub(
                solver,
                &int(),
                &lhs,
                &[elem_cmp(CompareKind::Greater, lit(3))],
                &NoScope
            )
            .unwrap()
        );
    }

    /// A comparison of a `String` with an integer has no encoding: the encoder refuses operands
    /// of two SMT sorts rather than sending the solver a query it rejects.
    #[test]
    fn a_comparison_across_sorts_is_not_encoded() {
        let solver = &mut Solver::new();
        let refs = [elem_cmp(CompareKind::Equals, lit(5))];
        let err = try_sub(
            solver,
            &Type::Base(BaseType::String),
            &refs,
            &refs,
            &NoScope,
        )
        .unwrap_err();
        assert!(
            matches!(&err, SmtError::Encoding { .. }),
            "expected an encoding error, got: {err:?}"
        );
    }

    /// `__elem ⊙ x`, both at the unsolved variable `var`.
    fn unsolved_cmp(var: &Type, op: CompareKind) -> Refinement {
        Refinement::born(Rc::new(
            TypedExpr::binop(
                TypedExpr::var(Name::elem()).with_ty(var.clone()),
                BinOpKind::Compare(op),
                TypedExpr::var(Name::raw("x")).with_ty(var.clone()),
            )
            .with_ty(Type::Base(BaseType::Bool)),
        ))
    }

    /// A value of an unsolved variable's type encodes at an uninterpreted sort, where
    /// equality is decided.
    #[test]
    fn an_unsolved_variable_has_equality() {
        let solver = &mut Solver::new();
        let var = Type::Infer(crate::ccl::InferVar::fresh(solver, 1));
        let scope = scoped("x", var.clone());
        let equal = [unsolved_cmp(&var, CompareKind::Equals)];
        let unequal = [unsolved_cmp(&var, CompareKind::NotEquals)];
        assert!(try_sub(solver, &var, &equal, &equal, &scope).unwrap());
        assert!(!try_sub(solver, &var, &equal, &unequal, &scope).unwrap());
    }

    /// Values of two unsolved variables' types share the uninterpreted sort, so a comparison
    /// across them is decided, as two `Ref(Int)` parameters' allocation sites compare.
    #[test]
    fn two_unsolved_variables_compare() {
        let solver = &mut Solver::new();
        let elem = Type::Infer(crate::ccl::InferVar::fresh(solver, 1));
        let other = Type::Infer(crate::ccl::InferVar::fresh(solver, 1));
        let scope = scoped("x", other.clone());
        let compare = |op, swapped: bool| {
            let (elem, x) = (
                TypedExpr::var(Name::elem()).with_ty(elem.clone()),
                TypedExpr::var(Name::raw("x")).with_ty(other.clone()),
            );
            let (left, right) = if swapped { (x, elem) } else { (elem, x) };
            Refinement::born(Rc::new(
                TypedExpr::binop(left, BinOpKind::Compare(op), right)
                    .with_ty(Type::Base(BaseType::Bool)),
            ))
        };
        let equal = [compare(CompareKind::Equals, false)];
        let equal_swapped = [compare(CompareKind::Equals, true)];
        let unequal = [compare(CompareKind::NotEquals, true)];
        assert!(try_sub(solver, &elem, &equal, &equal_swapped, &scope).unwrap());
        assert!(!try_sub(solver, &elem, &equal, &unequal, &scope).unwrap());
    }

    /// An uninterpreted sort has no order, and no value of it compares with an `Int`.
    #[test]
    fn an_unsolved_variable_has_no_order_and_no_integer() {
        let solver = &mut Solver::new();
        let var = Type::Infer(crate::ccl::InferVar::fresh(solver, 1));
        let scope = scoped("x", var.clone());
        let ordered = [unsolved_cmp(&var, CompareKind::Less)];
        let err = try_sub(solver, &var, &[], &ordered, &scope).unwrap_err();
        assert!(
            matches!(&err, SmtError::Encoding { .. }),
            "expected an encoding error, got: {err:?}"
        );
        let integer = [Refinement::born(Rc::new(
            TypedExpr::binop(
                TypedExpr::var(Name::elem()).with_ty(var.clone()),
                BinOpKind::Compare(CompareKind::Equals),
                lit(3),
            )
            .with_ty(Type::Base(BaseType::Bool)),
        ))];
        let err = try_sub(solver, &var, &[], &integer, &scope).unwrap_err();
        assert!(
            matches!(&err, SmtError::Encoding { .. }),
            "expected an encoding error, got: {err:?}"
        );
    }

    /// A goal term the encoding does not cover bails the whole query, and names the body it
    /// came from rather than the query.
    #[test]
    fn an_unencodable_term_is_not_an_answer() {
        let solver = &mut Solver::new();
        let opaque = TypedExpr::lit(Lit::String("s".into())).with_ty(Type::Base(BaseType::String));
        let rhs = [
            elem_cmp(CompareKind::GreaterOrEq, lit(1)),
            elem_cmp(CompareKind::Equals, opaque),
        ];
        match try_sub(
            solver,
            &int(),
            &[elem_cmp(CompareKind::Equals, lit(5))],
            &rhs,
            &NoScope,
        ) {
            Err(SmtError::Encoding { body, .. }) => assert_eq!(body, rhs[1]),
            other => panic!("expected an encoding error: {other:?}"),
        }
    }

    /// An antecedent atom the encoding does not cover is a fresh `Bool`, so the conjuncts
    /// around it still decide the query.
    #[test]
    fn an_unencodable_antecedent_atom_is_abstracted() {
        let solver = &mut Solver::new();
        let opaque = TypedExpr::lit(Lit::String("s".into())).with_ty(Type::Base(BaseType::String));
        let lhs = [
            elem_cmp(CompareKind::Equals, lit(5)),
            elem_cmp(CompareKind::Equals, opaque),
        ];
        let goal = |n| [elem_cmp(CompareKind::GreaterOrEq, lit(n))];
        assert!(matches!(
            try_sub(solver, &int(), &lhs, &goal(1), &NoScope),
            Ok(true)
        ));
        assert!(matches!(
            try_sub(solver, &int(), &lhs, &goal(6), &NoScope),
            Ok(false)
        ));
    }

    /// An operator outside the fragment reports the term it sits in. `//` is
    /// excluded because SMT-LIB's `div` is Euclidean, not floor division.
    #[test]
    fn an_unencodable_operator_is_not_an_answer() {
        let solver = &mut Solver::new();
        let quotient = TypedExpr::binop(
            TypedExpr::var(Name::raw("t")).with_ty(int()),
            BinOpKind::Arithmetic(ArithmeticKind::FloorDiv),
            lit(2),
        )
        .with_ty(int());
        let err = try_sub(
            solver,
            &int(),
            &[elem_cmp(CompareKind::GreaterOrEq, lit(0))],
            &[elem_cmp(CompareKind::Equals, quotient)],
            &NoScope,
        )
        .unwrap_err();
        assert!(
            matches!(&err, SmtError::Encoding { message, .. } if message.contains("//")),
            "expected the operator reported: {err:?}"
        );
    }

    /// An encoding failure sends nothing, so it leaves the run's Z3 context usable
    /// for the next query.
    #[test]
    fn an_encoding_failure_does_not_poison_the_solver() {
        let solver = &mut Solver::new();
        let opaque = TypedExpr::lit(Lit::String("s".into())).with_ty(Type::Base(BaseType::String));
        let unencodable = [elem_cmp(CompareKind::Equals, opaque)];
        assert!(try_sub(solver, &int(), &unencodable, &unencodable, &NoScope).is_err());

        let five = [elem_cmp(CompareKind::Equals, lit(5))];
        assert!(
            try_sub(
                solver,
                &int(),
                &five,
                &[elem_cmp(CompareKind::GreaterOrEq, lit(1))],
                &NoScope
            )
            .unwrap()
        );
    }

    /// A query sees nothing an earlier query on the same context declared or asserted: each
    /// answer below holds only if every earlier step's declarations and assertions are gone.
    #[test]
    fn no_declaration_or_assertion_survives_a_query() {
        let steps = [
            ("(declare-const x Int)(assert (> x 5))", Ok(false)),
            // The same name at another sort is legal only once the `Int` one is gone.
            ("(declare-const x Bool)(assert x)", Ok(false)),
            // Unsatisfiable if `(> x 5)` survived.
            ("(declare-const x Int)(assert (< x 3))", Ok(false)),
            ("(assert false)", Ok(true)),
            // Unsatisfiable if `false` survived.
            ("(assert true)", Ok(false)),
            (
                "(declare-sort S 0)(declare-const s S)(declare-const t S)(assert (= s t))",
                Ok(false),
            ),
            (
                "(declare-sort S 0)(declare-const s S)(declare-const t S)(assert (not (= s t)))",
                Ok(false),
            ),
            // `x` was declared by earlier queries and not by this one.
            ("(assert (> x 0))", Err(())),
            ("(declare-fun f (Int) Int)(assert (= (f 1) 2))", Ok(false)),
            ("(declare-fun f (Int Int) Bool)(assert (f 1 2))", Ok(false)),
        ];
        let z3 = Z3Context::new();
        for (body, expected) in steps {
            let answer = decide(&z3, &format!("{body}\n(check-sat)\n")).map_err(|_| ());
            assert_eq!(answer, expected, "{body}");
        }
    }

    /// A refinement body whose sort is not `Bool` has no encoding, rather than a script Z3
    /// rejects: `{Int | __elem}` is an integer where a proposition belongs.
    #[test]
    fn a_body_that_is_not_a_proposition_is_not_encoded() {
        let solver = &mut Solver::new();
        let subject = Refinement::born(Rc::new(TypedExpr::var(Name::elem()).with_ty(int())));
        let err = try_sub(solver, &int(), &[], &[subject], &NoScope).unwrap_err();
        assert!(
            matches!(&err, SmtError::Encoding { message, .. } if message.contains("not a proposition")),
            "{err}"
        );
    }

    /// An operand of a sort its operator does not take has no encoding: `not 0` reads an
    /// `Int` as a proposition.
    #[test]
    fn an_operand_of_another_sort_is_not_encoded() {
        let solver = &mut Solver::new();
        let not_zero = Refinement::born(Rc::new(
            TypedExpr::new(TypedExprNode::UnaryOp(
                UnaryOpKind::Not,
                Box::new(lit(0)),
                Default::default(),
            ))
            .with_ty(Type::Base(BaseType::Bool)),
        ));
        let err = try_sub(solver, &int(), &[], &[not_zero], &NoScope).unwrap_err();
        assert!(
            matches!(&err, SmtError::Encoding { message, .. } if message.contains("as an SMT Bool")),
            "{err}"
        );
    }

    /// A query past the resource limit is `unknown`, and the next query on the context is
    /// decided under its own limit. Nine pigeons in eight holes takes Z3 about 70M units.
    #[test]
    fn a_query_past_the_resource_limit_is_unknown() {
        let pigeons = (0..9)
            .map(|i| format!("(declare-const p{i} Int)(assert (<= 1 p{i} 8))"))
            .collect::<String>();
        let distinct = (0..9).map(|i| format!(" p{i}")).collect::<String>();
        let script = format!("{pigeons}(assert (distinct{distinct}))\n(check-sat)\n");
        let z3 = Z3Context::new();
        for _ in 0..2 {
            assert!(matches!(
                decide(&z3, &script),
                Err(SmtError::Unknown(Undecided::ResourceLimit))
            ));
            assert_eq!(
                decide(
                    &z3,
                    "(declare-const x Int)(assert (= x (* 2 x)))(assert (> x 0))\n(check-sat)\n"
                )
                .ok(),
                Some(true)
            );
        }
    }

    /// Nothing demanded is nothing to prove.
    #[test]
    fn an_empty_demand_holds() {
        let solver = &mut Solver::new();
        assert!(try_sub(solver, &int(), &[], &[], &NoScope).unwrap());
    }

    /// A scope binding exactly one name.
    struct One(Name, Type);

    impl ScopeEnv for One {
        fn binder_type(&self, _solver: &mut Solver, name: &Name) -> Option<Type> {
            (self.0 == *name).then(|| self.1.clone())
        }
        fn is_skip_smt(&self) -> bool {
            false
        }
    }

    fn scoped(name: &str, ty: Type) -> One {
        One(Name::raw(name), ty)
    }

    fn var(name: &str) -> TypedExpr {
        TypedExpr::var(Name::raw(name)).with_ty(int())
    }

    /// `Int@n`.
    fn singleton(n: i64) -> Type {
        Type::refined(int(), elem_cmp(CompareKind::Equals, lit(n)).into())
    }

    /// `root.key`, the shape a predicate reading a field has: an `Apply` of a
    /// `Proj` morphism. The root's own slot stays a `Hole` because the encoding
    /// reads the path's type and never that slot; the projection's result slot is
    /// the one it falls back to.
    fn read(root: TypedExpr, key: &str) -> TypedExpr {
        TypedExpr::apply(root, TypedExpr::proj_field(key)).with_ty(int())
    }

    /// `name.key` over a record-typed name.
    fn field(name: &str, key: &str) -> TypedExpr {
        read(TypedExpr::var(Name::raw(name)), key)
    }

    /// `__elem.key` — a read out of the query's subject.
    fn subject_field(key: &str) -> TypedExpr {
        read(TypedExpr::var(Name::elem()), key)
    }

    /// A refinement on a field's type is an assumption about that field:
    /// `__elem == t + x.b` entails `__elem == t + 3` exactly when the scope says
    /// `x`'s `b` is `3`.
    #[test]
    fn a_field_refinement_is_an_assumption() {
        let solver = &mut Solver::new();
        let lhs = [elem_cmp(
            CompareKind::Equals,
            add(var("t"), field("x", "b")),
        )];
        let rhs = [elem_cmp(CompareKind::Equals, add(var("t"), lit(3)))];
        let rec = Type::Record(vec![
            ("a".into(), singleton(10)),
            ("b".into(), singleton(3)),
        ]);

        assert!(try_sub(solver, &int(), &lhs, &rhs, &scoped("x", rec)).unwrap());
        // The same query with nothing in scope: `x.b` is universally quantified.
        assert!(!try_sub(solver, &int(), &lhs, &rhs, &NoScope).unwrap());
    }

    /// One path is one constant, so a predicate relating two reads of it holds
    /// whatever the field is — and a predicate relating it to a constant does not.
    #[test]
    fn two_reads_of_one_path_are_one_constant() {
        let solver = &mut Solver::new();
        let lhs = [elem_cmp(CompareKind::Equals, field("x", "b"))];
        let unrefined = Type::Record(vec![("b".into(), int())]);
        let scope = scoped("x", unrefined);
        assert!(
            try_sub(
                solver,
                &int(),
                &lhs,
                &[elem_cmp(CompareKind::LessOrEq, field("x", "b"))],
                &scope
            )
            .unwrap()
        );
        assert!(
            !try_sub(
                solver,
                &int(),
                &lhs,
                &[elem_cmp(CompareKind::LessOrEq, lit(0))],
                &scope
            )
            .unwrap()
        );
    }

    /// A **product** subject has no constant of its own: the query is about the
    /// leaves a predicate reads out of it, and what the base says about those
    /// leaves is the antecedent. `{x: Int@1, y: Int@0}` refutes `__elem.y != 0`
    /// and establishes `__elem.y == 0`.
    #[test]
    fn a_product_subject_is_read_through_its_fields() {
        let solver = &mut Solver::new();
        let base = Type::Record(vec![("x".into(), singleton(1)), ("y".into(), singleton(0))]);
        let refutes = [Refinement::born(Rc::new(
            TypedExpr::binop(
                subject_field("y"),
                BinOpKind::Compare(CompareKind::NotEquals),
                lit(0),
            )
            .with_ty(Type::Base(BaseType::Bool)),
        ))];
        let holds = [Refinement::born(Rc::new(
            TypedExpr::binop(
                subject_field("y"),
                BinOpKind::Compare(CompareKind::Equals),
                lit(0),
            )
            .with_ty(Type::Base(BaseType::Bool)),
        ))];
        assert!(!try_sub(solver, &base, &[], &refutes, &NoScope).unwrap());
        assert!(try_sub(solver, &base, &[], &holds, &NoScope).unwrap());
    }

    /// A refinement carried by a product states its predicate about that product,
    /// so a read inside it is a read through the binder: `__elem.b == 3` on the
    /// type `x` is bound at is an assumption about `x.b`.
    #[test]
    fn a_read_inside_a_binders_refinement_reroots_onto_the_binder() {
        let solver = &mut Solver::new();
        let refined_rec = Type::refined(
            Type::Record(vec![("b".into(), int())]),
            Refinement::born(Rc::new(
                TypedExpr::binop(
                    subject_field("b"),
                    BinOpKind::Compare(CompareKind::Equals),
                    lit(3),
                )
                .with_ty(Type::Base(BaseType::Bool)),
            ))
            .into(),
        );
        let lhs = [elem_cmp(CompareKind::Equals, field("x", "b"))];
        let rhs = [elem_cmp(CompareKind::Equals, lit(3))];
        assert!(try_sub(solver, &int(), &lhs, &rhs, &scoped("x", refined_rec)).unwrap());
    }

    /// A read no product settles falls back to the slot on the read itself, with
    /// nothing assumed about it — the query is answered rather than reported as
    /// unencodable.
    #[test]
    fn a_read_of_an_unsettled_path_falls_back_to_the_occurrence() {
        let solver = &mut Solver::new();
        let lhs = [elem_cmp(CompareKind::Equals, add(field("x", "b"), lit(1)))];
        let rhs = [elem_cmp(CompareKind::Greater, field("x", "b"))];
        // `x` is bound at a scalar, so `.b` addresses no field of it.
        assert!(try_sub(solver, &int(), &lhs, &rhs, &scoped("x", int())).unwrap());
        assert!(try_sub(solver, &int(), &lhs, &rhs, &NoScope).unwrap());
    }

    /// A refinement on the type a name is bound at is an assumption about that
    /// name: `__elem == t + x` entails `__elem == t + 2` exactly when the scope
    /// says `x` is `2`.
    #[test]
    fn a_scope_refinement_is_an_assumption() {
        let solver = &mut Solver::new();
        let lhs = [elem_cmp(CompareKind::Equals, add(var("t"), var("x")))];
        let rhs = [elem_cmp(CompareKind::Equals, add(var("t"), lit(2)))];
        let two = Type::refined(int(), elem_cmp(CompareKind::Equals, lit(2)).into());

        assert!(try_sub(solver, &int(), &lhs, &rhs, &scoped("x", two)).unwrap());
        // The same query with nothing in scope: `x` is universally quantified.
        assert!(!try_sub(solver, &int(), &lhs, &rhs, &NoScope).unwrap());
    }

    /// A name the scope binds at a type with no sort is declared at the sort of
    /// the occurrence instead, with nothing assumed about it — the query is still
    /// answered rather than reported as unencodable.
    #[test]
    fn a_scope_type_with_no_sort_falls_back_to_the_occurrence() {
        let solver = &mut Solver::new();
        let lhs = [elem_cmp(CompareKind::Equals, add(var("f"), lit(1)))];
        let rhs = [elem_cmp(CompareKind::Greater, var("f"))];
        let opaque = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::ty::FunKind::Compute,
            domain: Box::new(int()),
            codomain: Box::new(int()),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        assert!(try_sub(solver, &int(), &lhs, &rhs, &scoped("f", opaque)).unwrap());
    }

    /// A binder whose predicate is outside the fragment contributes its constant
    /// and no assumption, rather than defeating the query.
    #[test]
    fn an_unencodable_scope_predicate_is_dropped() {
        let solver = &mut Solver::new();
        // `q : {Int | __elem // 2 == 1}` — `//` has no encoding, so nothing about
        // `q` reaches the solver and `__elem == q` proves only what a free name
        // does.
        let quotient = TypedExpr::binop(
            TypedExpr::var(Name::elem()).with_ty(int()),
            BinOpKind::Arithmetic(ArithmeticKind::FloorDiv),
            lit(2),
        )
        .with_ty(int());
        let unencodable = Type::refined(
            int(),
            Refinement::born(Rc::new(
                TypedExpr::binop(quotient, BinOpKind::Compare(CompareKind::Equals), lit(1))
                    .with_ty(Type::Base(BaseType::Bool)),
            ))
            .into(),
        );
        let lhs = [elem_cmp(CompareKind::Equals, var("q"))];
        let scope = scoped("q", unencodable);
        assert!(
            try_sub(
                solver,
                &int(),
                &lhs,
                &[elem_cmp(CompareKind::LessOrEq, var("q"))],
                &scope
            )
            .unwrap()
        );
        assert!(
            !try_sub(
                solver,
                &int(),
                &lhs,
                &[elem_cmp(CompareKind::GreaterOrEq, lit(2))],
                &scope
            )
            .unwrap()
        );
    }

    /// `{UInt | __elem == 1} <: 0..3` holds and `{UInt | __elem == 3} <: 0..3` does not: the
    /// target's bound joins the goal, and an rhs with no refinement still asks it.
    #[test]
    fn a_target_range_bounds_the_subject() {
        let solver = &mut Solver::new();
        let uint = Type::Base(BaseType::UInt);
        let range = Type::UIntRange(3);
        let eq = |n| [elem_cmp(CompareKind::Equals, lit(n))];
        assert!(try_sub_at(solver, &uint, &range, &eq(1), &[], &NoScope).unwrap());
        assert!(!try_sub_at(solver, &uint, &range, &eq(3), &[], &NoScope).unwrap());
        assert!(
            !try_sub_at(solver, &uint, &range, &eq(1), &eq(2), &NoScope).unwrap(),
            "the rhs refinements are still demanded beside the bound"
        );
    }

    #[test]
    fn uint_subject_has_machine_bounds() {
        let solver = &mut Solver::new();
        let uint = Type::Base(BaseType::UInt);
        let max = TypedExpr::lit(Lit::int(u64::MAX)).with_ty(int());
        assert!(
            try_sub_at(
                solver,
                &uint,
                &uint,
                &[],
                &[elem_cmp(CompareKind::LessOrEq, max)],
                &NoScope,
            )
            .unwrap()
        );
    }

    /// A target encoded at a different SMT sort has no membership to state about the subject.
    #[test]
    fn a_target_of_another_sort_is_an_encoding_error() {
        let solver = &mut Solver::new();
        let eq = [elem_cmp(CompareKind::Equals, lit(1))];
        let err = try_sub_at(
            solver,
            &Type::Base(BaseType::UInt),
            &Type::Base(BaseType::Bool),
            &eq,
            &[],
            &NoScope,
        )
        .unwrap_err();
        assert!(matches!(err, SmtError::Encoding { .. }), "{err}");
    }
}
