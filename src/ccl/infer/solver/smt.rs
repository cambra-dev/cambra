//! Semantic refinement subtyping, discharged to an SMT solver.
//!
//! Refinement subtyping in [`super::constrain`] matches refinements by structural
//! predicate equality, which is sound and incomplete: `{Int | __elem == 1 + 3 + 2}`
//! and `{Int | __elem == 1 + 5}` denote one set and compare unequal. This module
//! decides the leftover cases by asking whether the lhs predicates entail the rhs
//! ones.
//!
//! The encoded fragment is linear integer arithmetic over scalars. A product — a
//! record or a tuple — has no sort of its own and is reached through its fields
//! instead: a predicate reads one by projection, and the [`Path`] that read
//! addresses is what an SMT constant is minted for.
//!
//! A value of a nominal type has no sort of its own either, and is reached through two kinds
//! of [`Key`] ("Nominal values" below): its constructor tag and the payload of each
//! constructor.
//!
//! Every term is encoded at the sort its position reads it at: a refinement body and an operand
//! of a logical connective at `Bool`, an operand of arithmetic or of an ordering at `Int`, and
//! the two sides of an equality at one sort. A term of another sort has no encoding: SMT-LIB
//! refuses an ill-sorted term, and a script the solver refuses is a misencoding
//! ([`Entailment::of`]).
//!
//! The fragment is over **surface-syntax** predicate shapes: a variable, a field
//! read, a literal, and a unary or a binary operator ([`Encode::expr`]). `lambda_elim`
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
//!   payload or a nested nominal value is then a path like any other.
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
//! # Atoms outside the fragment
//!
//! An atom the encoding cannot translate weakens the query rather than defeating it. Each atom
//! of an lhs refinement, of an assumption, of a fact ([`ScopeEnv::facts`]) and of a goal that has
//! no encoding is a `Bool` constant, universally quantified like every other constant: an
//! entailment that holds for every truth value of the atom holds for its actual one. Atoms that
//! are one term about one subject are one constant.
//!
//! A model of a query whose goal holds such a constant may give it a value its atom never takes,
//! so it refutes nothing. That query answers [`Entailment::Unreadable`] where the solver finds a
//! model, and [`Entailment::Proven`] where it finds none.
//!
//! Every query answers an [`Entailment`], and this module alone decides what each solver
//! outcome means. `smt_sub` answers [`Entailment::Refuted`] for one reason: the solver found a
//! model of `⋀lhs ∧ ¬⋀rhs`, a value of the base satisfying every lhs predicate and violating an
//! rhs one. A query outside the fragment (a base that is neither a scalar nor a product, floor
//! division, a product of two unknowns, a predicate mentioning an application that is not a
//! projection) is [`Entailment::Unreadable`], and an `unknown` is [`Entailment::NotProven`].
//! Neither decided the entailment. A script the solver rejects is a misencoding in this module,
//! and the query panics.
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

use easy_smt::{Context, ContextBuilder, SExpr, SExprData};

use crate::ccl::Duplicate;
use crate::ccl::symbolic::symbolic;
use smol_str::SmolStr;

use crate::ccl::{
    ArithmeticKind, BaseType, BinOpKind, Builtin, CompareKind, FieldKey, Lit, LogicKind, Name,
    Openness, ProjKey, Refinement, Type, TypedExpr, TypedExprNode, UnaryOpKind,
    eq_term_modulo_ty_slots,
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
    /// Represented as `Int` where `_ >= 0 && _ < n`.
    UIntRange(u64),
    /// Represented as an integer belonging to a finite set of tag identities.
    TagSet(Vec<usize>),
    /// A sort reached by the solver's own spelling for it, carrying no constraint
    /// of its own. `String` is the case: z3's built-in string sort, used here as a
    /// sort name. This reaches a built-in sort; [`Sort::Uninterpreted`] is the one
    /// a query declares.
    Named(String),
    /// The sort of an unsolved inference variable: an uninterpreted sort, one per variable,
    /// which [`script`] declares with `declare-sort`. A value of it has equality and nothing
    /// else, so a term ordering it, computing with it or using it as a proposition has no
    /// encoding ([`Encode::expr`]).
    Uninterpreted(String),
}

impl Sort {
    /// The commands declaring a constant of this sort, and asserting its constraint
    /// ([`Sort::membership`]) when `constrained`.
    fn declare(self, sym: String, constrained: bool, ctx: &Context) -> Vec<SExpr> {
        let sym_atom = ctx.atom(sym);
        let constraint = self.membership(sym_atom, ctx).filter(|_| constrained);
        let sort_atom = match self {
            Self::Bool => ctx.bool_sort(),
            Self::Int | Self::UIntRange(_) | Self::TagSet(_) => ctx.int_sort(),
            Self::Named(s) | Self::Uninterpreted(s) => ctx.atom(s),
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
            Self::Bool | Self::Int | Self::Named(_) | Self::Uninterpreted(_) => None,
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
    /// What the scope knows beyond its binders' types: `Bool` terms over the names it binds,
    /// each of which holds wherever the query runs. A `match` arm's facts about the value it
    /// matched are the case (`src/ccl/design/type-inference.md`, "Arm facts"). A scope that
    /// wraps another states the facts of the one it wraps.
    fn facts(&self) -> Vec<TypedExpr>;
}

/// The binders in scope where a query runs, each at the type the query assumes: the type it is
/// bound at, and for a transparent `let` its definition as well ([`defined_as`]). The environment
/// a pass walking a typed tree builds — inlining, and materialization deciding a membership — so a
/// refinement inference discharged with a binder's facts is decided there with the same facts.
///
/// An opaque binder's type is kept past its scope: a type lifted past the binder keeps its name.
/// A binder a walk does not track (a loop target, a pattern binder, a `letrec` group) contributes
/// no assumption, which only weakens a query. A `match` arm's facts are tracked
/// ([`BinderScope::assuming`]).
#[derive(Default)]
pub struct BinderScope {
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
    ty: Type,
    definition: Option<crate::ccl::Expr>,
    assumed: std::cell::OnceCell<Type>,
}

impl Frame {
    /// The type a query assumes for the binder.
    fn assumed(&self, solver: &mut Solver) -> &Type {
        match &self.definition {
            None => &self.ty,
            Some(definition) => self
                .assumed
                .get_or_init(|| defined_as(solver, self.ty.clone(), definition)),
        }
    }
}

impl BinderScope {
    /// A binder in the current lexical environment. A key denotes a value in this
    /// activation; the opaque type facts retained after scope exit do not name that value.
    pub(crate) fn lexical_type(&self, solver: &mut Solver, name: &Name) -> Option<Type> {
        self.lexical_frame(name).map(|f| f.assumed(solver)).cloned()
    }

    pub(crate) fn contains_lexical(&self, name: &Name) -> bool {
        self.lexical_frame(name).is_some()
    }

    fn lexical_frame(&self, name: &Name) -> Option<&Frame> {
        self.frames.iter().rev().find(|f| &f.name == name)
    }

    /// Enter `name`, bound at `ty`.
    pub fn push(&mut self, name: &Name, ty: Type) {
        self.frames.push(Frame {
            name: name.clone(),
            ty,
            definition: None,
            assumed: std::cell::OnceCell::new(),
        });
    }

    /// Enter a `let`'s binder: at its definition where it is transparent, and recorded past its
    /// scope where it is opaque.
    pub fn push_let(&mut self, binding: &crate::ccl::TypedBinding, definition: &crate::ccl::Expr) {
        match binding.transparency {
            crate::ccl::BindingTransparency::Transparent => self.frames.push(Frame {
                name: binding.name.clone(),
                ty: binding.ty.clone(),
                definition: Some(definition.clone_preserving_ids()),
                assumed: std::cell::OnceCell::new(),
            }),
            crate::ccl::BindingTransparency::Opaque => {
                self.opaque_binders
                    .insert(binding.name.clone(), binding.ty.clone());
                self.push(&binding.name, binding.ty.clone());
            }
        }
    }

    /// Leave the innermost binder.
    pub fn pop(&mut self) {
        self.frames.pop();
    }

    /// `f` under `name`, bound at `ty`.
    pub fn under<R>(&mut self, name: &Name, ty: Type, f: impl FnOnce(&mut Self) -> R) -> R {
        self.push(name, ty);
        let out = f(self);
        self.pop();
        out
    }

    /// `f` with `facts` holding, in addition to those already in scope: an arm's facts about the
    /// value it matched ([`crate::ccl::nominal::typed_case_facts`]) and its guards
    /// ([`crate::ccl::ccl_utils::FirstMatch`]).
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

    /// `f` under a lambda's `params`, each bound at its type.
    pub fn under_params<R>(
        &mut self,
        params: &[crate::ccl::TypedBinding],
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        for p in params {
            self.push(&p.name, p.ty.clone());
        }
        let out = f(self);
        for _ in params {
            self.pop();
        }
        out
    }

    /// `f` under a `let`'s binder ([`Self::push_let`]).
    pub fn under_let<R>(
        &mut self,
        binding: &crate::ccl::TypedBinding,
        definition: &crate::ccl::Expr,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        self.push_let(binding, definition);
        let out = f(self);
        self.pop();
        out
    }
}

impl ScopeEnv for BinderScope {
    fn binder_type(&self, solver: &mut Solver, name: &Name) -> Option<Type> {
        self.lexical_type(solver, name)
            .or_else(|| self.opaque_binders.get(name).cloned())
    }
    fn facts(&self) -> Vec<TypedExpr> {
        self.facts
            .iter()
            .map(TypedExpr::clone_preserving_ids)
            .collect()
    }
}

/// The empty scope: no name is bound, so every free name in a query is
/// universally quantified with nothing assumed about it.
pub struct NoScope;

impl ScopeEnv for NoScope {
    fn binder_type(&self, _solver: &mut Solver, _name: &Name) -> Option<Type> {
        None
    }
    fn facts(&self) -> Vec<TypedExpr> {
        Vec::new()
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

/// Whether `e` is built only from the node forms [`Encode::expr`] translates: integer and boolean
/// literals, paths, and unary and binary operators over them. An operator the encoding has no
/// rule for still fails there, which drops the assumption.
fn in_term_fragment(e: &TypedExpr) -> bool {
    crate::util::ensure_sufficient_stack(|| match &e.node {
        TypedExprNode::Lit(Lit::Int(_) | Lit::Bool(_)) | TypedExprNode::Var(_) => true,
        TypedExprNode::Apply { .. } => match literal_read(e) {
            Some(component) => in_term_fragment(component),
            None => Path::of(e).is_some(),
        },
        TypedExprNode::UnaryOp(_, operand, _) => in_term_fragment(operand),
        TypedExprNode::BinOp { left, right, .. } => {
            in_term_fragment(left) && in_term_fragment(right)
        }
        _ => false,
    })
}

/// An access path: a root name and the projections read through it.
///
/// The unit an SMT constant is minted for. The encoded fragment is over scalars,
/// so a product-typed name denotes no constant of its own — each scalar leaf a
/// predicate reads out of it does, and keying that constant by the path is what
/// makes two occurrences of `x.b` one constant. A bare name is the path that reads
/// nothing.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Path {
    /// The name the reads start from.
    root: Name,
    /// The reads, in reading order: `x.a.b` keys `[a, b]`.
    keys: Vec<Key>,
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
            root,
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
        self.root == Name::elem()
    }

    /// The path a term addresses: a name under zero or more projections. `None`
    /// for any other term, which is then outside the fragment.
    fn of(e: &TypedExpr) -> Option<Self> {
        crate::util::ensure_sufficient_stack(|| {
            match &e.node {
                TypedExprNode::Var(name) => Some(Path::root(name.clone())),
                // A field or position read is `Apply(Proj(k), r)`, so a chain of them
                // is a chain of `Apply`s and the keys accumulate innermost-first.
                TypedExprNode::Apply { function, argument } => {
                    if let Some(component) = literal_read(e) {
                        return Path::of(component);
                    }
                    let key = match &function.node {
                        TypedExprNode::Proj(key) => Key::Proj(key.clone()),
                        TypedExprNode::Builtin(Builtin::CtorPayload(c)) => {
                            Key::Payload(c.ctor.clone())
                        }
                        _ => return None,
                    };
                    let mut path = Path::of(argument)?;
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

/// What `e` reads when it reads through a literal: `(𝑎, 𝑏).0` reads `𝑎`, and so does
/// `N::c(𝑎) ▷ ctor_payload(N::c)`. A read of such a read reads on through it: `((𝑎, 𝑏),).0.1`
/// reads `𝑏`. `None` when `e` reads no literal's component.
///
/// Inlining writes an argument term where a callee read its parameter, so a read of a path the
/// callee's types state facts of becomes a read of the argument: `p.a` becomes
/// `(a: 3, b: 1).a`, which is `3`.
fn literal_read(e: &TypedExpr) -> Option<&TypedExpr> {
    let TypedExprNode::Apply { function, argument } = &e.node else {
        return None;
    };
    let argument = literal_read(argument).unwrap_or(argument);
    match &function.node {
        TypedExprNode::Proj(key) => literal_component(argument, key),
        TypedExprNode::Builtin(Builtin::CtorPayload(c)) => match &argument.node {
            TypedExprNode::NominalCtor { ctor, payload, .. } if *ctor == c.ctor => Some(payload),
            _ => None,
        },
        _ => None,
    }
}

/// The component `key` reads of `product`, where `product` is a tuple or record literal
/// ([`literal_read`]).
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

/// Whether `e` is a term a type may state: a name, a literal, a tuple or record of terms, a
/// constructor applied to a term, a field or position read, an operator, or a constructor's
/// observer applied to a term.
///
/// The grammar is closed under substituting a term for a name, which is what inlining does to a
/// type a call's argument reaches, so whether a term qualifies does not change between the type
/// inference records and the type a later check derives. It is wider than what the encoding
/// reads ([`in_term_fragment`]): the encoding drops what it cannot read of an antecedent.
pub(crate) fn is_term(e: &TypedExpr) -> bool {
    crate::util::ensure_sufficient_stack(|| match &e.node {
        TypedExprNode::Var(_) | TypedExprNode::Lit(_) => true,
        TypedExprNode::Tuple(elems) => elems.iter().all(is_term),
        TypedExprNode::Record(entries) => entries.iter().all(|entry| is_term(&entry.value)),
        TypedExprNode::NominalCtor { payload, .. } => is_term(payload),
        TypedExprNode::UnaryOp(_, operand, _) => is_term(operand),
        TypedExprNode::BinOp { left, right, .. } => is_term(left) && is_term(right),
        TypedExprNode::Apply { function, argument } => {
            matches!(
                function.node,
                TypedExprNode::Proj(_)
                    | TypedExprNode::Builtin(Builtin::CtorIs(_) | Builtin::CtorPayload(_))
            ) && is_term(argument)
        }
        _ => false,
    })
}

/// What the facts `scope` states say about the value `path` reads, each a predicate over
/// [`REFINEMENT_BINDER`] alone, so that it refines that value's type. A `path` that is no path has
/// none.
///
/// A fact is read through the definitions of the binders it names other than `path`'s root: a
/// binder whose type here is refined by `__elem == 𝑑` ([`defined_as`]) reads as `𝑑`.
/// A-normalization names an `and`'s left operand (`let __anf = x > 0`), so the fact the right
/// operand assumes is `__anf`, which reads as `x > 0`. Each conjunct of the fact is restated with
/// [`REFINEMENT_BINDER`] for each read of `path`. A conjunct that still names another binder is
/// left out, since the refinement would name a binder outside the scope of the type it refines.
///
/// The refined type reaches a tree: a variable's guarded bound keeps the refinement, and a
/// specialization copies the bound into its clone. Each restatement is therefore a duplicate
/// recorded under `path`, whose type it refines. A node copied from a fact or a definition is a
/// copy of it, and the element and a definition's normal form, which are built as throwaways, are
/// births ([`TypedExpr::duplicate_recording_throwaways`]).
///
/// [`REFINEMENT_BINDER`]: crate::ccl::REFINEMENT_BINDER
pub(crate) fn restated_about(
    solver: &mut Solver,
    scope: &dyn ScopeEnv,
    path: &TypedExpr,
) -> Vec<TypedExpr> {
    fn written_about(e: TypedExpr, target: &Path) -> TypedExpr {
        if Path::of(&e).as_ref() == Some(target) {
            return TypedExpr::throwaway(TypedExprNode::Var(Name::elem())).with_ty(e.ty);
        }
        let mut e = e;
        e.map_children(|child| written_about(child, target));
        e
    }
    let Some(target) = Path::of(path) else {
        return Vec::new();
    };
    let mut restated = Vec::new();
    for fact in scope.facts() {
        let read = through_definitions(solver, scope, fact, &target.root, &mut Vec::new());
        for conjunct in crate::ccl::ccl_utils::conjuncts(&read) {
            let about = written_about(conjunct.clone_preserving_ids(), &target);
            if crate::ccl::ccl_utils::free_names(&about)
                .iter()
                .all(|name| *name == Name::elem())
            {
                let _f = crate::ccl::provenance::enter(
                    path.node_id(),
                    "infer.fact_about_path",
                    crate::ccl::provenance::Nature::Machinery,
                );
                restated.push(about.duplicate_recording_throwaways());
            }
        }
    }
    restated
}

/// `e` with each binder it names other than `keep` read through the definition `scope` gives it
/// ([`definition_in`]). `unfolding` holds the binders whose definitions enclose `e`, which are
/// not read again.
fn through_definitions(
    solver: &mut Solver,
    scope: &dyn ScopeEnv,
    mut e: TypedExpr,
    keep: &Name,
    unfolding: &mut Vec<Name>,
) -> TypedExpr {
    if let TypedExprNode::Var(name) = &e.node
        && name != keep
        && !unfolding.contains(name)
        && let Some(definition) = scope
            .binder_type(solver, name)
            .and_then(|ty| definition_in(&ty))
    {
        unfolding.push(name.clone());
        let read = through_definitions(solver, scope, definition, keep, unfolding);
        unfolding.pop();
        return read;
    }
    e.map_children(|child| through_definitions(solver, scope, child, keep, unfolding));
    e
}

/// The term `ty` equates its value with: `𝑑` in `{𝑇 | __elem == 𝑑}`, the refinement
/// [`defined_as`] states, when `𝑑` does not read the element itself.
fn definition_in(ty: &Type) -> Option<TypedExpr> {
    ty.refinements()
        .iter()
        .find_map(|r| match &r.predicate.node {
            TypedExprNode::BinOp {
                left, op, right, ..
            } if op.unrefined() == BinOpKind::Compare(CompareKind::Equals)
                && matches!(&left.node, TypedExprNode::Var(name) if *name == Name::elem())
                && !crate::ccl::ccl_utils::free_names(right).contains(&Name::elem()) =>
            {
                Some(right.as_ref().clone_preserving_ids())
            }
            _ => None,
        })
}

/// Whether `e` addresses a value through a name: the name, read through zero or more fields,
/// positions and constructor payloads. A fact or a derived refinement states something of such
/// a term only, since only a path names a value a scope can read.
pub(crate) fn is_path(e: &TypedExpr) -> bool {
    Path::of(e).is_some()
}

/// `__elem == term`: the refinement that strengthens a term's type to the term's own value.
/// What a query reads of it is through `term`'s paths, so it links the query's subject to what
/// the scope states of them.
pub(crate) fn equal_to(term: &TypedExpr) -> Refinement {
    let elem = TypedExpr::throwaway(TypedExprNode::Var(Name::elem())).with_ty(term.ty.clone());
    let predicate = TypedExpr::throwaway(TypedExprNode::BinOp {
        left: Box::new(elem),
        op: BinOpKind::Compare(CompareKind::Equals),
        right: Box::new(term.clone_preserving_ids()),
        obligation: crate::ccl::expr::CallObligation::default(),
    })
    .with_ty(Type::Base(BaseType::Bool));
    Refinement::born(std::rc::Rc::new(predicate))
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
        // An open tuple's listed positions are read as a tuple's.
        (Type::Tuple(elems) | Type::OpenTuple(elems), Key::Proj(ProjKey::Index(i))) => {
            elems.get(*i).cloned()
        }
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
        check(solver, smt, base, lhs, guard, rhs, scope)
    })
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
}

/// One query: encode it, render it as a script ("The solver"), and decide the script.
fn check(
    solver: &mut Solver,
    smt: &mut Smt,
    base: &Type,
    lhs: &[Refinement],
    assumed: &[Refinement],
    rhs: &[Refinement],
    scope: &dyn ScopeEnv,
) -> Result<bool, SmtError> {
    let ctx = &mut smt.sexprs;
    let mut enc = Encode::new(ctx, scope, base);
    let formula = enc.query(solver, lhs, assumed, rhs)?;
    let (decls, goal_gap) = (enc.decls, enc.goal_gap);
    let commands = script(ctx, decls, formula);
    let text = render(ctx, &commands);
    log::debug!("check\n{text}");
    match (decide(&smt.z3, &text)?, goal_gap) {
        (true, _) => Ok(true),
        (false, None) => Ok(false),
        (false, Some(gap)) => Err(gap),
    }
}

/// The query's commands, without the `check-sat`: one `declare-sort` per uninterpreted sort
/// the constants use, the constants' declarations, and the assertion of `formula`.
fn script(ctx: &Context, decls: Vec<Decl>, formula: SExpr) -> Vec<SExpr> {
    let atoms = ctx.atoms();
    let mut commands = Vec::new();
    let mut declared_sorts = HashSet::new();
    for decl in &decls {
        if let Sort::Uninterpreted(name) = &decl.sort
            && declared_sorts.insert(name.clone())
        {
            commands.push(ctx.list(vec![
                atoms.declare_sort,
                ctx.atom(name.as_str()),
                ctx.numeral(0),
            ]));
        }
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
    Named(String),
    Uninterpreted(String),
}

impl SmtSort {
    fn of(sort: &Sort) -> Self {
        match sort {
            Sort::Bool => SmtSort::Bool,
            Sort::Int | Sort::UIntRange(_) | Sort::TagSet(_) => SmtSort::Int,
            Sort::Named(name) => SmtSort::Named(name.clone()),
            Sort::Uninterpreted(name) => SmtSort::Uninterpreted(name.clone()),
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
    /// The atoms [`Encode::claim`] abstracted, each with the subject `__elem` reads in it and its
    /// constant: atoms that are one term ([`eq_term_modulo_ty_slots`]) about one subject are one
    /// constant.
    abstracted: Vec<(Option<Path>, TypedExpr, SExpr)>,
    /// The first goal atom with no encoding: a model of the query is then no counterexample, so
    /// a satisfiable query answers this error ("Atoms outside the fragment").
    goal_gap: Option<SmtError>,
    /// The SMT sort of each constant declared so far, for [`Encode::smt_sort`].
    constant_sorts: HashMap<SExpr, SmtSort>,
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
            abstracted: Vec::new(),
            goal_gap: None,
            constant_sorts: HashMap::new(),
            assumptions: Vec::new(),
        }
    }

    /// `⋀Γ ∧ ⋀lhs ∧ ¬⋀rhs`: unsatisfiable exactly when the entailment holds.
    fn query(
        &mut self,
        solver: &mut Solver,
        lhs: &[Refinement],
        assumed: &[Refinement],
        rhs: &[Refinement],
    ) -> Result<SExpr, SmtError> {
        self.declare_subject(solver);
        let mut conjuncts: Vec<SExpr> = lhs
            .iter()
            .map(|r| self.claim(solver, &r.predicate, None))
            .collect();
        conjuncts.extend(self.antecedent(solver, assumed));
        for fact in self.scope.facts() {
            let fact = self.claim(solver, &fact, None);
            self.assumptions.push(fact);
        }
        let goals: Vec<SExpr> = rhs
            .iter()
            .map(|r| self.claim(solver, &r.predicate, Some(r)))
            .collect();
        let goal = self.ctx.not(self.ctx.and_many(goals));
        // Gathered after both sides are translated: `Γ` covers a binder first met
        // in the goal as much as one the antecedent mentions.
        conjuncts.append(&mut self.assumptions);
        conjuncts.push(goal);
        Ok(self.ctx.and_many(conjuncts))
    }

    /// Declare the constant the query's subject denotes.
    ///
    /// A scalar base is one constant, declared here so that its sort comes from
    /// the base rather than from whatever a predicate's occurrence of `__elem`
    /// happens to be typed at.
    ///
    /// A base with no sort declares no constant for the subject. A product, nominal or closed
    /// variant base is read by projection, a nominal value's or a variant's tag among the paths,
    /// so each path a predicate reads is declared where it is read ([`Encode::leaf`]), and a
    /// product's range leaves are declared here ([`Encode::declare_range_leaves`]). Any other
    /// base, such as a function or an open variant, is read by nothing the encoding covers: an
    /// atom reading it has no encoding and is abstracted ([`Encode::claim`]), one constant per
    /// term, so a demand the held atoms state is still entailed.
    fn declare_subject(&mut self, solver: &mut Solver) {
        match self.sort(self.base) {
            Some(sort) => {
                self.declare(solver, Path::subject(), sort);
            }
            None => {
                let base = self.base;
                self.declare_range_leaves(solver, &mut Vec::new(), base);
            }
        }
    }

    /// Declare the constant at each range leaf of `ty`, a product at `keys` below the subject,
    /// through its tuple positions and record fields. A range's sort constrains its constant
    /// ([`Sort::membership`]), and a `0..0` leaf leaves the product no value, so the query states
    /// every range leaf whether or not a predicate reads it. The formal model reads a value as in
    /// a type only where it is in every leaf (`Theory.inBase`, `formal/CclFormal/Theory.lean`).
    fn declare_range_leaves(&mut self, solver: &mut Solver, keys: &mut Vec<Key>, ty: &Type) {
        match ty.peel_refinements() {
            Type::UIntRange(n) => {
                let mut path = Path::subject();
                path.keys = keys.clone();
                if !self.vars.contains_key(&path) {
                    self.declare(solver, path, Sort::UIntRange(*n));
                }
            }
            Type::Tuple(elems) | Type::OpenTuple(elems) => {
                for (i, elem) in elems.iter().enumerate() {
                    keys.push(Key::Proj(ProjKey::Index(i)));
                    self.declare_range_leaves(solver, keys, elem);
                    keys.pop();
                }
            }
            Type::Record(fields) => {
                for (name, field) in fields {
                    keys.push(Key::Proj(ProjKey::Field(name.clone())));
                    self.declare_range_leaves(solver, keys, field);
                    keys.pop();
                }
            }
            _ => {}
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
            let e = self.claim(solver, &r.predicate, None);
            self.assumptions.push(e);
        }
        self.subject = enclosing;
    }

    /// A `Bool` term of the query, with each atom outside the fragment a constant ("Atoms outside
    /// the fragment"). The logical connectives are read through, so an atom the encoding has no
    /// rule for costs only itself. `goal` is the refinement a goal term comes from, and the first
    /// goal atom abstracted is recorded against it ([`Encode::goal_gap`]).
    fn claim(&mut self, solver: &mut Solver, e: &TypedExpr, goal: Option<&Refinement>) -> SExpr {
        crate::util::ensure_sufficient_stack(|| {
            match &e.node {
                TypedExprNode::UnaryOp(op, operand, _) if op.unrefined() == UnaryOpKind::Not => {
                    let operand = self.claim(solver, operand, goal);
                    return self.ctx.not(operand);
                }
                TypedExprNode::BinOp {
                    left, op, right, ..
                } if matches!(op.unrefined(), BinOpKind::BoolLogic(_)) => {
                    let (l, r) = (
                        self.claim(solver, left, goal),
                        self.claim(solver, right, goal),
                    );
                    return self
                        .binop(*op, left, right, l, r)
                        .expect("a logical connective has an encoding");
                }
                _ => {}
            }
            match self.proposition(solver, e) {
                Ok(encoded) => encoded,
                Err(message) => {
                    log::debug!("abstracting an atom: {message}");
                    if let Some(body) = goal {
                        self.goal_gap.get_or_insert_with(|| SmtError::Encoding {
                            body: body.clone(),
                            message,
                        });
                    }
                    self.abstraction(e)
                }
            }
        })
    }

    /// The `Bool` constant standing for the atom `e` about the current subject: the one an
    /// earlier occurrence of the same term minted, or a fresh one.
    fn abstraction(&mut self, e: &TypedExpr) -> SExpr {
        if let Some((_, _, atom)) = self
            .abstracted
            .iter()
            .find(|(subject, term, _)| *subject == self.subject && eq_term_modulo_ty_slots(term, e))
        {
            return *atom;
        }
        let symbol = format!("v!{}", self.decls.len());
        let atom = self.ctx.atom(symbol.as_str());
        self.decls.push(Decl {
            symbol,
            sort: Sort::Bool,
            constrained: true,
        });
        self.constant_sorts.insert(atom, SmtSort::Bool);
        self.abstracted
            .push((self.subject.clone(), e.clone_preserving_ids(), atom));
        atom
    }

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
                let (decls, abstracted, assumptions) = (
                    self.decls.len(),
                    self.abstracted.len(),
                    self.assumptions.len(),
                );
                let encoded = self.proposition(solver, &r.predicate);
                if encoded.is_err() {
                    self.vars = vars;
                    self.assumed = assumed;
                    self.decls.truncate(decls);
                    self.abstracted.truncate(abstracted);
                    self.assumptions.truncate(assumptions);
                }
                encoded.ok()
            })
            .collect()
    }

    /// The SMT sort a Cambra type is encoded at, or `None` outside the fragment.
    ///
    /// The sort a name is declared at carries the constraint pinning it to the
    /// Cambra type. [`Sort::declare`] asserts the lower and upper bounds for `UIntRange`.
    fn sort(&self, ty: &Type) -> Option<Sort> {
        match ty.peel_refinements() {
            Type::Base(BaseType::Int) => Some(Sort::Int),
            Type::UIntRange(n) => Some(Sort::UIntRange(*n)),
            Type::Base(BaseType::Bool) => Some(Sort::Bool),
            Type::Base(BaseType::String) => Some(Sort::Named("String".to_string())),
            Type::History { .. } => self.sort(ty.history_parts()?.1),
            Type::Infer(var) => Some(Sort::Uninterpreted(format!("T!{}", var.uid))),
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
                // An SMT-LIB string literal: `"` is doubled, and a character outside printable
                // ASCII, or `\`, which would start an escape, is a `\u{…}` escape. SMT-LIB's
                // characters end at U+2FFFF, so a literal holding a later one has no encoding.
                TypedExprNode::Lit(Lit::String(text)) => {
                    let mut lit = String::from("\"");
                    for c in text.chars() {
                        match c {
                            '"' => lit.push_str("\"\""),
                            ' '..='~' if c != '\\' => lit.push(c),
                            _ if u32::from(c) <= 0x2FFFF => {
                                lit.push_str(&format!("\\u{{{:x}}}", u32::from(c)));
                            }
                            _ => {
                                return Err(format!(
                                    "{} holds {c:?}, past SMT-LIB's last character U+2FFFF",
                                    symbolic(e)
                                ));
                            }
                        }
                    }
                    lit.push('"');
                    Ok(self.ctx.atom(lit))
                }
                TypedExprNode::Lit(Lit::Bool(b)) => Ok(if *b {
                    self.ctx.true_()
                } else {
                    self.ctx.false_()
                }),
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
                    let value = Path::of(argument).ok_or_else(|| unencodable(e))?;
                    let value = self.reroot(value);
                    let tag = self.tag(solver, value)?;
                    Ok(self.ctx.eq(tag, self.ctx.numeral(c.index())))
                }
                // A name, or a read through one: a field, a position or a constructor's payload.
                // Each addresses a leaf of the value the root denotes, and the path is what names
                // that leaf. An `Apply` that is not such a chain addresses no leaf and falls
                // through.
                TypedExprNode::Var(_) | TypedExprNode::Apply { .. } => {
                    if let Some(component) = literal_read(e) {
                        return self.expr(solver, component);
                    }
                    match Path::of(e) {
                        Some(path) => self.leaf(solver, path, &e.ty),
                        None => Err(unencodable(e)),
                    }
                }
                TypedExprNode::UnaryOp(op, inner, _) => {
                    let operand = self.expr(solver, inner)?;
                    let want = match op.unrefined() {
                        UnaryOpKind::Neg => SmtSort::Int,
                        _ => SmtSort::Bool,
                    };
                    self.sorted_operand(e, inner, operand, want)?;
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
                    let want = match op.unrefined() {
                        // Equality is the one operation every sort has, an uninterpreted one and
                        // `String` included, between two terms of one sort.
                        BinOpKind::Compare(CompareKind::Equals | CompareKind::NotEquals) => {
                            match (self.smt_sort(l), self.smt_sort(r)) {
                                (Some(ls), Some(rs)) if ls == rs => None,
                                (Some(ls), Some(rs)) => {
                                    return Err(format!(
                                        "{} compares an SMT {ls:?} with an SMT {rs:?}",
                                        symbolic(e)
                                    ));
                                }
                                _ => {
                                    return Err(format!(
                                        "{} compares a term whose SMT sort is unknown",
                                        symbolic(e)
                                    ));
                                }
                            }
                        }
                        BinOpKind::Arithmetic(_) | BinOpKind::Compare(_) => Some(SmtSort::Int),
                        BinOpKind::BoolLogic(_) => Some(SmtSort::Bool),
                        // `++` has no encoding, which `binop` reports.
                        BinOpKind::Concat => None,
                    };
                    if let Some(want) = want {
                        self.sorted_operand(e, left, l, want.clone())?;
                        self.sorted_operand(e, right, r, want)?;
                    }
                    self.binop(*op, left, right, l, r)
                }
                _ => Err(unencodable(e)),
            }
        })
    }

    /// `𝑙 == 𝑟` or `𝑙 != 𝑟` for two products, nominal values or variants, which have no sort:
    /// equal reads at every leaf ([`Encode::terms_equal`]). Each side is a path or a tuple or
    /// record literal: inlining writes an argument where a callee read its parameter, so
    /// `__elem == t` becomes `__elem == (a: 1, b: 2)`. `None` for any other term.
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
        let negated = match op.unrefined() {
            BinOpKind::Compare(CompareKind::Equals) => false,
            BinOpKind::Compare(CompareKind::NotEquals) => true,
            _ => return None,
        };
        let side = |term: &TypedExpr| {
            Path::of(term).is_some()
                || matches!(
                    term.node,
                    TypedExprNode::Tuple(_) | TypedExprNode::Record(_)
                )
        };
        if !side(left) || !side(right) {
            return None;
        }
        let path_type = |this: &mut Self, solver: &mut Solver, term: &TypedExpr| {
            let path = this.reroot(Path::of(term)?);
            this.path_type(solver, &path)
        };
        let ty = path_type(self, solver, left)
            .or_else(|| path_type(self, solver, right))
            .unwrap_or_else(|| left.ty.clone());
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
            self.terms_equal(solver, left, right, &ty)
                .map(|equal| if negated { self.ctx.not(equal) } else { equal }),
        )
    }

    /// That the terms `l` and `r`, both of type `ty`, are equal: [`Encode::paths_equal`] where
    /// both are paths, and otherwise a product's components pairwise, a literal's component read
    /// as itself ([`literal_component`]) and a path's read through it. A nominal or variant value
    /// is compared at paths only, and a scalar as its encoding.
    fn terms_equal(
        &mut self,
        solver: &mut Solver,
        l: &TypedExpr,
        r: &TypedExpr,
        ty: &Type,
    ) -> Result<SExpr, String> {
        if let (Some(lp), Some(rp)) = (Path::of(l), Path::of(r)) {
            let (lp, rp) = (self.reroot(lp), self.reroot(rp));
            return self.paths_equal(solver, &lp, &rp, ty);
        }
        let components: Vec<(ProjKey, Type)> = match ty.peel_refinements() {
            Type::Record(fields) => fields
                .iter()
                .map(|(name, ty)| (ProjKey::Field(name.clone()), ty.clone()))
                .collect(),
            Type::Tuple(elems) => elems
                .iter()
                .enumerate()
                .map(|(i, ty)| (ProjKey::Index(i), ty.clone()))
                .collect(),
            Type::Nominal(..) | Type::Variant(..) => return Err(unencodable(l)),
            _ => {
                let (lv, rv) = (self.expr(solver, l)?, self.expr(solver, r)?);
                return Ok(self.ctx.eq(lv, rv));
            }
        };
        let component =
            |term: &TypedExpr, key: &ProjKey, ty: &Type| match literal_component(term, key) {
                Some(part) => part.clone_preserving_ids(),
                None => TypedExpr::throwaway(TypedExprNode::Apply {
                    function: Box::new(TypedExpr::throwaway(TypedExprNode::Proj(key.clone()))),
                    argument: Box::new(term.clone_preserving_ids()),
                })
                .with_ty(ty.clone()),
            };
        let mut conjuncts = vec![self.ctx.true_()];
        for (key, ty) in components {
            let (lc, rc) = (component(l, &key, &ty), component(r, &key, &ty));
            conjuncts.push(self.terms_equal(solver, &lc, &rc, &ty)?);
        }
        Ok(self.ctx.and_many(conjuncts))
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

    /// `Err` unless `operand`, encoded as `encoded`, has the SMT sort `want` where `term` reads
    /// it. SMT-LIB refuses an ill-sorted term, and a script the solver refuses is a misencoding
    /// ([`Entailment::of`]), so a term read at another sort has no encoding. An uninterpreted
    /// sort and `String` have equality alone, so neither is ever `want`.
    fn sorted_operand(
        &self,
        term: &TypedExpr,
        operand: &TypedExpr,
        encoded: SExpr,
        want: SmtSort,
    ) -> Result<(), String> {
        match self.smt_sort(encoded) {
            Some(sort) if sort == want => Ok(()),
            Some(SmtSort::Uninterpreted(_)) => Err(format!(
                "{} reads {}, whose type is unsolved, as an SMT {want:?}",
                symbolic(term),
                symbolic(operand)
            )),
            Some(sort) => Err(format!(
                "{} reads {}, an SMT {sort:?}, as an SMT {want:?}",
                symbolic(term),
                symbolic(operand)
            )),
            None => Err(format!(
                "{} reads {}, whose SMT sort is unknown, as an SMT {want:?}",
                symbolic(term),
                symbolic(operand)
            )),
        }
    }

    /// [`Encode::expr`] for a term in a proposition's position: a refinement body or an
    /// operand of a logical connective. A term not of sort `Bool` is not a proposition, and has
    /// no encoding ([`Encode::sorted_operand`]).
    fn proposition(&mut self, solver: &mut Solver, e: &TypedExpr) -> Result<SExpr, String> {
        let encoded = self.expr(solver, e)?;
        self.sorted_operand(e, e, encoded, SmtSort::Bool)?;
        Ok(encoded)
    }

    /// The SMT sort of `encoded`, read off the s-expression the solver sorts: a declared
    /// constant's, a literal's, or an operator's result. `None` for any other s-expression.
    fn smt_sort(&self, encoded: SExpr) -> Option<SmtSort> {
        if let Some(sort) = self.constant_sorts.get(&encoded) {
            return Some(sort.clone());
        }
        match self.ctx.get(encoded) {
            SExprData::Atom("true" | "false") => Some(SmtSort::Bool),
            SExprData::Atom(numeral) if numeral.bytes().all(|b| b.is_ascii_digit()) => {
                Some(SmtSort::Int)
            }
            SExprData::Atom(text) if text.starts_with('"') => {
                Some(SmtSort::Named("String".to_string()))
            }
            SExprData::List([head, ..]) => match self.ctx.get(*head) {
                SExprData::Atom(
                    "not" | "and" | "or" | "xor" | "=>" | "=" | "distinct" | "<" | "<=" | ">"
                    | ">=",
                ) => Some(SmtSort::Bool),
                SExprData::Atom("+" | "-" | "*") => Some(SmtSort::Int),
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
        Ok(match op.unrefined() {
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
            // no integer exponentiation to state it with. `++` concatenates
            // strings, which have equality alone here.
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
    /// says more than an uninterpreted one; when neither is settled, the path's
    /// variable gives the leaf its sort ([`Sort::Uninterpreted`]).
    fn leaf(&mut self, solver: &mut Solver, path: Path, ty: &Type) -> Result<SExpr, String> {
        let path = self.reroot(path);
        self.leaf_at(solver, path, ty)
    }

    /// [`Encode::leaf`] for a path already in the query's frame ([`Encode::reroot`]).
    fn leaf_at(&mut self, solver: &mut Solver, path: Path, ty: &Type) -> Result<SExpr, String> {
        if let Some(e) = self.vars.get(&path) {
            return Ok(*e);
        }
        let settled = |sort: &Sort| !matches!(sort, Sort::Uninterpreted(_));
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
        let mut ty = if path.rooted_at_subject() {
            self.base.clone()
        } else {
            self.scope.binder_type(solver, &path.root)?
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

    /// A body read at a sort other than its own has no encoding, so the query is an
    /// [`SmtError::Encoding`] rather than a script the solver refuses, and the next query is
    /// answered.
    #[test]
    fn a_term_at_another_sort_has_no_encoding() {
        use crate::ccl::{LogicKind, UnaryOpKind};
        let solver = &mut Solver::new();
        let boolean = || Type::Base(BaseType::Bool);
        let truth = || TypedExpr::lit(Lit::Bool(true)).with_ty(boolean());
        let body = |e: TypedExpr| Refinement::born(Rc::new(e));
        let ill_sorted = [
            // An `Int` as a body.
            body(lit(0)),
            // An `Int` under `not`, and a `Bool` under negation.
            body(TypedExpr::unary(UnaryOpKind::Not, lit(2)).with_ty(boolean())),
            body(
                TypedExpr::binop(
                    TypedExpr::var(Name::elem()).with_ty(int()),
                    BinOpKind::Compare(CompareKind::Equals),
                    TypedExpr::unary(UnaryOpKind::Neg, truth()).with_ty(int()),
                )
                .with_ty(boolean()),
            ),
            // A `Bool` ordered, and an `Int` joined by `and`.
            body(
                TypedExpr::binop(truth(), BinOpKind::Compare(CompareKind::Less), lit(1))
                    .with_ty(boolean()),
            ),
            body(
                TypedExpr::binop(lit(0), BinOpKind::BoolLogic(LogicKind::And), truth())
                    .with_ty(boolean()),
            ),
        ];
        for demand in ill_sorted {
            let answer = try_sub(solver, &int(), &[], std::slice::from_ref(&demand), &NoScope);
            assert!(
                matches!(answer, Err(SmtError::Encoding { .. })),
                "{}: {answer:?}",
                symbolic(&demand.predicate)
            );
        }
        let positive = [elem_cmp(CompareKind::Greater, lit(0))];
        assert!(try_sub(solver, &int(), &positive, &positive, &NoScope).unwrap());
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
        let mut scope = BinderScope::default();
        let x = Name::raw("x");
        let y = Name::raw("y");
        scope.push(&x, left.clone());
        scope.push(&y, right.clone());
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
            let mut scope = BinderScope::default();
            let (y, z) = (Name::raw("y"), Name::raw("z"));
            scope.push(&y, variant(&["a"]));
            scope.push(&z, z_ty.clone());
            let lhs = [equal_to(&TypedExpr::var(y).with_ty(variant(&["a"])))];
            let rhs = [equal_to(&TypedExpr::var(z).with_ty(z_ty))];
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
        let err = try_sub(solver, &Type::Base(BaseType::String), &[], &refs, &NoScope).unwrap_err();
        assert!(
            matches!(&err, SmtError::Encoding { .. }),
            "expected an encoding error, got: {err:?}"
        );
    }

    /// `__elem <op> text` as a refinement over `String`.
    fn str_cmp(op: CompareKind, text: &str) -> Refinement {
        let string = Type::Base(BaseType::String);
        Refinement::born(Rc::new(
            TypedExpr::binop(
                TypedExpr::var(Name::elem()).with_ty(string.clone()),
                BinOpKind::Compare(op),
                TypedExpr::lit(Lit::String(text.into())).with_ty(string),
            )
            .with_ty(Type::Base(BaseType::Bool)),
        ))
    }

    /// A string literal encodes as itself, so equality between strings is decided. A quote, a
    /// backslash and a character outside ASCII each stand for themselves: `"\\u{62}"` is six
    /// characters, not `"b"`.
    #[test]
    fn a_string_literal_decides_equality() {
        let solver = &mut Solver::new();
        let string = Type::Base(BaseType::String);
        let entails = |solver: &mut Solver, lhs: Refinement, rhs: Refinement| {
            try_sub(solver, &string, &[lhs], &[rhs], &NoScope).unwrap()
        };
        for text in ["a", "\"", "\\u{62}", "é", "😀"] {
            let equals = str_cmp(CompareKind::Equals, text);
            assert!(
                entails(solver, equals.clone(), str_cmp(CompareKind::NotEquals, "")),
                "{text:?} is not empty"
            );
            assert!(
                !entails(solver, equals, str_cmp(CompareKind::Equals, "b")),
                "{text:?} is not \"b\""
            );
        }
    }

    /// A `String` has equality alone: a term ordering one has no encoding, and neither does a
    /// literal holding a character past U+2FFFF.
    #[test]
    fn a_string_has_equality_alone() {
        let solver = &mut Solver::new();
        let string = Type::Base(BaseType::String);
        let unencodable = |solver: &mut Solver, r: Refinement| {
            let err =
                try_sub(solver, &string, &[], std::slice::from_ref(&r), &NoScope).unwrap_err();
            assert!(
                matches!(&err, SmtError::Encoding { .. }),
                "expected an encoding error, got: {err:?}"
            );
        };
        unencodable(solver, str_cmp(CompareKind::Less, "b"));
        unencodable(solver, str_cmp(CompareKind::Equals, "\u{e0001}"));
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

    /// A goal atom with no encoding costs only itself: a goal the rest decides is proven, an atom
    /// is entailed by itself, and a goal that turns on the atom has no answer.
    #[test]
    fn a_goal_atom_outside_the_fragment_costs_only_itself() {
        use crate::ccl::LogicKind;
        let solver = &mut Solver::new();
        let boolean = || Type::Base(BaseType::Bool);
        let opaque = TypedExpr::lit(Lit::String("s".into())).with_ty(Type::Base(BaseType::String));
        let atom = || {
            TypedExpr::binop(
                TypedExpr::var(Name::elem()).with_ty(int()),
                BinOpKind::Compare(CompareKind::Equals),
                opaque.clone_preserving_ids(),
            )
            .with_ty(boolean())
        };
        let positive = || {
            elem_cmp(CompareKind::Greater, lit(0))
                .predicate
                .as_ref()
                .clone_preserving_ids()
        };
        let body = |e: TypedExpr| Refinement::born(Rc::new(e));
        let either = body(
            TypedExpr::binop(positive(), BinOpKind::BoolLogic(LogicKind::Or), atom())
                .with_ty(boolean()),
        );
        let held = [elem_cmp(CompareKind::Greater, lit(3))];
        assert!(
            try_sub(
                solver,
                &int(),
                &held,
                std::slice::from_ref(&either),
                &NoScope
            )
            .unwrap()
        );
        let alone = [body(atom())];
        assert!(try_sub(solver, &int(), &alone, &alone, &NoScope).unwrap());
        let err = try_sub(solver, &int(), &held, &alone, &NoScope).unwrap_err();
        assert!(
            matches!(&err, SmtError::Encoding { body, .. } if *body == alone[0]),
            "expected the atom's body reported: {err:?}"
        );
    }

    /// An encoding failure leaves the run's Z3 context usable for the next query.
    #[test]
    fn an_encoding_failure_does_not_poison_the_solver() {
        let solver = &mut Solver::new();
        let opaque = TypedExpr::lit(Lit::String("s".into())).with_ty(Type::Base(BaseType::String));
        let unencodable = [elem_cmp(CompareKind::Equals, opaque)];
        assert!(try_sub(solver, &int(), &[], &unencodable, &NoScope).is_err());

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
    /// rejects: `{String | __elem}` is a string where a proposition belongs.
    #[test]
    fn a_body_that_is_not_a_proposition_is_not_encoded() {
        let solver = &mut Solver::new();
        let string = Type::Base(BaseType::String);
        let subject = Refinement::born(Rc::new(
            TypedExpr::var(Name::elem()).with_ty(string.clone()),
        ));
        let err = try_sub(solver, &string, &[], &[subject], &NoScope).unwrap_err();
        assert!(
            matches!(&err, SmtError::Encoding { message, .. } if message.contains("as an SMT Bool")),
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
        fn facts(&self) -> Vec<TypedExpr> {
            Vec::new()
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

    /// `{Int | __elem == 1} <: 0..3` holds, and `{Int | __elem == 3} <: 0..3` and
    /// `{Int | __elem == -1} <: 0..3` do not: the edge demands the range's bound.
    #[test]
    fn a_range_bound_demand_bounds_the_subject() {
        let solver = &mut Solver::new();
        let eq = |n| [elem_cmp(CompareKind::Equals, lit(n))];
        let bound = crate::ccl::infer::solver::rows::range_bound_to_compare(solver, 3, &[]);
        assert!(try_sub(solver, &int(), &eq(1), &bound, &NoScope).unwrap());
        assert!(!try_sub(solver, &int(), &eq(3), &bound, &NoScope).unwrap());
        assert!(!try_sub(solver, &int(), &eq(-1), &bound, &NoScope).unwrap());
    }

    /// A product with a `0..0` leaf has no value, so it entails every demand, a demand about
    /// another leaf included: the query declares every range leaf of a product subject.
    #[test]
    fn an_empty_range_leaf_empties_a_product() {
        let solver = &mut Solver::new();
        let product =
            |a: u64| Type::Record(vec![("a".into(), Type::UIntRange(a)), ("b".into(), int())]);
        let b_is_5 = [Refinement::born(Rc::new(
            TypedExpr::binop(
                subject_field("b"),
                BinOpKind::Compare(CompareKind::Equals),
                lit(5),
            )
            .with_ty(Type::Base(BaseType::Bool)),
        ))];
        assert!(try_sub(solver, &product(0), &[], &b_is_5, &NoScope).unwrap());
        assert!(!try_sub(solver, &product(1), &[], &b_is_5, &NoScope).unwrap());
    }

    /// An open tuple's listed positions are read as a tuple's: `__elem.1` of `{Bool, 0..4, ..}`
    /// is below 4 by its range.
    #[test]
    fn an_open_tuple_position_is_read_at_its_type() {
        let solver = &mut Solver::new();
        let base = Type::OpenTuple(vec![Type::Base(BaseType::Bool), Type::UIntRange(4)]);
        let below = |n: i64| {
            [Refinement::born(Rc::new(
                TypedExpr::binop(
                    TypedExpr::apply(TypedExpr::var(Name::elem()), TypedExpr::proj_index(1))
                        .with_ty(int()),
                    BinOpKind::Compare(CompareKind::Less),
                    lit(n),
                )
                .with_ty(Type::Base(BaseType::Bool)),
            ))]
        };
        assert!(try_sub(solver, &base, &[], &below(4), &NoScope).unwrap());
        assert!(!try_sub(solver, &base, &[], &below(3), &NoScope).unwrap());
    }

    /// A base with no SMT sort declares no subject, and an atom reading the subject is abstracted.
    /// A demand the held atoms state is entailed, and a demand reading the subject that they do not
    /// state has no encoding.
    #[test]
    fn a_base_with_no_sort_is_read_by_nothing() {
        let solver = &mut Solver::new();
        let txn = Type::default_txn_for_tests();
        let boolean = || Type::Base(BaseType::Bool);
        let refinement = |e: TypedExpr| Refinement::born(Rc::new(e.with_ty(boolean())));
        let equal_to = |name: &str| {
            refinement(TypedExpr::binop(
                TypedExpr::var(Name::elem()).with_ty(txn.clone()),
                BinOpKind::Compare(CompareKind::Equals),
                TypedExpr::var(Name::raw(name)).with_ty(txn.clone()),
            ))
        };
        let held = [equal_to("x")];
        assert!(try_sub(solver, &txn, &held, &held, &NoScope).unwrap());
        let always = [refinement(TypedExpr::lit(Lit::Bool(true)))];
        assert!(try_sub(solver, &txn, &[], &always, &NoScope).unwrap());
        let err = try_sub(solver, &txn, &held, &[equal_to("y")], &NoScope).unwrap_err();
        assert!(matches!(err, SmtError::Encoding { .. }), "{err}");
    }
}
