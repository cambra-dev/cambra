//! The CCL expression AST: [`TypedExpr`] / [`TypedExprNode`], the
//! [`TypedBinding`] binding-site struct, the structural traversal helpers, and
//! the [`Branch`] / [`Pattern`] / [`TransactKey`] / [`WriterSite`] support
//! types.

use crate::ccl::infer::solver::Closed;
use crate::ccl::infer::solver::Vars;
use crate::ccl::module_type::AliasType;
use crate::ccl::place::Place;
use crate::ccl::provenance::NodeId;
use smol_str::SmolStr;

use crate::ccl::{
    AggregateKind, BinOpKind, Builtin, FunKind, Label, Lit, Name, ProjKey, Reading, Type,
    UnaryOpKind,
};
use crate::chl_parser::ModulePath;
use crate::chl_parser::ast::Span;

/// Storage introduced by a mutable declaration, independent of its history domain.
/// A borrowed parameter introduces no storage.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StorageKind {
    /// A local accumulator sequenced by its writing loop or statement spine.
    Induction,
    /// A run-owned cell; borrowing it lends its content in the current transaction.
    Cell,
}

impl StorageKind {
    pub fn is_cell(self) -> bool {
        matches!(self, Self::Cell)
    }
}

/// The `writes` field of a [`WriterSite`] decision record — each mutable variable the
/// writer may write, keyed by the variable (`writes.k` for the key spelled `k`, via
/// [`Name::field_key`](crate::ccl::Name::field_key)), holding its new value where the
/// decision writes it. A slot therefore carries which variable it belongs to, which is what
/// lets a second compilation of one program match a store's contents back to its
/// declarations.
pub const F_WRITES: Label = Label::fixed("writes");
pub(crate) const F_ENTRY_ACCESSES: Label = Label::fixed("entry_accesses");
/// The fields of the [`F_ENTRY_ACCESSES`] record: the entry keys a block reads, and the entry
/// keys it writes, each a record from a map's storage key to the tuple of its keys.
pub(crate) const F_ENTRY_READS: Label = Label::fixed("reads");
pub(crate) const F_ENTRY_WRITES: Label = Label::fixed("writes");
// Tags of a **write** and of a **reply tap** on a decision record
// ([`crate::ccl::ccl_utils::writer_decision`]). Each has a value exactly at the positions
// it fires, and its type says so: `` {`fired{𝑉} | `idle} ``. A write under one arm of a
// branch fires on that arm's path only, so a path that leaves the variable alone writes
// nothing to it, and a feed under one arm leaves its tap `` `idle `` on a sibling arm rather
// than appending a value the program never fed.
//
// The tag sits in the one place that cannot disagree with the value; see
// `crate::ccl::ccl_utils::writer_decision` for why a companion `Bool` gate cannot carry a
// domain-restricted value.
/// The tag of a write or a tap that fired at this position, carrying its value.
pub const V_FIRED: Label = Label::fixed("fired");
/// The tag of a write or a tap that did not fire at this position. Nullary: it has no
/// value.
pub const V_IDLE: Label = Label::fixed("idle");

// Field names of a **commit-record** binding — the intermediate representation
// [`crate::ccl::transact_phase`] emits and [`crate::ccl::planning::plan_loops`]
// consumes. A commit-record binding `commits : 𝐼 ⇒ {time, write_targets, decision}`
// per `with begin():` site carries: the commit time `begin(r)` (`time`), the
// history bindings of the write-set keys (`write_targets`, so recognition can
// recover the writer's `write_keys` without a per-key merge), and the writer's
// verbatim `{writes, __to_<defer>*}` decision applied to the mutable variable snapshot at
// that time (`decision`). Only `write_targets`/`decision`
// reach recognition; `time` records the commit clock for the model's honesty.
/// The `time` field of a commit-record binding — the transaction's commit time
/// `begin(r)`, at which the writer's mutable variable snapshots are read.
pub const F_TIME: Label = Label::fixed("time");
/// The `write_targets` field of a commit-record binding — a positional tuple of
/// the write-set keys' history bindings (`write_targets.i` is the history of
/// `write_keys[i]`), the encoding recognition reads a site's `write_keys` off.
pub const F_WRITE_TARGETS: Label = Label::fixed("write_targets");
/// The `decision` field of a commit-record binding — the writer's verbatim
/// `{writes, __to_<defer>*}` decision, applied to the mutable variable snapshot at the
/// commit time. Recognition lifts the writer body out of it.
pub const F_DECISION: Label = Label::fixed("decision");
/// The `write` field of a **per-key commit view** — the value a site's transaction writes
/// to one mutable variable key (``decision ▷ .writes ▷ .k ▷ variant_project(`fired)``). A
/// key's history binding searches the `⧺`-merged per-key views of every site writing it:
/// `{time, write}` per transaction that writes the key (the ``variant_project(`fired)``
/// eliminator drops the rest), the exact record shape the design doc gives `get_prev_txn`'s
/// history argument.
pub const F_WRITE: Label = Label::fixed("write");

/// Whether a binder's references may be discharged to its definiens.
///
/// A `let` telescope entry carries its definiens, so lifting a type past the
/// binder substitutes it (`src/ccl/design/type-inference.md`, "`let` binders and
/// scope exit"). An opaque entry withholds it: the type the binder was bound at
/// is everything a later type learns about it. That is what keeps an initializer
/// no type can name — a mutable variable's value — out of the refinements the
/// body builds.
///
/// Experimental, and meaningful on a [`TypedExprNode::Let`] binder alone: a
/// lambda parameter has no definiens to withhold, and a
/// [`TypedExprNode::MutDecl`] has none inference can write down.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BindingTransparency {
    /// The entry carries its definiens. Written `x = e` in CHL.
    Transparent,
    /// The entry withholds it. Written `x ^= e` in CHL.
    Opaque,
}

/// The identity of a name's **occurrence**: the place the source writes a name the IR
/// holds in a field rather than as a node, or the type expression a binder's annotation
/// writes (`src/ccl/design/provenance.md`, "Name occurrences").
///
/// A `NodeId` that provenance mints, copies, enumerates and folds as it does an
/// expression node's, so the pane-pair maps carry it from `pre-inference` to every copy.
/// Two properties keep it out of a node's value, as [`TypedExpr`] keeps its `node_id`
/// out: a copy states what it does with the id ([`Duplicate`]), so a duplicated binder
/// gets a fresh id and a copy row, and [`PartialEq`] holds for any two occurrences. A
/// bare `NodeId` field would be copied verbatim, putting two live binders on one id,
/// and would take part in structural equality.
#[derive(Debug)]
pub struct Occurrence(NodeId);

impl Occurrence {
    /// The placeholder `Default` and diagnostic throwaways use. It records nothing and
    /// must not persist in a tree, as [`NodeId::PLACEHOLDER`] must not.
    pub(crate) const PLACEHOLDER: Occurrence = Occurrence(NodeId::PLACEHOLDER);

    /// A fresh occurrence, reported to the open recording as
    /// [`TypedExpr::new`] reports a node's mint. Under lowering the caller records it
    /// at the span the source writes the name at.
    pub fn mint() -> Self {
        let id = NodeId::fresh();
        crate::ccl::provenance::on_mint(id);
        Occurrence(id)
    }

    /// The occurrence at an already-minted id: a rebuild that carries an
    /// occurrence it took apart, as [`TypedExpr::preserve`] carries a node's id.
    pub(crate) fn preserve(id: NodeId) -> Self {
        Occurrence(id)
    }

    /// A copy of the occurrence at `origin`, for a binder a pass makes to stand for a
    /// name the tree holds elsewhere: a fresh id with a copy row, as cloning that
    /// occurrence would give.
    pub(crate) fn copied_from(origin: NodeId) -> Self {
        Occurrence(crate::ccl::provenance::copy_id(origin))
    }

    /// The occurrence's provenance identity.
    pub fn id(&self) -> NodeId {
        self.0
    }
}

/// A copy of the binder or name that holds it: a fresh id and a copy row, or the same id
/// ([`Ids`]).
impl Duplicate for Occurrence {
    fn copied(&self, ids: Ids) -> Self {
        Occurrence(ids.of_copy(self.0))
    }
}

/// An occurrence is not part of the value that holds it, so any two compare equal.
impl PartialEq for Occurrence {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

/// What a copy of an expression does with the provenance ids it copies
/// (`src/ccl/design/provenance.md`, "Duplication").
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Ids {
    /// A duplicate: each copied node and occurrence gets a fresh id, recorded as a copy of
    /// its origin.
    #[default]
    Fresh,
    /// Each copied node and occurrence keeps its origin's id, and nothing is recorded. Source
    /// and copy must not both stay in one reachable tree.
    Kept,
}

impl Ids {
    /// The id a copy of the node or occurrence at `origin` takes.
    pub(crate) fn of_copy(self, origin: NodeId) -> NodeId {
        match self {
            Ids::Fresh => crate::ccl::provenance::copy_id(origin),
            Ids::Kept => origin,
        }
    }
}

/// A copy of a value that holds expressions. Expressions are not `Clone`, so every copy
/// states what happens to the provenance ids it copies ([`Ids`]). A type slot's predicates
/// stay shared through their `Rc`s.
pub trait Duplicate: Sized {
    /// A copy whose ids follow `ids`.
    fn copied(&self, ids: Ids) -> Self;

    /// A duplicate ([`Ids::Fresh`]).
    fn duplicate(&self) -> Self {
        self.copied(Ids::Fresh)
    }

    /// A copy at the same ids, recording nothing ([`Ids::Kept`]): a substitution template, a
    /// separately rooted snapshot, or a copy replacing a borrowed source that is then dropped.
    /// It is not a repair for a missing recording: a real duplicate needs one around it.
    fn clone_preserving_ids(&self) -> Self {
        self.copied(Ids::Kept)
    }
}

impl<T: Duplicate> Duplicate for Box<T> {
    fn copied(&self, ids: Ids) -> Self {
        Box::new((**self).copied(ids))
    }
}

impl<T: Duplicate> Duplicate for Vec<T> {
    fn copied(&self, ids: Ids) -> Self {
        self.iter().map(|x| x.copied(ids)).collect()
    }
}

impl<T: Duplicate> Duplicate for Option<T> {
    fn copied(&self, ids: Ids) -> Self {
        self.as_ref().map(|x| x.copied(ids))
    }
}

impl<K: Clone + Eq + std::hash::Hash, V: Duplicate> Duplicate for std::collections::HashMap<K, V> {
    fn copied(&self, ids: Ids) -> Self {
        self.iter()
            .map(|(k, v)| (k.clone(), v.copied(ids)))
            .collect()
    }
}

impl<A: Duplicate, B: Duplicate> Duplicate for (A, B) {
    fn copied(&self, ids: Ids) -> Self {
        (self.0.copied(ids), self.1.copied(ids))
    }
}

/// A binder's user-written type annotation: the type, and the occurrence of the type
/// expression the source writes, `String` in `x: String = 5`. Inference reconciles the
/// type and clears the annotation, so the occurrence lives from lowering to inference.
#[derive(Debug, PartialEq)]
pub struct Annotation {
    /// The annotated type.
    pub ty: Type,
    /// Where the source writes it.
    pub occurrence: Occurrence,
}

impl Annotation {
    /// `ty` at `occurrence`.
    pub fn new(ty: Type, occurrence: Occurrence) -> Self {
        Annotation { ty, occurrence }
    }
}

/// A typed binding site: a named variable together with its type.
///
/// Used in [`TypedExprNode::Lambda`] and [`TypedExprNode::Let`] to carry
/// both the inferred type and any user-written annotation at each binding site.
///
/// `ty` starts as [`Type::Hole`] (lowering placeholder) and is converted to a
/// registered [`Type::Infer`] variable at inference entry; inference then writes
/// **the type the binder is bound at** into it. `user_annotation` is a
/// *pre-inference input only* — lowering writes the source annotation there,
/// inference reconciles it and clears the slot, and no pass downstream may
/// observe one (`infer::api::debug_assert_annotations_cleared`). What survives the
/// clearing is nothing: mutability is answered by
/// [`TypedExprNode::MutDecl`] being the node that binds one.
#[derive(Debug)]
pub struct TypedBinding {
    pub parameter_mode: crate::ccl::place::ParameterMode,
    /// The bound variable name. Carries the binder's identity (`uid`) under
    /// the Barendregt convention; see [`Name`].
    pub name: Name,
    /// The binding occurrence: where the binder is written, and what it was copied
    /// from. One `uid` has an occurrence per copy of its binder.
    pub occurrence: Occurrence,
    /// The type the binder is bound at.
    ///
    /// Starts as [`Type::Hole`] (lowering placeholder); converted to [`Type::Infer`]
    /// at inference entry and written to a concrete type by [`crate::ccl::infer::infer`].
    ///
    /// This is the type *references to the binder* have, which for an annotated
    /// binder is not necessarily its initializer's type: a deref-copy
    /// (`y: Int = x` off a mutable variable `x`) binds `y` at the value type, and a
    /// mutable variable introduction (`x: Mut(V) := init`) binds `x` at the history.
    /// Recording the initializer's type here instead is what forced the
    /// mutability checks to consult `user_annotation` as a proxy.
    pub ty: Type,
    /// User-written type annotation, if any — **cleared at the end of inference**.
    ///
    /// Set by lowering when the source carries an explicit type annotation
    /// (e.g. `x: Int = expr`). A `:=` introduction does *not* use this slot — its
    /// history rides the binder's `ty`, because [`TypedExprNode::MutDecl`] is a
    /// mutable variable introduction by construction. Inference reconciles the inferred type against it,
    /// raising [`crate::ccl::infer::InferError::AnnotationMismatch`] on conflict,
    /// then clears it — a retained annotation is a pre-inference marker that
    /// later passes can only misread.
    pub user_annotation: Option<Annotation>,
    /// Whether a type leaving this binder's scope may read the definiens in the
    /// binder's place. See [`BindingTransparency`].
    pub transparency: BindingTransparency,
    /// Where the binding is written, for the bindings a mutable variable's store is named by:
    /// a `for` loop's target and a mutable variable's declaration
    /// (`src/ccl/design/sites.md`, "Stores"). Passes carry it with the binding, as they carry
    /// a node's [`TypedExpr::site`]; equality leaves it out.
    pub site: Option<std::rc::Rc<crate::ccl::site::Site>>,
}

impl PartialEq for TypedBinding {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
            && self.ty == other.ty
            && self.user_annotation == other.user_annotation
            && self.transparency == other.transparency
    }
}

/// The one parameter of a lambda past inlining, which substitutes every parameter list's
/// arguments (`crate::ccl::inline`).
///
/// # Panics
///
/// When the lambda has a list of other than one parameter.
pub fn one_param(params: &[TypedBinding]) -> &TypedBinding {
    match params {
        [param] => param,
        _ => panic!(
            "past inlining a lambda binds one parameter, got {}",
            params.len()
        ),
    }
}

/// [`one_param`], mutably.
pub fn one_param_mut(params: &mut [TypedBinding]) -> &mut TypedBinding {
    let len = params.len();
    match params {
        [param] => param,
        _ => panic!("past inlining a lambda binds one parameter, got {len}"),
    }
}

/// [`one_param`], by value.
pub fn into_one_param(params: Vec<TypedBinding>) -> TypedBinding {
    let len = params.len();
    <[TypedBinding; 1]>::try_from(params)
        .map(|[param]| param)
        .unwrap_or_else(|_| panic!("past inlining a lambda binds one parameter, got {len}"))
}

impl TypedBinding {
    /// Create an unannotated binding with a [`Type::Hole`] placeholder.
    ///
    /// Use this at lowering time when no type is yet known. The inference pass
    /// converts the `Hole` to a registered inference variable before type-checking.
    pub fn new_unannotated(name: impl Into<Name>, occurrence: Occurrence) -> Self {
        TypedBinding {
            parameter_mode: Default::default(),
            name: name.into(),
            occurrence,
            ty: Type::Hole,
            user_annotation: None,
            transparency: BindingTransparency::Transparent,
            site: None,
        }
    }

    /// Create an annotated binding with a [`Type::Hole`] placeholder and a user annotation.
    ///
    /// Use this at lowering time when the source carries an explicit type annotation
    /// (e.g. `x: Int = expr`). `ty` is still [`Type::Hole`] — the inference pass fills it in.
    pub fn new_annotated(
        name: impl Into<Name>,
        occurrence: Occurrence,
        annotation: Annotation,
    ) -> Self {
        TypedBinding {
            parameter_mode: Default::default(),
            name: name.into(),
            occurrence,
            ty: Type::Hole,
            user_annotation: Some(annotation),
            transparency: BindingTransparency::Transparent,
            site: None,
        }
    }

    /// Attach a user annotation to an already-constructed binding.
    pub fn declare(&mut self, annotation: Annotation) {
        self.user_annotation = Some(annotation);
    }

    /// The annotated type, without the annotation's occurrence.
    pub fn annotation_ty(&self) -> Option<&Type> {
        self.user_annotation.as_ref().map(|a| &a.ty)
    }
}

/// The trait obligation emission placed for a call a trait answers: a trait function's, an
/// operator's, or a method's whose receiver's type was unknown where it stands. What answers the
/// call is that obligation's
/// [`answer`](crate::ccl::infer::solver::traits::TraitObligation::answer), which coalescing carries
/// out (`src/ccl/design/type-inference.md`, "A call reads its obligation's answer").
///
/// A copy of the node holds the same obligation, and a use's copy of a generalized
/// definition holds that use's copy of it, as its types hold the use's copies of their
/// variables. It is the solver's record of the call rather than part of the term, so it is
/// excluded from value equality, as a node's id is.
#[derive(Clone, Default)]
pub struct CallObligation(
    pub Option<std::rc::Rc<crate::ccl::infer::solver::traits::TraitObligation>>,
);

impl CallObligation {
    /// The obligation `obligation` placed for a call.
    pub fn placed(
        obligation: std::rc::Rc<crate::ccl::infer::solver::traits::TraitObligation>,
    ) -> Self {
        CallObligation(Some(obligation))
    }

    /// The obligation, if emission placed one.
    pub fn get(&self) -> Option<&std::rc::Rc<crate::ccl::infer::solver::traits::TraitObligation>> {
        self.0.as_ref()
    }
}

impl TypedExprNode {
    /// The children denote a set, so the content hash is permutation-invariant over them and
    /// the differ reports no permutation of them as a move. See `src/ccl/design/diffing.md`,
    /// "Order-insensitivity where the language is".
    pub fn has_unordered_children(&self) -> bool {
        matches!(
            self,
            TypedExprNode::Record(_)
                | TypedExprNode::DisjointJoin(_)
                | TypedExprNode::Realized { .. }
        )
    }

    /// The slot holding the obligation of the call this node makes, for a node a trait
    /// answers: a trait function, an operator, a method.
    pub fn call_obligation(&self) -> Option<&CallObligation> {
        match self {
            TypedExprNode::TraitFn { obligation, .. }
            | TypedExprNode::BinOp { obligation, .. }
            | TypedExprNode::UnaryOp(_, _, obligation)
            | TypedExprNode::Method { obligation, .. } => Some(obligation),
            _ => None,
        }
    }

    /// Mutable analog of [`call_obligation`](Self::call_obligation).
    pub fn call_obligation_mut(&mut self) -> Option<&mut CallObligation> {
        match self {
            TypedExprNode::TraitFn { obligation, .. }
            | TypedExprNode::BinOp { obligation, .. }
            | TypedExprNode::UnaryOp(_, _, obligation)
            | TypedExprNode::Method { obligation, .. } => Some(obligation),
            _ => None,
        }
    }
}

impl PartialEq for CallObligation {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl std::fmt::Debug for CallObligation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.0 {
            Some(obligation) => write!(f, "{}#{}", obligation.trait_, obligation.uid.0),
            None => f.write_str("_"),
        }
    }
}

/// The expression kind enum for CCL expressions.
///
/// This is the central type of the CCL AST node hierarchy. Every program is a [`TypedExpr`]
/// whose `node` field holds one of these variants.
///
/// Each application has one argument. Ordinary multi-argument CHL calls pack a
/// tuple; calls to functions with `Mut` parameters use chained applications. Compound
/// expressions may appear inline as arguments — [`TypedExprNode::Let`] bindings are
/// optional (unlike strict ANF).
///
/// # Purity invariant
///
/// **Every variant must denote a pure value.**  No variant may carry runtime
/// behaviour that is executed by the CCL pipeline (type inference, lambda
/// elimination, join planning, simplification).  Effects such as I/O or sink
/// dispatch are modelled as data-source/sink registrations in
/// [`crate::ccl::lower::LoweringContext`] and assembled at the program boundary
/// in [`crate::ccl::context::compile_program`], not as AST nodes.
///
/// If you are considering a variant that "does something" rather than
/// representing a value to be computed, model the effect at the boundary
/// instead.  See `src/ccl/CLAUDE.md` for the full rationale.
#[derive(Debug, PartialEq)]
pub enum TypedExprNode {
    /// A call argument that lends a place. Inlining consumes it with its call.
    Borrow(Place),
    /// A literal constant.
    Lit(Lit),

    /// A variable reference by name.
    Var(Name),

    /// A reference to a built-in primitive function.
    ///
    /// Introduced by [`crate::ccl::lambda_elim`] (and [`crate::ccl::planning`])
    /// to refer to combinators such as `id`, `zip`, `curry`, `apply`, the
    /// arithmetic / comparison / logic operators, the unary operators, and the
    /// aggregations.  Replaces the earlier convention of using
    /// [`TypedExprNode::Var`] with magic strings.  The wrapping
    /// [`TypedExpr::ty`] holds the (typically polymorphic, instantiated at the
    /// emission site) function type of the primitive — analogous to how
    /// `Var(name)` carried its type before.
    Builtin(Builtin),

    /// Curried function application: `f(x)` written `x ▷ f` in pipeline style.
    ///
    /// Multi-argument calls nest left: `f(x)(y)` becomes
    /// `Apply(Apply(Var("f"), x), y)`.
    ///
    /// Note: `crate::interpreter::Apply` is an unrelated operator struct.
    Apply {
        /// The function being applied.
        function: Box<TypedExpr>,
        /// The argument passed to the function.
        argument: Box<TypedExpr>,
    },

    /// Pure type-level assertion that re-views `value` under `target`.
    ///
    /// `cast(value, target)` does not change `value`'s runtime data — it
    /// asserts that `value` may be viewed at `target`.  Every `target` lowering
    /// emits today is `Fun(Refinement(_, _), _)`: a function type whose domain
    /// carries a refinement predicate, so the cast attaches a refinement to a
    /// function's domain.  Lowering emits it for list-comprehension filters,
    /// for-loop `if`-guards, and `groupby` (see
    /// [`crate::ccl::ccl_utils::make_cast`]).  That is a fact about today's
    /// lowerings, not a contract: the one arm that *requires* the shape asserts
    /// it where it needs it ([`crate::ccl::lambda_elim`]'s cast-wrapped lambda).
    ///
    /// The refinement is attached constructively: inference's `emit_cast`
    /// decomposes `value`'s type and re-wraps its domain, rather than
    /// discharging a `value_ty <: target` edge. No such edge exists: the
    /// refinement lattice is strict (`unrefined ⊀ refined`), and the target
    /// lowering emits for a comprehension is a **data** function, whose domain is
    /// invariant rather
    /// than contravariant.  Re-wrapping stacks the refinement onto any the
    /// value already carries, so nested casts compose (nested list
    /// comprehensions).  `target`'s predicate is inferred by the
    /// same `emit_annotation_predicates` / `coalesce_type_predicates` path as
    /// any refinement-bearing type.  A *covariant* refinement (e.g. casting
    /// `Int` to `{Int | p}`) has no such construction and is rejected —
    /// acquiring a value-level refinement is a runtime/SMT-checked narrowing,
    /// which `Cast` does not perform.
    ///
    /// `target` is the lowering-time *specification* (its domain/codomain
    /// are typically `Type::Hole`, carrying only the refinement); the
    /// resolved cast type lands on [`TypedExpr::ty`] after inference — the
    /// same split as [`TypedExpr::user_annotation`] vs `ty` elsewhere.
    ///
    /// `Cast` denotes a pure value (it re-views another value), so it
    /// satisfies the CCL purity invariant.  At runtime it is a no-op:
    /// op-conversion compiles `value` and discards the wrapper, because the
    /// refinement on the type has already been consumed by planning.
    ///
    /// TODO: the name `Cast` is more general than the current
    /// implementation, which only honours `Fun(Refinement(_, _), _)`
    /// targets.  Either generalize to the full `𝑈 ⇒ 𝑇` semantics or
    /// rename narrower (`Refine`, `AssertDomain`).  See
    /// `src/ccl/design/type-inference.md` for the migration plan.
    Cast {
        /// The value being re-viewed under `target`.
        value: Box<TypedExpr>,
        /// The target type to view `value` at — a `Fun(Refinement(_, _), _)`
        /// carrying the domain refinement to acquire.
        target: Type,
    },

    /// The judgment `key : domain` that a key is among a collection's keys, as a `Bool`.
    /// It appears only in a refinement predicate: the checked lookup's answer
    /// (`src/ccl/design/collections.md`, "The checked lookup's refinement").
    ///
    /// `domain` describes the actual positions, projecting any hidden key witness
    /// through the collection value. It may be an inference variable; constructing
    /// this judgment does not read its bounds.
    Member {
        /// The key the judgment is about.
        key: Box<TypedExpr>,
        /// The key-to-value function whose keys `domain` describes, `𝑐 ▷ Indexable::values`
        /// for a lookup of `𝑐`, so a diagnostic prints the judgment as `key in keys(𝑐)`.
        ///
        /// Only diagnostics read it. It is no child of the node: a pass neither rewrites nor
        /// scope-checks it, so after a substitution it still names the collection the lookup
        /// read where it was typed. A rebuild shares it, as a type shares
        /// [`WitnessProjection::term`](crate::ccl::WitnessProjection), so no pass mints or
        /// copies its nodes. The domain carries the judgment's meaning. `None` in a goal the
        /// solver builds for itself and never prints.
        collection: Option<std::rc::Rc<TypedExpr>>,
        /// The projected domain's inference position, where proofs draw edges.
        domain: Type,
        /// The eliminated values type during inference, so the stamp reads
        /// the producer's actual domain rather than the proof's demands on it.
        /// Discarded after materialization.
        source: Option<Type>,
    },

    /// A comprehension kept in surface form: `[element for … if …]`, one
    /// [`Generator`] per `for` clause, each holding the guards that follow it.
    ///
    /// Lowering builds this node and [`crate::ccl::comprehension`] turns it into
    /// the `cast`/`λ`/`▷` encoding before inference.
    Comprehension {
        /// The generators, in source order. At least one.
        generators: Vec<Generator>,
        /// The element expression, under every generator's binder.
        element: Box<TypedExpr>,
    },

    /// A binary operation.
    BinOp {
        /// The left-hand operand.
        left: Box<TypedExpr>,
        /// The operation kind.
        op: BinOpKind,
        /// The right-hand operand.
        right: Box<TypedExpr>,
        /// The obligation of the operator's trait that emission placed, for an operator
        /// that requires one. Empty before emission and after inference.
        obligation: CallObligation,
    },

    /// A unary operation, with the obligation of the operator's trait as
    /// [`BinOp`](Self::BinOp) holds it.
    UnaryOp(UnaryOpKind, Box<TypedExpr>, CallObligation),

    /// A lambda abstraction over a list of parameters.
    ///
    /// The argument is the product of the parameters' types: the product of one type is that
    /// type, so a single parameter binds the whole argument, and the product of none is the
    /// unit. With two or more, the argument is a tuple and each parameter binds one component;
    /// a later parameter's type may read the earlier ones, so the argument's type is a
    /// dependent tuple ([`Type::params_domain`]). A list never binds a 1-tuple's component: a
    /// parameter whose type is `{T,}` binds the 1-tuple whole.
    ///
    /// Each parameter's `ty` starts as [`Type::Hole`] on unannotated lambdas from
    /// lowering; [`crate::ccl::infer::infer`] (via Cambra's inference algorithm) fills it with the
    /// inferred concrete type or a `Type::Infer` variable before
    /// compilation. A later parameter's type reads an earlier one by name.
    ///
    /// Note: `crate::interpreter::Lambda` is an unrelated operator struct.
    Lambda {
        /// The bound parameters, outermost first, each with its name and inferred/annotated
        /// type.
        params: Vec<TypedBinding>,
        /// The lambda body.
        body: Box<TypedExpr>,
    },

    /// An aggregation over a function (including, and usually being, a collection)
    /// Computes the aggregate over the codomain of the function, which in the case of
    /// a collection is the elements of the collection.
    Aggregate {
        /// Expression being aggregated over.  Must be of type `Fun`
        input: Box<TypedExpr>,
        /// The type of aggregation to do (e.g. sum, max)
        kind: AggregateKind,
    },

    /// A let binding: `let name = value in body`.
    ///
    /// Binds `name` to `value` within `body`. Unlike strict ANF, `value`
    /// may be any `TypedExpr`, not only an atomic term.
    Let {
        /// The bound name and its type.
        ///
        /// `binding.ty` mirrors `bound_expr.ty` after inference and is filled
        /// in by [`crate::ccl::infer::infer`]. `binding.user_annotation` carries any
        /// user-written type annotation on the binding site (e.g. `x: Int = expr`),
        /// which inference checks for compatibility with the inferred expression type.
        binding: TypedBinding,
        /// The expression being bound.
        bound_expr: Box<TypedExpr>,
        /// The expression in which `binding.name` is in scope.
        body: Box<TypedExpr>,
    },

    /// A `run` statement in a module being lowered: the run `name` of `module`,
    /// declared by the statement at `statement`, with the rest of the declaring
    /// module in `body` (`docs/modules.md`, "A module lowers once").
    /// `arguments` are the parameters the statement passes value arguments
    /// for, each bound above the node, and `modules` each module argument, by
    /// its parameter: the module's spelling in the declaring module, or `None`
    /// when that module has errors of its own, and the argument's span. `types`
    /// are its type arguments, each with its parameter and its span, lowered
    /// where the statement stands, and `consts` the term each `const` parameter
    /// takes, over the declaring module's `const` parameters.
    ///
    /// Exists only between lowering and linking. Linking replaces it with the
    /// run's chain around `body`, so no pass after it sees one, and each has an
    /// unreachable arm for one.
    Run {
        name: SmolStr,
        module: ModulePath,
        statement: Span,
        arguments: Vec<SmolStr>,
        modules: Vec<(SmolStr, Option<crate::ccl::names::QualifiedName>, Span)>,
        types: Vec<(crate::ccl::names::QualifiedName, Span, Type)>,
        consts: Vec<(
            crate::ccl::constant::ConstParam,
            crate::ccl::constant::ConstTerm,
        )>,
        body: Box<TypedExpr>,
    },

    /// A type alias declaration: `let type name = ty in body`.
    ///
    /// Binds no value. Lowering expands every use of the alias to `ty`, so the node
    /// holds `ty` where the alias is declared, and nothing refers to `name`.
    /// [`crate::ccl::uniquify`] resolves the free names of `ty`'s refinement
    /// predicates in the scope the declaration sees, then replaces the node with
    /// `body`, so no pass after it sees one (`src/ccl/design/ir.md`, "Type
    /// aliases resolve where they are declared").
    LetType {
        /// The alias's spelling, for rendering.
        name: String,
        /// The type, or the Module type, the alias names.
        ty: AliasType,
        /// The rest of the block the alias is declared in.
        body: Box<TypedExpr>,
    },

    /// A list literal: `[e0, e1, ...]`.
    ///
    /// Represents Python list syntax directly in the CCL tree. Elements may be
    /// arbitrary expressions (not restricted to [`Lit`]).
    ///
    /// Distinct from [`TypedExprNode::Tuple`] (unnamed product type) and from the
    /// function-encoding of lists used at the operator-graph level.
    List(Vec<TypedExpr>),

    /// Multi-way conditional branching on boolean guards.
    ///
    /// Multi-way dispatch — the single construct for both **logical**
    /// (guard-based) and **structural** (variant-tag) branching, and for
    /// combinations of the two.
    ///
    /// Each [`Branch`] carries an optional structural [`Pattern`] (match a
    /// variant tag of `scrutinee`, binding its payload) and an optional
    /// boolean `guard`. Branches are evaluated top-to-bottom; the first
    /// whose pattern matches *and* whose guard is `true` wins. A branch may
    /// have both a pattern and a guard — that is "match on structure and
    /// logic at the same time".
    ///
    /// - **Pure `if`/`elif`/`else`:** `scrutinee` is `None` and every branch
    ///   is guard-only (`pattern: None`). Guards are constrained to
    ///   [`Type::Base`]`(`[`BaseType::Bool`](crate::ccl::BaseType::Bool)`)`.
    /// - **Pattern match:** `scrutinee` is `Some(_)`; each pattern branch
    ///   constrains the scrutinee to a [`Type::Variant`] whose tags are the
    ///   branch tags, binding each payload at the per-tag narrowed type.
    ///
    /// NOTE: All branch bodies must currently infer the **same** type.
    /// Mismatched body types are a hard
    /// [`crate::ccl::infer::InferError::TypeMismatch`] rather than producing
    /// a sum type ([`Type::Variant`]).
    Case {
        /// Optional scrutinee whose variant tag the structural branches
        /// match. `None` for pure guard-based dispatch (the classic
        /// `if`/`elif` chain).
        scrutinee: Option<Box<TypedExpr>>,
        /// Ordered list of branches.
        branches: Vec<Branch>,
        /// The constructors that an `unreachable` arm states did not build the scrutinee, which
        /// have no branch (`src/ccl/design/type-inference.md`, "Unreachable arms"), and whether
        /// an unwrap `x!` states them in place of a written arm. Lowering records them, and
        /// inference keeps each by proving it or requiring it of the scrutinee's type. Empty for
        /// a `Case` whose arms name no constructors. A refinement-blind check, and lambda
        /// elimination's coverage assertion, read this set in place of a proof.
        refuted: Refuted,
    },

    /// `raise value`: the exception `value`, which ends the path it stands on
    /// (`docs/chl-spec.md`, "Exceptions"). It has no value of its own: it stands at whatever
    /// type its position expects and contributes nothing to a join. Exception elimination
    /// replaces every one after inlining (`src/ccl/design/ir.md`, "Exceptions").
    Raise { value: Box<TypedExpr> },

    /// `try: body except 𝑇₁ as 𝑒₁: handler₁ …`: `body`'s value, or, where it raises an
    /// exception whose type is a subtype of some `𝑇ᵢ`, the first such handler's value with the
    /// exception bound (`docs/chl-spec.md`, "Exceptions"). Exception elimination replaces every
    /// one after inlining.
    Try {
        body: Box<TypedExpr>,
        handlers: Vec<Handler>,
    },

    /// A method not yet resolved: the function of the application
    /// `(𝑥, 𝑎…) ▷ method(m; N₁::m, …)` that a method call `𝑥.m(𝑎…)` lowers to
    /// (`src/ccl/design/nominal-types.md`, "Method calls"). Each candidate is a nominal type
    /// declaring a method `name`. Inference replaces the node with the candidate the
    /// receiver's type names, so none survives inference.
    Method {
        name: String,
        /// The number of arguments the call passes after the receiver. With any, the
        /// application's argument is the tuple of the receiver and those, and the receiver
        /// is its first component; otherwise the argument is the receiver.
        args: usize,
        candidates: Vec<MethodCandidate>,
        /// The obligation of a call emission deferred, its receiver's type unknown where
        /// the call stands, which selects the candidate once that type arrives. Empty
        /// before emission, and for a call emission resolved where it stands.
        obligation: CallObligation,
    },

    /// A function of an instance not chosen yet: what `summon(Area(_))::area` and `a::area`,
    /// under `requires a: Area(S)`, lower to (`src/ccl/design/type-inference.md`, "Trait
    /// functions").
    ///
    /// Typed by the trait's signature at an obligation over `operands`, which stay in the
    /// node as type slots. Coalescing replaces the node with what that obligation's answer
    /// says: the function of the instance answering it, or, for a collection's `elements`, the
    /// collection. None survives inference.
    TraitFn {
        trait_: crate::ccl::infer::solver::traits::Trait,
        function: SmolStr,
        /// The trait's operand types at this use: as the trait type states them from
        /// lowering, a hole where it writes `_`, and with each hole a fresh variable from
        /// emission.
        operands: Vec<Type>,
        /// The associated types the trait type states, by name, which emission normalizes as
        /// it does `operands`.
        assoc: Vec<(crate::ccl::infer::solver::traits::Assoc, Type)>,
        /// The obligation emission placed for the call. Empty before emission.
        obligation: CallObligation,
    },

    /// Tagged variant constructor: `` `Tag(payload) ``.
    ///
    /// Produces a [`Type::Variant`] containing a single tag whose payload type
    /// is inferred from `payload`. Width-subtyping then lets the resulting
    /// singleton variant flow into any consumer expecting a superset of tags.
    VariantCtor {
        /// The tag.
        tag: Label,
        /// The label occurrence of the tag the source writes.
        tag_occurrence: Occurrence,
        /// Payload expression.
        payload: Box<TypedExpr>,
    },

    /// A nominal type's constructor applied to its payload, `N::c(payload)`: a value of
    /// [`Type::Nominal`] `N` at arguments inference reads off the payload
    /// (`src/ccl/design/nominal-types.md`, "Constructors"). Where [`VariantCtor`](Self::VariantCtor)
    /// builds a one-tag structural variant that width-subtypes into wider ones, this builds
    /// a value related only to `N`. A runtime value of either is the union row its tag
    /// names, which is how `lambda_elim` lowers both.
    ///
    /// Lowering builds one only as the body of the function a constructor with parameters
    /// declares, whose parameter annotation states the constructor's parameter type
    /// refinements included, and as the value of a constructor that declares none.
    NominalCtor {
        /// The declaration whose constructor this is.
        decl: std::rc::Rc<crate::ccl::nominal::NominalDecl>,
        /// The constructor's name.
        ctor: SmolStr,
        /// The constructor's payload ([`crate::ccl::nominal::NominalCtor::payload`]).
        payload: Box<TypedExpr>,
    },

    /// A root cell: a set of scalar-variable **keys** sharing one
    /// sequencing domain, driven by concurrent **writers** that read the
    /// shared mutable variables and propose per-position writes.
    ///
    /// The **domain-parameterized recurrence carrier**, born in
    /// [`crate::ccl::planning::plan_loops`] and consumed at operator
    /// conversion. It denotes a pure value — the mutable variable **record** `{key:
    /// ⟦key⟧}`, each field a key's history `Fun(domain, V)` — so a variable
    /// read is the record projection `__hist.key` (an `Apply` of `Proj(field)`
    /// to the `__hist` binder). Serialization and the mutable variable↔writer cycle are
    /// the *operator's* runtime behaviour (a cyclic `FanOut`), not the node's
    /// denotation — exactly as the induction/commit store realizes the recurrence.
    ///
    /// Op-conversion dispatches on [`domain`](Self::Transact::domain): a
    /// concrete iteration domain → the position-driven `InductionStore` changelog
    /// (the induction case — one carry-complete, commit-gated writer, the
    /// no-conflict dual of the commit store); [`Type::Txn`] → the concurrent
    /// commit operator (multiple writers, serialize + retry).
    Transact {
        /// The mutable variable keys — one per scalar mutable variable sharing this node's
        /// sequencing domain. Each carries its `init`, the seed: the value it holds before
        /// the domain's first position. The node
        /// denotes the mutable variable **record** `{key.field_key(): Fun(domain, V)}`; a
        /// variable read is a projection `__hist.key`. A single-key `Transact` is
        /// the one-accumulator case.
        keys: Vec<TransactKey>,
        /// The writers, in declaration order. Each reads/writes a footprint of
        /// keys (its read-set / write-set) and proposes a per-position decision
        /// record. An induction-domain `Transact` has exactly one writer (a `mut`
        /// loop, whose footprint is all its accumulators).
        writers: Vec<WriterSite>,
        /// The node's **sequencing domain** — the index of every key's history
        /// `Fun(domain, V)`. A concrete iteration domain for a `mut`
        /// accumulator (the loop's induction domain); [`Type::Txn`] for a
        /// transactional commit clock (later increment). Op-conversion
        /// dispatches the engine on it.
        domain: Type,
        /// A nested `Transact`'s **writer parameter** — the `(enclosing, position)` pair
        /// `lambda_elim` merged the two loops' binders into — or `None` for a
        /// top-level `Transact`, whose writers take the snapshot tuple alone.
        ///
        /// An inner loop is one recurrence per position of the loop around it, so a
        /// nested `Transact` is the top-level `Transact` lifted **pointwise** over that
        /// context: every component denotes under the enclosing argument what it
        /// denotes on its own. Each key's `init` is `Fun(parameter, V)` — the inner
        /// loop seeds from wherever the enclosing one had got to — and each writer's
        /// `body` is `Fun((parameter, (snap…, item)), decision)`. The `source` is the
        /// one component curried instead, `Fun(enclosing, Fun(domain, item))`, because
        /// a collection is what it has to be for the planner to stage it.
        ///
        /// Stated rather than rebuilt from `enclosing` and `domain`, because the pair
        /// carries refinements neither component does: `lambda_elim` lifts a filter on
        /// the inner binder onto the pair, where it reads `__elem.1`, and a rebuilt
        /// `(enclosing, domain)` drops it. The rebuilt type is the weaker one, so the
        /// difference surfaces as the seed failing a check the body passes.
        parameter: Option<Type>,
    },

    /// A mutually recursive definition group:
    /// `letrec b₁ = e₁; …; bₙ = eₙ in body`.
    ///
    /// Every binding's name is in scope in **every** binding's body and in
    /// `body` — mutual recursion.  Well-formedness requires the recursion to
    /// be *guarded*: on every cycle of the group's reference graph at least
    /// one reference must go through a "previous value" accessor
    /// ([`Builtin::GetPrevSeq`], and later `get_prev_txn`), so values at any
    /// position of the sequencing domain depend only on strictly earlier
    /// positions.  [`crate::ccl::letrec::check_letrec_causal`] enforces
    /// this; see `src/ccl/design/mutability.md` ("The model: histories and causal recursion" / "`LetRec`").
    ///
    /// This is the general node for loops, transactions, and future
    /// recursive definitions: the unified phase (design doc, "The unified
    /// phase") rewrites every mutable variable's history, commit-record
    /// stream, and feed output into one letrec, and operator conversion
    /// *recognizes patterns* in the group (a `get_prev_seq`-guarded
    /// self-cycle is a fold; a commit-record binding read through
    /// `get_prev_txn` is a root cell) to pick the engine.
    /// The induction `mut_elim` emits it for every mutation loop, and
    /// `transact_phase` emits it for every cell transaction block, both
    /// as causal groups. The group then travels — bodies point-freed — through
    /// `channelize` and `lambda_elim`; `planning::plan_loops` runs *after*
    /// `lambda_elim` on the point-free normal form and lowers every recognized
    /// group onto the domain-parameterized [`Transact`](Self::Transact) node.
    /// A `LetRec` therefore does not survive to planning — a group reaching
    /// op-conversion unrecognized is treated as unreachable rather than guessed.
    ///
    /// The node denotes a pure value (the unique solution of the causal
    /// group, by induction along the domain order), so it satisfies the CCL
    /// purity invariant.
    LetRec {
        /// The mutually recursive definition group. Every binding's name is
        /// in scope in every binding's body (and in `body`). Each binding
        /// carries its full type (generated concretely by the unified phase).
        bindings: Vec<(TypedBinding, TypedExpr)>,
        /// The continuation, with the whole group in scope.
        body: Box<TypedExpr>,
    },

    /// The functions an `impl` or `instance` block declares, which reach each other in any order
    /// (`docs/chl-spec.md`, "Associated functions and methods").
    ///
    /// Every binding's name is in scope in every binding's body and in `body`, as in a
    /// [`LetRec`](Self::LetRec), but no binding reaches itself: the group means the `Let`s
    /// that bind each function after the functions it calls. Which those are is decided
    /// by inference, which resolves the block's method calls, so lowering builds the group
    /// in source order and inference rewrites it into those `Let`s
    /// (`src/ccl/design/nominal-types.md`, "Associated functions"). No pass after
    /// inference meets one.
    DefGroup {
        /// The block's functions, in source order, each bound as a `Let` would bind it.
        bindings: Vec<(TypedBinding, TypedExpr)>,
        /// The continuation, with the whole group in scope.
        body: Box<TypedExpr>,
    },

    /// A statement `for` loop, mirroring the CHL construct directly:
    /// `for target in iter: body`. Value `Unit`.
    ///
    /// A **pre-phase surface-structure node** in the same transient class as
    /// [`TypedExprNode::Defer`]: a pure placeholder no pass executes,
    /// eliminated wholesale by the unified letrec phase
    /// (src/ccl/design/mutability.md, "mut_elim: eliminating overwrite mutability"). Lowering emits
    /// it for mutation loops whose bodies carry no feeds or yields; the
    /// phase rewrites it — with the [`TypedExprNode::MutWrite`]s inside —
    /// into a causal [`TypedExprNode::LetRec`]. No pass downstream of the
    /// phase may observe it; operator conversion rejects it explicitly.
    For {
        /// The loop's position, bound in `body` to each position of the source's domain.
        /// A loop lowering builds as `𝑠 ≫ (λ 𝑥 → body)` binds its position when
        /// `comprehension::index_loop` rewrites it before inference; a `For` reaches inference
        /// unrewritten, so it binds its own, and the recurrence `mut_elim` builds binds the
        /// same name.
        /// A name with no type slot: its type is the source's domain
        /// (`crate::ccl::mut_elim::loop_domain`).
        /// Boxed so the variant is no larger than a `Let`, which sizes every node.
        position: Box<Name>,
        /// The iteration binder, bound in `body` to the source's element at `position`,
        /// `position ▷ iter`. An element's type may read its position, as a group's reads
        /// its key.
        target: TypedBinding,
        /// The iteration source — a `Fun(D, T)` whose domain drives the loop.
        iter: Box<TypedExpr>,
        /// The per-iteration statement chain (`Let`s / `ExprStmt`-sequenced
        /// `MutWrite`s), value `Unit`. Reads of mutable variables are bare
        /// `Var`s — read-your-writes shadowing is the phase's job, not
        /// lowering's.
        body: Box<TypedExpr>,
    },

    /// A mutable variable's **introduction**: `x := init` (or `x: Mut(V, D) := init`),
    /// binding `x` as a mutable variable over `body`.
    ///
    /// The surface marker for the `:=` operator's *declaring* half, paired with
    /// [`TypedExprNode::MutWrite`] for its *writing* half. Both are eliminated by
    /// the unified phase (`transact_phase` / `mut_elim`), which turns the pair into
    /// one `letrec` recurrence (a loop-carried accumulator) or a chain of shadowing
    /// `Let`s (the degenerate sequential domain).
    ///
    /// **This is the only node that binds a mutable variable.** That is the point: it makes
    /// "is this binder mutable?" a question about the *node* rather than about a
    /// type that happened to survive inference. A [`TypedExprNode::Let`] cannot bind
    /// one — an initializer that is a mutable variable *reads* there (derefs), exactly as a
    /// mutable variable read does in any other value position — so no discipline rule is
    /// needed to reject the alias `b = a` would otherwise create. Before this node
    /// existed, an introduction was a `Let` carrying a `Mut` annotation, and every
    /// pass that needed to recognize one consulted that annotation as a proxy for
    /// the declaration.
    ///
    /// A `Lambda` param *can* still bind a mutable variable: that is a borrowed parameter,
    /// where the mutable variable genuinely crosses a function boundary.
    MutDecl {
        /// Fixed by the declaration, not inferred from the history's domain.
        storage: StorageKind,
        /// The mutable variable's binder. Its `ty` is the history `Mut(V, D)`.
        binding: TypedBinding,
        /// The seed — the mutable variable's value at the first position of its domain.
        /// One *contribution* to `V`, not its definition: the value type is the
        /// join over the seed and every write.
        init: Box<TypedExpr>,
        /// The expression over which `binding.name` is a live mutable variable.
        body: Box<TypedExpr>,
    },

    /// One write to a `Mut`-declared variable: `name = value` inside a
    /// [`TypedExprNode::For`] body. Value `Unit`.
    ///
    /// `name` is a *reference* to the enclosing plain-`let` binding that
    /// introduced the variable (not a binder): uniquify and substitution
    /// treat it exactly like a `Var` use. Bare `Var(name)` reads inside
    /// `value` are ordinary reads of that binding — the value *before* this
    /// write.
    ///
    /// Same transient class as [`TypedExprNode::For`] — eliminated by the
    /// unified phase, which threads the write through the letrec recurrence.
    MutWrite {
        /// The place written, with an empty path for an overwrite of the whole variable.
        place: Place,
        /// The value written to that place.
        value: Box<TypedExpr>,
    },

    /// A tuple constructor: `(e0, e1, ...)`.
    ///
    /// Fields are named `_0`, `_1`, … (via [`crate::interpreter::tuple_field`]). A record
    /// extent compiles to a [`crate::interpreter::tile_operators::MakeRecord`] and a function
    /// extent to a [`crate::interpreter::tile_operators::Zip`]
    /// (`src/interpreter/design-operators.md`, "A product value is a record of tiles").
    Tuple(Vec<TypedExpr>),

    /// The arguments of a call that passes other than one, `f(a, b)` or `f()`: the
    /// parameter list the callee must take, which a tuple passed as one argument, `f((a, b))`,
    /// is not (`docs/chl-spec.md`, "Parameter lists").
    ///
    /// Only lowering mints it and only inference reads it: it stands as an [`Apply`]'s
    /// argument, possibly under the `let`s A-normalization names its operands with, and
    /// inference checks the call's arity against the callee's parameter list
    /// ([`crate::ccl::ty::FunBinder::Parameters`]) and then rewrites it to the tuple of its
    /// components, which is how every later pass passes several values.
    ///
    /// [`Apply`]: TypedExprNode::Apply
    Arguments(Vec<TypedExpr>),

    /// A first-class projection morphism `.n` (tuple) or `.name` (record).
    ///
    /// `Proj(k)` represents the morphism `λ t → t.k` in point-free form.
    /// Tuple projection `t.n` is lowered as `Apply(Proj(Index(n)), t)`.
    /// Introduced by lowering; absent in the higher-level design.
    Proj(ProjKey),

    /// A record constructor: `{field: expr, ...}`.
    ///
    /// Lowered from Python dict literals with bare identifier keys.
    /// Field access `r.field` lowers to `Apply(r, Proj(ProjKey::Field("field")))`.
    Record(Vec<RecordEntry>),

    /// A reference to an externally-registered data source, identified by name.
    ///
    /// Emitted by [`crate::ccl::lower`] when a zero-argument call is recognised
    /// as a registered source (e.g. `testsource1()` or `__stdinvalues()`).
    /// [`crate::ccl::infer`] resolves it to a `Fun(DataSource(name), output_type)`
    /// via the source registry; [`crate::interpreter::operator_conversion`] compiles it to
    /// the appropriate reader operator.
    ///
    /// The second field lists the leaves the node reads, each a path of keys through nested
    /// tuples and records. An empty list reads every field of a source's values. One path
    /// makes the node's values that leaf's type. Two or more make them the tuple of the leaves'
    /// types, in the order of the list. Projection pruning
    /// ([`crate::ccl::planning`]) introduces it, with the paths sorted and none a prefix of
    /// another, so a source read for a set of leaves has one spelling.
    Source(String, Vec<Vec<ProjKey>>),

    /// The value the retired version of this program held for the mutable
    /// variable `x`, written `@LoadFrom(x)` on a declaration in the source.
    ///
    /// A leaf, like [`Self::Source`], and resolved the same way: the name
    /// addresses something the compilation is handed rather than something the
    /// tree computes, and
    /// [`crate::interpreter::operator_conversion`] supplies the value. Here that
    /// is the retired program's state
    /// ([`Offer::mutable_state`](crate::interpreter::operator_conversion::Offer)),
    /// which is why a version containing one is an upgrade of a specific
    /// predecessor and cannot be started from nothing.
    ///
    /// A **snapshot**, not a read: it is what the predecessor held at the swap,
    /// evaluated once, so it is a constant for the whole life of this version and
    /// carries no dependency on `x` going forward. That is what keeps it out of
    /// the transactional read discipline — a loaded value is not a read of a
    /// root cell, so it needs no `with begin():` block
    /// (`src/ccl/design/program-evolution.md`, "Which variable a load site addresses").
    ///
    /// The name is the source's own spelling. Which variable it addresses is
    /// decided by where the node sits, exactly as a declaration's address is —
    /// see [`LoadFromSite`](crate::interpreter::operator_conversion::LoadFromSite).
    LoadFrom(String),

    /// A reading: the body of a `@Builtin` std function whose value comes from outside the
    /// program, `std::time::clock` (`docs/chl-spec.md`, "Inputs from outside the program"). A leaf, like
    /// [`Self::Source`]: the run supplies its value, one per position and call path. The call
    /// path is the site riding the node ([`Reading::site`]), and the position is the key path of the
    /// loops around it, which [`crate::ccl::lambda_elim`] keeps by turning the reading into
    /// [`Builtin::Reading`] over its body's domain.
    Reading(Reading),

    /// N-ary point-free function composition: `f₀ ≫ f₁ ≫ … ≫ fₙ₋₁`.
    ///
    /// Built by lowering and [`crate::ccl::lambda_elim`]; always contains at least
    /// two morphisms. [`crate::ccl::simplify`] flattens nested two-element
    /// `Compose` nodes into longer chains.
    ///
    /// Semantics: element `i` is applied before element `i+1`, so
    /// `Compose([f, g])` means "apply `f`, then pipe the result to `g`".
    Compose(Vec<TypedExpr>),

    /// N-ary collection union: `c0 ++ c1 ++ … ++ c{n-1}`.
    ///
    /// Each operand must have a function (collection) type
    /// `Fun(D_i, C_i)`; the result type is
    /// `Fun(Union(D_0, …, D_{n-1}), dedup_union(C_0, …, C_{n-1}))` —
    /// the domain union is never deduplicated, the codomain union is.
    ///
    /// Lowered from the CHL `++` operator.  The parser produces
    /// pairwise nesting; [`TypedExpr::copair`] flattens at
    /// construction time so every `Copair` node in the tree
    /// satisfies the invariant **"no operand is itself a
    /// `Copair`"**.  Inference, lambda elimination, and
    /// operator conversion all rely on this — they never need to look
    /// through nested `Copair` AST nodes.  (Type-level
    /// nesting via `Var` references to let-bound unions is a separate
    /// concern, preserved by design: the runtime `UnionOperator` has
    /// one input per operand, so a `Var(y)` whose type is itself
    /// `Fun(Union(...), …)` correctly becomes one nested-tagged
    /// variant of the outer union.)
    ///
    /// **Position invariant.** This node represents a *value* — the
    /// merged collection — and only appears where collections appear:
    /// in let bindings, as elements of a `Compose` chain (source
    /// position), as a program output, etc.  Inside a lambda body
    /// where the operands reference the surrounding parameter,
    /// [`crate::ccl::lambda_elim`] rewrites it to
    /// `Apply(Tuple(ops), Builtin::Copair)` so the function
    /// can be lifted out point-free.  After lambda elimination, both
    /// shapes (this node and the `Builtin` form) may appear and both
    /// compile to the same `UnionOperator`.
    Copair(Vec<TypedExpr>),

    /// The **disjoint join** of collections that share one domain: `⊔ᵢ cᵢ`.
    ///
    /// A different operation from [`Self::Copair`], not a mode of it.
    /// Copairing takes collections to one over their *coproduct* —
    /// `(A ⤇ V) × (B ⤇ V) → (A + B) ⤇ V`, the universal property of the sum, always
    /// defined because the tags keep the operands apart. What distinguishes the two
    /// is the **result** domain, not whether the operand domains coincide: `x ++ x`
    /// is a copairing onto `A + A`, which is not `A`. A disjoint join
    /// takes collections that are *partial maps over the same* domain to one over
    /// that domain — `(D ⇀ V) × (D ⇀ V) → (D ⇀ V)` — and is defined **only when
    /// their domains are disjoint** (the join in the partial-function order, which
    /// exists iff the operands are compatible; separation logic's `*` on heaps is
    /// the same operation).
    ///
    /// So the two differ in signature, in result domain, and in definedness. The
    /// disjointness precondition is the whole content of this one, and is checked at
    /// the boundary that relies on it (`flat_merge`).
    ///
    /// Born **post-inference**, by the `Case` fan-outs in
    /// [`crate::ccl::lambda_elim`]: the arms of one `Case` restrict the *same* fed
    /// domain — by a first-match guard, or by tag — so their results must land back
    /// on it rather than on a coproduct. A conditional write in a writer decision, for
    /// instance, has to co-iterate with the sibling fields of its own record.
    DisjointJoin(Vec<TypedExpr>),

    /// A conditional collection realized as the union of its gated legs, typed as the sum
    /// `Σ (σ : 𝐾). σ ⤇ 𝑉` the conditional was. Each leg is the sum's body at one candidate
    /// `𝑑 ∈ 𝐾`, its domain refined by its arm's first-match gate, so at most one leg holds rows
    /// and the value is that leg, keyed by its own keys under the sum's bound
    /// (`src/ccl/design/collections.md`, "Compiling a conditional collection").
    ///
    /// Born by planning's realization, after the type system, and standing: no input feeds it.
    /// A [`DisjointJoin`](Self::DisjointJoin)'s operands share one domain; a realized
    /// conditional's legs are over distinct candidates of the sum.
    Realized {
        /// The gated legs: what op-conversion compiles.
        legs: Vec<TypedExpr>,
        /// The conditional realization replaced, held as a type holds a term. Term walks
        /// do not reach it. Normal form reads the node as this term, so a type holding the
        /// conditional and the realized tree compare equal.
        staged: std::rc::Rc<TypedExpr>,
    },

    /// A plan expression, followed by another statement
    ExprStmt {
        expr: Box<TypedExpr>,
        body: Box<TypedExpr>,
    },

    /// Feed a value into a deferred output: `x << value`.
    /// Lowers from the `<<` (LShift) binary operator when the LHS names a defer.
    /// Has type `Unit`; the value is collected by [`crate::ccl::channelize`]
    /// and unioned into the source channel that resolves the defer.
    Feed {
        name: Name,
        /// The applied occurrence of `name`.
        name_occurrence: Occurrence,
        value: Box<Expr>,
        /// The type of the row this feed contributes, stated among the loops between the
        /// channel and the feed: the value's type with every other binder between them exited
        /// (`src/ccl/design/type-inference.md`, "A contribution crosses the binders after its
        /// target"). A `Hole` before inference.
        row: Type,
        /// Which place in the program this feed is ([`crate::ccl::site`]): the tag its
        /// contributions take in a channel fed from several places. A copy of the feed is
        /// the same place and keeps it.
        site: Option<std::rc::Rc<crate::ccl::site::Site>>,
    },

    /// Define a deferred output to a specific value: `x <<= value`.
    /// Lowers from the `<<=` (AugAssign LShift) statement when the LHS names a defer.
    /// Has type `Unit`; the value is collected by [`crate::ccl::channelize`]
    /// and replaces the surrounding `Defer` binding.
    Define {
        name: Name,
        /// The applied occurrence of `name`.
        name_occurrence: Occurrence,
        value: Box<Expr>,
    },

    /// Placeholder for an output accumulator introduced by `x: Feed(_)`.
    /// The bound name is resolved by the surrounding `Let` binding.
    /// Eliminated by [`crate::ccl::channelize`] before type inference.
    Defer,

    /// A value known only by its type: a module's parameter with no default, or
    /// a member a Module-typed parameter's Module type names, in the module's
    /// chain (`docs/modules.md`, "Runs"), and any parameter while the module is
    /// checked on its own (`docs/modules.md`, "Checking a module on its own").
    /// Inference gives it a fresh type, which the `let` binding it states. Each
    /// run binds the parameter to its argument, so the linked program holds
    /// none, and inference is the last pass a module's check tree reaches.
    Abstract,

    /// A transaction block. `domain` is its realm's commit domain. `body` is the statement chain
    /// lowering builds (a `Let`/`MutWrite`/`Case`/`Feed` chain) — the block's atomic writes,
    /// reads, guards, and per-commit feeds — ending in `Unit` in statement position and in the
    /// block's value in value position.
    ///
    /// `commits_on` is the tag the block's value carries on the paths that commit its writes
    /// and send its outputs. Exception elimination sets it to `` `__ok `` on a block an
    /// exception escapes, whose value is then its outcome (`crate::ccl::exceptions`); every
    /// other block has `None` and commits on every path its statements decide.
    ///
    /// A pre-phase surface marker in the same transient class as
    /// [`For`](TypedExprNode::For)/[`Feed`](TypedExprNode::Feed)/
    /// [`Defer`](TypedExprNode::Defer): it binds no name and carries no runtime
    /// behaviour. [`crate::ccl::transact_phase`] eliminates it wholesale —
    /// stripping each `Begin` (keyed on the enclosing loop) into a commit-record
    /// site — so it never reaches lambda elimination, recognition, or planning.
    /// Making the block a statement (rather than *being* the whole `For` body)
    /// is what lets one loop body mix a transaction with sibling induction
    /// writes and feeds.
    Begin {
        domain: Type,
        body: Box<TypedExpr>,
        commits_on: Option<Label>,
    },

    /// Placeholder for an expression with no well-typed content, inserted in two places:
    ///
    /// - Lowering inserts it for a sub-expression or statement it could not lower: a
    ///   parser recovery hole ([`crate::chl_parser::ast::Expr::Error`] or
    ///   [`crate::chl_parser::ast::Stmt::Error`]) or a [`crate::ccl::lower::LoweringError`].
    ///   The lowering result retains the errors beside its partial tree.
    /// - Inference inserts it in its own copy of the tree when restarting after a statement
    ///   failed (`infer::run_with_params`). The statement's rule types the placeholder as a
    ///   failed expression, retaining the statement's declared constraints.
    ///
    /// A successful lowering or inference result holds no placeholder. A compile with
    /// errors stops before the passes after inference, which treat it as unreachable.
    Error,
}

impl TypedExprNode {
    /// The variant's name as a stable, allocation-free string — for provenance /
    /// invariant diagnostics (e.g. the node-id uniqueness tripwire) that name a
    /// node by kind without dumping its contents. Exhaustive on purpose so a new
    /// variant forces an entry here.
    // Consumed by the id-uniqueness tripwires that land with pass adoption.
    #[allow(dead_code)]
    pub(crate) fn kind_name(&self) -> &'static str {
        match self {
            TypedExprNode::Lit(_) => "Lit",
            TypedExprNode::Var(_) => "Var",
            TypedExprNode::Builtin(_) => "Builtin",
            TypedExprNode::Apply { .. } => "Apply",
            TypedExprNode::Cast { .. } => "Cast",
            TypedExprNode::Member { .. } => "Member",
            TypedExprNode::Comprehension { .. } => "Comprehension",
            TypedExprNode::BinOp { .. } => "BinOp",
            TypedExprNode::UnaryOp { .. } => "UnaryOp",
            TypedExprNode::Lambda { .. } => "Lambda",
            TypedExprNode::Aggregate { .. } => "Aggregate",
            TypedExprNode::Let { .. } => "Let",
            TypedExprNode::LetType { .. } => "LetType",
            TypedExprNode::Run { .. } => "Run",
            TypedExprNode::MutDecl { .. } => "MutDecl",
            TypedExprNode::List(_) => "List",
            TypedExprNode::Case { .. } => "Case",
            TypedExprNode::Raise { .. } => "Raise",
            TypedExprNode::Try { .. } => "Try",
            TypedExprNode::VariantCtor { .. } => "VariantCtor",
            TypedExprNode::NominalCtor { .. } => "NominalCtor",
            TypedExprNode::Method { .. } => "Method",
            TypedExprNode::TraitFn { .. } => "TraitFn",
            TypedExprNode::Transact { .. } => "Transact",
            TypedExprNode::LetRec { .. } => "LetRec",
            TypedExprNode::DefGroup { .. } => "DefGroup",
            TypedExprNode::For { .. } => "For",
            TypedExprNode::MutWrite { .. } => "MutWrite",
            TypedExprNode::Tuple(_) => "Tuple",
            TypedExprNode::Arguments(_) => "Arguments",
            TypedExprNode::Proj(_) => "Proj",
            TypedExprNode::Record(_) => "Record",
            TypedExprNode::Source(..) => "Source",
            TypedExprNode::LoadFrom(_) => "LoadFrom",
            TypedExprNode::Reading(_) => "Reading",
            TypedExprNode::Compose(_) => "Compose",
            TypedExprNode::Copair(_) => "Copair",
            TypedExprNode::DisjointJoin(_) => "DisjointJoin",
            TypedExprNode::Realized { .. } => "Realized",
            TypedExprNode::ExprStmt { .. } => "ExprStmt",
            TypedExprNode::Feed { .. } => "Feed",
            TypedExprNode::Define { .. } => "Define",
            TypedExprNode::Begin { .. } => "Begin",
            TypedExprNode::Defer => "Defer",
            TypedExprNode::Abstract => "Abstract",
            TypedExprNode::Error => "Error",
            TypedExprNode::Borrow(_) => "Borrow",
        }
    }
}

/// What an [`Occurrence`] a node holds is the occurrence of
/// ([`TypedExpr::walk_occurrences`]).
#[derive(Clone, Copy, Debug)]
pub enum OccurrenceOf<'a> {
    /// The name the binder introduces: a binding occurrence.
    Binder(&'a TypedBinding),
    /// The type the binder's annotation writes.
    Annotation(&'a TypedBinding),
    /// A use of a binder bound elsewhere, held as a field: an applied occurrence.
    Use(&'a Name),
    /// A record literal's label.
    Label(&'a RecordEntry),
    /// A field named by a place projection.
    Projection(&'a ProjKey),
    /// The dereference at the root of a reference place.
    Dereference,
    /// A variant constructor's tag.
    Tag {
        tag: &'a Label,
        payload: &'a TypedExpr,
    },
    /// The tag or constructor a `match` arm matches.
    Head(&'a Pattern),
}

/// One field of a [`TypedExprNode::Record`]: its label, the label occurrence, and the
/// value.
#[derive(Debug, PartialEq)]
pub struct RecordEntry {
    /// The field's label.
    pub label: Label,
    /// Where the source writes the label.
    pub label_occurrence: Occurrence,
    /// The field's value.
    pub value: TypedExpr,
}

impl RecordEntry {
    /// The entry `label: value`, its label at `label_occurrence`.
    pub fn new(label: impl Into<Label>, label_occurrence: Occurrence, value: TypedExpr) -> Self {
        RecordEntry {
            label: label.into(),
            label_occurrence,
            value,
        }
    }

    /// The entries of a record a pass builds, each label occurrence minted under the
    /// open recording: the labels are ones the compiler writes, not the source.
    pub fn minted(fields: impl IntoIterator<Item = (Label, TypedExpr)>) -> Vec<RecordEntry> {
        fields
            .into_iter()
            .map(|(label, value)| RecordEntry::new(label, Occurrence::mint(), value))
            .collect()
    }
}

/// One `for target in iter` clause of a [`TypedExprNode::Comprehension`] and the
/// `if` clauses that follow it before the next `for`.
///
/// `[e for x in xs if p for y in ys]` is two generators: `x` over `xs` guarded by
/// `p`, then `y` over `ys` with no guard. `target` scopes over `guards`, every
/// later generator, and the element; `iter` sits outside it.
///
/// The CHL clause's `Spanned<AssignTarget>` target becomes a [`TypedBinding`], the
/// binder form every other CCL binding position uses: destructuring patterns are
/// resolved by lowering, and CCL carries no spans.
#[derive(Debug, PartialEq)]
pub struct Generator {
    /// The iteration binder, bound to each element of `iter`.
    pub target: TypedBinding,
    /// The iteration source — a `Fun(D, T)` whose domain drives the generator.
    pub iter: TypedExpr,
    /// The `Bool`-typed guards, in source order, each over the binders of this
    /// generator and the ones before it.
    pub guards: Vec<TypedExpr>,
}

/// A CCL expression with a type slot on every node.
///
/// Every node starts with `ty: Type::Hole`; the inference pass
/// ([`crate::ccl::infer::infer`]) converts it to a registered [`Type::Infer`] variable,
/// then fills it with the concrete type before compilation.
///
/// `user_annotation` carries an explicit type annotation written by the user
/// (e.g. from a Python `cast(T, expr)` or an annotated binding site). The
/// inference pass checks that the inferred type is compatible with it.
/// `PartialEq` is hand-written (see the `impl` below) rather than derived: it
/// deliberately ignores `node_id`. Provenance is metadata, not part of a node's
/// value, so two structurally-equal nodes must compare equal even with distinct
/// ids.
#[derive(Debug)]
pub struct TypedExpr {
    /// The inferred type of this expression.
    ///
    /// Starts as [`Type::Hole`] (lowering placeholder); converted to [`Type::Infer`]
    /// at inference entry and written to a concrete type by [`crate::ccl::infer::infer`].
    pub ty: Type,
    /// The expression kind.
    pub node: TypedExprNode,
    /// User-written type annotation, if any.
    ///
    /// Checked against the inferred type by [`crate::ccl::infer::infer`]; `None` for all
    /// nodes produced by the current lowering pass.
    pub user_annotation: Option<Type>,
    /// What evaluating this expression requires and causes, beside the type of its value
    /// (`src/ccl/design/type-inference.md`, "4.9 Capabilities"). Inference writes it; every pass
    /// after keeps it true of the node it builds, and a pass discharging an effect states what
    /// remains. A function's latent capabilities are in its type, so making one causes nothing.
    pub capabilities: crate::ccl::capabilities::Capabilities,
    /// What evaluating this node does of its own, beyond what its children do: a variable's
    /// mention its read, a call what its function does, a write, a feed, a definition or a block
    /// what it states. `capabilities` is this and what the children do, so a pass that rebuilds the
    /// node over other children recomputes it exactly ([`Self::absorb_children_capabilities`]).
    pub own_capabilities: crate::ccl::capabilities::Capabilities,
    /// Provenance identity, excluded from value equality.
    ///
    /// Construction and duplication allocate fresh IDs and report them through
    /// provenance hooks. A field-wise rebuild may carry the original ID without minting.
    /// Directly assigning `NodeId::fresh()` here would bypass the mint hook.
    ///
    /// `new` followed by an ID overwrite would record a birth that no node carries.
    /// No method overwrites an ID after construction. Explicit preserving constructors
    /// avoid the intermediate allocation, while field-wise rebuilds carry the existing ID.
    /// See `src/ccl/design/provenance.md`, "Duplication".
    pub(super) node_id: NodeId,
    /// Which place in the program this is, for a feed and a call of a function
    /// ([`crate::ccl::site`]). Unlike the node's id, a copy keeps it: a copy of a feed is the
    /// same feed. Excluded from value equality.
    pub(crate) site: Option<std::rc::Rc<crate::ccl::site::Site>>,
}

/// Type alias for backward compatibility. `Expr` is now [`TypedExpr`].
pub type Expr = TypedExpr;

/// Copying `node` copies the expression children the same way. Copying the type slots
/// retains their shared predicate `Rc`s rather than copying predicate terms; planning's
/// memoization and predicate uniqueness checks rely on that sharing.
///
/// A duplicate of a `PLACEHOLDER` allocates a real ID but records no origin, because the
/// hook ignores sentinel pairs. Such diagnostic throwaways must not enter live trees.
impl Duplicate for TypedExpr {
    fn copied(&self, ids: Ids) -> Self {
        crate::util::ensure_sufficient_stack(|| {
            let node_id = ids.of_copy(self.node_id);
            TypedExpr {
                ty: self.ty.clone(),
                node: self.node.copied(ids),
                user_annotation: self.user_annotation.clone(),
                capabilities: self.capabilities.clone(),
                own_capabilities: self.own_capabilities.clone(),
                node_id,
                site: self.site.clone(),
            }
        })
    }
}

/// Each expression child and occurrence is copied as `ids` says; every other field is
/// cloned.
impl Duplicate for TypedExprNode {
    fn copied(&self, ids: Ids) -> Self {
        use TypedExprNode as N;
        match self {
            N::Lit(l) => N::Lit(l.clone()),
            N::Var(n) => N::Var(n.clone()),
            N::Borrow(place) => N::Borrow(place.copied(ids)),
            N::Arguments(arguments) => N::Arguments(arguments.copied(ids)),
            N::Builtin(b) => N::Builtin(b.clone()),
            N::Apply { function, argument } => N::Apply {
                function: function.copied(ids),
                argument: argument.copied(ids),
            },
            N::Cast { value, target } => N::Cast {
                value: value.copied(ids),
                target: target.clone(),
            },
            N::Member {
                key,
                collection,
                domain,
                source,
            } => N::Member {
                key: key.copied(ids),
                collection: collection.clone(),
                domain: domain.clone(),
                source: source.clone(),
            },
            N::Comprehension {
                generators,
                element,
            } => N::Comprehension {
                generators: generators.copied(ids),
                element: element.copied(ids),
            },
            N::BinOp {
                left,
                op,
                right,
                obligation,
            } => N::BinOp {
                left: left.copied(ids),
                op: *op,
                right: right.copied(ids),
                obligation: obligation.clone(),
            },
            N::UnaryOp(op, e, obligation) => N::UnaryOp(*op, e.copied(ids), obligation.clone()),
            N::Lambda { params, body } => N::Lambda {
                params: params.iter().map(|p| p.copied(ids)).collect(),
                body: body.copied(ids),
            },
            N::Aggregate { input, kind } => N::Aggregate {
                input: input.copied(ids),
                kind: *kind,
            },
            N::Let {
                binding,
                bound_expr,
                body,
            } => N::Let {
                binding: binding.copied(ids),
                bound_expr: bound_expr.copied(ids),
                body: body.copied(ids),
            },
            N::Run {
                name,
                module,
                statement,
                arguments,
                modules,
                types,
                consts,
                body,
            } => N::Run {
                name: name.clone(),
                module: module.clone(),
                statement: *statement,
                arguments: arguments.clone(),
                modules: modules.clone(),
                types: types.clone(),
                consts: consts.clone(),
                body: body.copied(ids),
            },
            N::LetType { name, ty, body } => N::LetType {
                name: name.clone(),
                ty: ty.clone(),
                body: body.copied(ids),
            },
            N::List(es) => N::List(es.copied(ids)),
            N::Case {
                scrutinee,
                branches,
                refuted,
            } => N::Case {
                scrutinee: scrutinee.copied(ids),
                branches: branches.copied(ids),
                refuted: refuted.clone(),
            },
            N::Raise { value } => N::Raise {
                value: value.copied(ids),
            },
            N::Try { body, handlers } => N::Try {
                body: body.copied(ids),
                handlers: handlers.copied(ids),
            },
            N::Method {
                name,
                args,
                candidates,
                obligation,
            } => N::Method {
                name: name.clone(),
                args: *args,
                candidates: candidates.copied(ids),
                obligation: obligation.clone(),
            },
            N::TraitFn {
                trait_,
                function,
                operands,
                assoc,
                obligation,
            } => N::TraitFn {
                trait_: trait_.clone(),
                function: function.clone(),
                operands: operands.clone(),
                assoc: assoc.clone(),
                obligation: obligation.clone(),
            },
            N::VariantCtor {
                tag,
                tag_occurrence,
                payload,
            } => N::VariantCtor {
                tag: tag.clone(),
                tag_occurrence: tag_occurrence.copied(ids),
                payload: payload.copied(ids),
            },
            N::NominalCtor {
                decl,
                ctor,
                payload,
            } => N::NominalCtor {
                decl: decl.clone(),
                ctor: ctor.clone(),
                payload: payload.copied(ids),
            },
            N::Transact {
                keys,
                writers,
                domain,
                parameter,
            } => N::Transact {
                keys: keys.copied(ids),
                writers: writers.copied(ids),
                domain: domain.clone(),
                parameter: parameter.clone(),
            },
            N::LetRec { bindings, body } => N::LetRec {
                bindings: bindings.copied(ids),
                body: body.copied(ids),
            },
            N::DefGroup { bindings, body } => N::DefGroup {
                bindings: bindings.copied(ids),
                body: body.copied(ids),
            },
            N::For {
                position,
                target,
                iter,
                body,
            } => N::For {
                position: position.clone(),
                target: target.copied(ids),
                iter: iter.copied(ids),
                body: body.copied(ids),
            },
            N::MutDecl {
                storage,
                binding,
                init,
                body,
            } => N::MutDecl {
                storage: *storage,
                binding: binding.copied(ids),
                init: init.copied(ids),
                body: body.copied(ids),
            },
            N::MutWrite { place, value } => N::MutWrite {
                place: place.copied(ids),
                value: value.copied(ids),
            },
            N::Tuple(es) => N::Tuple(es.copied(ids)),
            N::Proj(k) => N::Proj(k.clone()),
            N::Record(entries) => N::Record(entries.copied(ids)),
            N::Source(name, keys) => N::Source(name.clone(), keys.clone()),
            N::LoadFrom(name) => N::LoadFrom(name.clone()),
            N::Reading(r) => N::Reading(r.clone()),
            N::Compose(es) => N::Compose(es.copied(ids)),
            N::Copair(es) => N::Copair(es.copied(ids)),
            N::DisjointJoin(es) => N::DisjointJoin(es.copied(ids)),
            N::Realized { legs, staged } => N::Realized {
                legs: legs.copied(ids),
                staged: staged.clone(),
            },
            N::ExprStmt { expr, body } => N::ExprStmt {
                expr: expr.copied(ids),
                body: body.copied(ids),
            },
            N::Feed {
                name,
                name_occurrence,
                value,
                row,
                site,
            } => N::Feed {
                name: name.clone(),
                name_occurrence: name_occurrence.copied(ids),
                value: value.copied(ids),
                row: row.clone(),
                site: site.clone(),
            },
            N::Define {
                name,
                name_occurrence,
                value,
            } => N::Define {
                name: name.clone(),
                name_occurrence: name_occurrence.copied(ids),
                value: value.copied(ids),
            },
            N::Defer => N::Defer,
            N::Abstract => N::Abstract,
            N::Begin {
                body,
                commits_on,
                domain,
            } => N::Begin {
                body: body.copied(ids),
                commits_on: commits_on.clone(),
                domain: domain.clone(),
            },
            N::Error => N::Error,
        }
    }
}

impl Duplicate for Annotation {
    fn copied(&self, ids: Ids) -> Self {
        Annotation {
            ty: self.ty.clone(),
            occurrence: self.occurrence.copied(ids),
        }
    }
}

impl Duplicate for TypedBinding {
    fn copied(&self, ids: Ids) -> Self {
        TypedBinding {
            name: self.name.clone(),
            occurrence: self.occurrence.copied(ids),
            ty: self.ty.clone(),
            user_annotation: self.user_annotation.copied(ids),
            transparency: self.transparency,
            site: self.site.clone(),
            parameter_mode: self.parameter_mode,
        }
    }
}

impl Duplicate for RecordEntry {
    fn copied(&self, ids: Ids) -> Self {
        RecordEntry {
            label: self.label.clone(),
            label_occurrence: self.label_occurrence.copied(ids),
            value: self.value.copied(ids),
        }
    }
}

impl Duplicate for Generator {
    fn copied(&self, ids: Ids) -> Self {
        Generator {
            target: self.target.copied(ids),
            iter: self.iter.copied(ids),
            guards: self.guards.copied(ids),
        }
    }
}

impl Duplicate for TransactKey {
    fn copied(&self, ids: Ids) -> Self {
        TransactKey {
            name: self.name.clone(),
            init: self.init.copied(ids),
            site: self.site.clone(),
        }
    }
}

impl Duplicate for WriterSite {
    fn copied(&self, ids: Ids) -> Self {
        WriterSite {
            ordered: self.ordered,
            read_keys: self.read_keys.clone(),
            write_keys: self.write_keys.clone(),
            source: self.source.copied(ids),
            body: self.body.copied(ids),
            fed_back: self
                .fed_back
                .iter()
                .map(|(b, l)| (b.copied(ids), l.clone()))
                .collect(),
        }
    }
}

impl Duplicate for Branch {
    fn copied(&self, ids: Ids) -> Self {
        Branch {
            pattern: self.pattern.copied(ids),
            guard: self.guard.copied(ids),
            body: self.body.copied(ids),
        }
    }
}

impl Duplicate for Handler {
    fn copied(&self, ids: Ids) -> Self {
        Handler {
            catches: self.catches.clone(),
            binding: self.binding.copied(ids),
            body: self.body.copied(ids),
        }
    }
}

impl Duplicate for MethodCandidate {
    fn copied(&self, ids: Ids) -> Self {
        MethodCandidate {
            decl: self.decl.clone(),
            params: self.params,
            function: self.function.copied(ids),
            copy: self.copy,
        }
    }
}

impl Duplicate for Pattern {
    fn copied(&self, ids: Ids) -> Self {
        Pattern {
            head: self.head.clone(),
            head_occurrence: self.head_occurrence.copied(ids),
            binding: self.binding.copied(ids),
            empty_payload: self.empty_payload,
        }
    }
}

/// Compare `ty`, `node`, `user_annotation` and `capabilities`, excluding provenance identity.
///
/// A derived comparison would distinguish equal values solely because a rewrite
/// allocated new IDs, changing value comparisons in compiler passes and tests.
impl PartialEq for TypedExpr {
    fn eq(&self, other: &Self) -> bool {
        self.ty == other.ty
            && self.node == other.node
            && self.user_annotation == other.user_annotation
            && self.capabilities == other.capabilities
            && self.own_capabilities == other.own_capabilities
    }
}

impl TypedExpr {
    /// Construct a new [`TypedExpr`] with a [`Type::Hole`] placeholder and no user annotation.
    ///
    /// `Hole` is the lowering-phase placeholder. The inference pass converts it to a
    /// registered [`Type::Infer`] variable before type-checking begins.
    pub fn new(node: TypedExprNode) -> Self {
        let node_id = NodeId::fresh();
        crate::ccl::provenance::on_mint(node_id);
        let mut out = TypedExpr {
            node,
            ty: Type::Hole,
            user_annotation: None,
            capabilities: crate::ccl::capabilities::Capabilities::none(),
            own_capabilities: crate::ccl::capabilities::Capabilities::none(),
            node_id,
            site: None,
        };
        // What its children do, which a container node does; a node with capabilities of its
        // own has them stated by its builder.
        out.capabilities = crate::ccl::capabilities::of_children(&mut Closed::default(), &out);
        out
    }

    /// This node rebuilt over rewritten children: it does what they do and what it does of its
    /// own ([`Self::own_capabilities`], [`crate::ccl::capabilities::of_children`]). What it held of code a
    /// pass moved out from under it, it no longer does.
    pub(crate) fn absorbing_children_capabilities(mut self) -> Self {
        self.absorb_children_capabilities();
        self
    }

    /// This node doing `own` of its own besides what its children do: a rebuild of a node
    /// whose own capabilities were `own`.
    pub(crate) fn with_own_capabilities(
        mut self,
        own: crate::ccl::capabilities::Capabilities,
    ) -> Self {
        self.own_capabilities = own;
        self.absorbing_children_capabilities()
    }

    /// This node, a call's body inlined in place of the call, doing of its own what the call
    /// did, `call`, beyond what the body does: what the call's function states, a clause can make
    /// more than its body does.
    pub(crate) fn doing_of_its_own(
        mut self,
        call: &crate::ccl::capabilities::Capabilities,
    ) -> Self {
        let beyond = call
            .set()
            .without(&mut Closed::default(), &self.capabilities.set());
        if !beyond.is_empty() {
            self.own_capabilities = crate::ccl::capabilities::of_parts(&[
                &self.own_capabilities,
                &crate::ccl::capabilities::Capabilities::known(beyond),
            ]);
            self.absorb_children_capabilities();
        }
        self
    }

    /// [`Self::absorbing_children_capabilities`] in place, outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed): a child whose capabilities are still a variable leaves the union unread
    /// ([`crate::ccl::capabilities::of_children`]).
    pub(crate) fn absorb_children_capabilities(&mut self) {
        self.absorb_children_capabilities_in(&mut Closed::default());
    }

    /// [`Self::absorb_children_capabilities`] for a node inference rebuilds, whose children's
    /// capabilities can name the run's variables: a `try` decides what it catches by the types
    /// the run resolves its exceptions to.
    pub(crate) fn absorb_children_capabilities_in(&mut self, vars: &mut dyn Vars) {
        let below = crate::ccl::capabilities::of_children(vars, self);
        self.capabilities =
            crate::ccl::capabilities::of_parts_in(vars, &[&self.own_capabilities, &below]);
    }

    /// Construct a node at an **already-minted** identity: a *preserve*, the dual
    /// of [`new`](Self::new)'s mint.
    ///
    /// A pass that rebuilds a node — reparenting it, renaming a slot, moving it
    /// along a spine — is producing the same logical node at a new position, so
    /// its `NodeId` must carry over for its span and provenance to survive as a
    /// self-edge. Minting and then overwriting the id cannot express that: the
    /// mint fires [`on_mint`](crate::ccl::provenance::on_mint), so the log records a
    /// birth for an id that ends up on no node — a claim the fold cannot check,
    /// because its leak classes enumerate from the tree (see
    /// `design/provenance.md`, "The fold"). Entering the id at construction
    /// makes that unrepresentable rather than merely detectable.
    ///
    /// These are the only two ways to build a node, and the recorder sees exactly
    /// the difference: `new` mints and records a birth, `preserve` does neither.
    ///
    /// # Three shapes build a node at an existing id; only one of them is this
    ///
    /// **Reaching into another node for its id** — `node_id: src.node_id`, where
    /// `src` is some *other* node — is this constructor's shape, and the one where
    /// a stray `node_id: NodeId::fresh()` hides: a preserve and a mint differ by
    /// one token in otherwise identical five-line literals.
    ///
    /// **A field-wise rebuild** — `let TypedExpr { node, ty, user_annotation,
    /// node_id } = expr;` then rebuilding with one child swapped — is *not* this
    /// shape and deliberately stays a struct literal. Nothing is reached for; the
    /// literal says "the same node, new child" in one expression, and its
    /// exhaustive field check is load-bearing: omit a field and it fails to
    /// compile, where `preserve(id, node).with_ty(…)` would silently default `ty`
    /// to [`Type::Hole`] — a type residue that surfaces, if at all, as a runtime
    /// assertion far away. Roughly three dozen such rebuilds live in
    /// `transact_phase`, `inline`, and `channelize`; converting them would trade a
    /// compile-time guarantee for a runtime one, once per site.
    ///
    /// **A copy at an id the tree already holds** — a subtree cloned, its root
    /// taking a caller-supplied id — is neither, and has its own primitive:
    /// [`copied_at`](Self::copied_at), whose one caller is
    /// [`crate::ccl::subst`]'s `as_expr_preserving`.
    ///
    /// Rebuilds not yet converted carry a `TODO(preserve)` marker. The markers in
    /// `subst` and `lambda_elim` ask whether their rebuild should mint or preserve
    /// at all.
    pub(crate) fn preserve(node_id: NodeId, node: TypedExprNode) -> Self {
        let mut out = TypedExpr {
            node,
            ty: Type::Hole,
            user_annotation: None,
            capabilities: crate::ccl::capabilities::Capabilities::none(),
            own_capabilities: crate::ccl::capabilities::Capabilities::none(),
            node_id,
            site: None,
        };
        out.capabilities = crate::ccl::capabilities::of_children(&mut Closed::default(), &out);
        out
    }

    /// Construct diagnostic-only material at `NodeId::PLACEHOLDER`.
    ///
    /// No ID is allocated and no birth is recorded. The caller must keep the result
    /// out of live trees; the main-tree uniqueness check also rejects placeholders.
    pub(crate) fn throwaway(node: TypedExprNode) -> Self {
        Self::preserve(NodeId::PLACEHOLDER, node)
    }

    /// The stable provenance id of this node (see [`crate::ccl::provenance`]).
    pub fn node_id(&self) -> NodeId {
        self.node_id
    }

    /// Copy the subtree at `node_id`, its children copied as `ids` says.
    ///
    /// Substitution's `as_expr_preserving` uses this for a compound replacement: the root
    /// keeps the replaced variable occurrence's identity and attribution, while each
    /// child receives a fresh ID under [`Ids::Fresh`]. Type-slot predicates retain their
    /// shared `Rc`s.
    ///
    /// The caller supplies an existing root ID; no root mint or copy event is emitted.
    /// Constructing at that ID avoids a recorded birth for an overwritten temporary ID.
    pub(crate) fn copied_at(&self, node_id: NodeId, ids: Ids) -> Self {
        TypedExpr {
            ty: self.ty.clone(),
            node: self.node.copied(ids),
            user_annotation: self.user_annotation.clone(),
            capabilities: self.capabilities.clone(),
            own_capabilities: self.own_capabilities.clone(),
            node_id,
            site: self.site.clone(),
        }
    }

    /// Set the inferred type on this expression, consuming and returning it.
    ///
    /// Used to pre-fill the type in tests or when the type is known at construction time.
    pub fn with_ty(self, ty: Type) -> Self {
        #[cfg(debug_assertions)]
        ty.assert_indices_bound();
        TypedExpr { ty, ..self }
    }

    /// Set the user annotation on this expression, consuming and returning it.
    ///
    /// Used to attach a user-written type annotation in tests.
    pub fn with_user_annotation(self, annotation: Type) -> Self {
        TypedExpr {
            user_annotation: Some(annotation),
            ..self
        }
    }

    /// Construct a literal expression.
    pub fn lit(l: Lit) -> Self {
        Self::new(TypedExprNode::Lit(l))
    }

    /// Construct a variable reference expression.
    pub fn var(name: impl Into<Name>) -> Self {
        Self::new(TypedExprNode::Var(name.into()))
    }

    /// Construct a [`TypedExprNode::Builtin`] reference.
    ///
    /// Callers are responsible for stamping the appropriate function type via
    /// [`TypedExpr::with_ty`]; the constructor itself leaves [`TypedExpr::ty`]
    /// as [`Type::Hole`], matching how the previous magic-string `Var`-based
    /// emission worked.
    pub fn builtin(b: Builtin) -> Self {
        Self::new(TypedExprNode::Builtin(b))
    }

    /// Construct a [`TypedExprNode::LoadFrom`] reference to `name`.
    pub fn load_from(name: impl Into<String>) -> Self {
        Self::new(TypedExprNode::LoadFrom(name.into()))
    }

    /// Construct a list literal expression.
    pub fn list(elts: Vec<Self>) -> Self {
        Self::new(TypedExprNode::List(elts))
    }

    /// Construct an aggregate expression.
    pub fn aggregate(input: Self, kind: AggregateKind) -> Self {
        Self::new(TypedExprNode::Aggregate {
            input: Box::new(input),
            kind,
        })
    }

    /// Construct `expr; body` at the type of a value read of `body`.
    /// Both history kinds read through the shared `Type::read_value_type` rule.
    pub fn expr_stmt(expr: Self, body: Self) -> Self {
        let ty = body.ty.read_value_type().clone();
        Self::new(TypedExprNode::ExprStmt {
            expr: Box::new(expr),
            body: Box::new(body),
        })
        .with_ty(ty)
    }

    /// [`expr_stmt`](Self::expr_stmt) at a **preserved** identity: the same
    /// logical statement rebuilt at a new spine position, carrying `node_id`
    /// rather than minting. See [`preserve`](Self::preserve).
    pub(crate) fn expr_stmt_preserving(node_id: NodeId, expr: Self, body: Self) -> Self {
        let ty = body.ty.read_value_type().clone();
        Self::preserve(
            node_id,
            TypedExprNode::ExprStmt {
                expr: Box::new(expr),
                body: Box::new(body),
            },
        )
        .with_ty(ty)
    }

    /// Construct a whole-variable write, `x := value`.
    pub fn mut_write(name: impl Into<Name>, name_occurrence: Occurrence, value: Self) -> Self {
        Self::mut_write_place(Place::whole(name, name_occurrence), value)
    }

    pub fn mut_write_place(place: Place, value: Self) -> Self {
        Self::new(TypedExprNode::MutWrite {
            place,
            value: Box::new(value),
        })
    }

    /// Construct a keyed write, `name[key] := value`.
    pub fn mut_write_keyed(
        name: impl Into<Name>,
        name_occurrence: Occurrence,
        key: Self,
        value: Self,
    ) -> Self {
        Self::mut_write_place(
            Place {
                path: vec![crate::ccl::place::Projection::Index(Box::new(key))],
                ..Place::whole(name, name_occurrence)
            },
            value,
        )
    }

    pub fn feed(name: impl Into<Name>, name_occurrence: Occurrence, value: Self) -> Self {
        Self::feed_at(name, name_occurrence, value, None)
    }

    /// [`Self::feed`] at `site`, the place in the program the feed is ([`crate::ccl::site`]).
    pub fn feed_at(
        name: impl Into<Name>,
        name_occurrence: Occurrence,
        value: Self,
        site: Option<std::rc::Rc<crate::ccl::site::Site>>,
    ) -> Self {
        let name = name.into();
        let capabilities = crate::ccl::capabilities::of_feed(&name, &value.capabilities);
        let own = crate::ccl::capabilities::of_feed(
            &name,
            &crate::ccl::capabilities::Capabilities::none(),
        );
        let mut feed = Self::new(TypedExprNode::Feed {
            name,
            name_occurrence,
            value: Box::new(value),
            row: Type::Hole,
            site,
        });
        // A feed appends to its target.
        feed.capabilities = capabilities;
        feed.own_capabilities = own;
        feed
    }

    /// Construct a define expression.
    pub fn define(name: impl Into<Name>, name_occurrence: Occurrence, value: Self) -> Self {
        let name = name.into();
        let capabilities = crate::ccl::capabilities::of_feed(&name, &value.capabilities);
        let own = crate::ccl::capabilities::of_feed(
            &name,
            &crate::ccl::capabilities::Capabilities::none(),
        );
        let mut define = Self::new(TypedExprNode::Define {
            name,
            name_occurrence,
            value: Box::new(value),
        });
        // A define appends its collection to its target.
        define.capabilities = capabilities;
        define.own_capabilities = own;
        define
    }

    /// Construct the marker of a transaction block over `body`, whose commit domain is `domain`,
    /// `Txn(R)` for the block's realm `R`.
    pub fn begin(domain: Type, body: Self) -> Self {
        debug_assert!(domain.is_txn(), "a block's domain is a commit domain");
        Self::new(TypedExprNode::Begin {
            domain,
            body: Box::new(body),
            commits_on: None,
        })
    }

    /// Construct a lowering-error placeholder.
    ///
    /// Used by [`crate::ccl::lower`] to fill in slots where a sub-expression
    /// could not be produced (parse-recovery hole or local lowering failure)
    /// while letting the surrounding tree keep being lowered. The placeholder
    /// is only valid while the accompanying error list is non-empty; see the
    /// [`TypedExprNode::Error`] doc for the contract.
    pub fn error() -> Self {
        Self::new(TypedExprNode::Error)
    }

    /// Construct a for-loop expression.
    ///
    /// Desugars directly to `Compose([source, Lambda(iter_var, body)])`, the form lowering
    /// gives a loop. The comprehension phase indexes it by its position before inference
    /// ([`crate::ccl::comprehension`]).
    pub fn for_loop(
        iter_var: impl Into<Name>,
        occurrence: Occurrence,
        source: Self,
        body: Self,
    ) -> Self {
        let lambda = Self::lambda(iter_var, occurrence, Type::Hole, body);
        Self::compose(vec![source, lambda])
    }

    /// Construct a let binding expression.
    ///
    /// `binding.ty` mirrors `bound_expr.ty` at construction time so that callers
    /// who pre-set the expression type via [`TypedExpr::with_ty`] (e.g. tests that
    /// bypass inference) do not need to set the binding type separately. After
    /// inference both fields hold the same type; [`crate::ccl::context::compile_program`] reads
    /// `binding.ty` as the authoritative slot. In normal lowering both start as
    /// [`Type::Infer`] and inference fills them together.
    pub fn let_bind(
        name: impl Into<Name>,
        occurrence: Occurrence,
        bound_expr: Self,
        body: Self,
    ) -> Self {
        Self::let_bind_with(
            name,
            occurrence,
            bound_expr,
            body,
            BindingTransparency::Transparent,
        )
    }

    /// [`let_bind`](Self::let_bind) at a chosen [`BindingTransparency`] — the
    /// form `x ^= e` lowers through.
    pub fn let_bind_with(
        name: impl Into<Name>,
        occurrence: Occurrence,
        bound_expr: Self,
        body: Self,
        transparency: BindingTransparency,
    ) -> Self {
        let ty = bound_expr.ty.clone();
        Self::new(TypedExprNode::Let {
            binding: TypedBinding {
                name: name.into(),
                occurrence,
                ty,
                user_annotation: None,
                transparency,
                site: None,
                parameter_mode: Default::default(),
            },
            bound_expr: Box::new(bound_expr),
            body: Box::new(body),
        })
    }

    /// This `let` with its binder keeping the place its initializer names rather than reading
    /// it: a module's parameter, and a compiler binding that transports one.
    pub(crate) fn binding_a_place(mut self) -> Self {
        let TypedExprNode::Let { binding, .. } = &mut self.node else {
            unreachable!("only a let binds a place here");
        };
        binding.parameter_mode = crate::ccl::place::ParameterMode::Borrow;
        self
    }

    /// `let binding = def in body`, typed as `body` — the pre-built-binding form
    /// of [`let_bind`](Self::let_bind), for passes that already hold a
    /// [`TypedBinding`] (a synthesized mutable variable, a rebuilt spine slot).
    ///
    /// As with [`expr_stmt`](Self::expr_stmt), the node's type is its body's: a
    /// `let` evaluates to its continuation, its type lifted out of the binder's scope
    /// ([`closed_let_type`](crate::ccl::ccl_utils::closed_let_type)).
    pub fn let_in(binding: TypedBinding, def: Self, body: Self) -> Self {
        let ty = crate::ccl::ccl_utils::closed_let_type(
            &mut Closed::default(),
            &binding,
            &def,
            body.ty.clone(),
        );
        Self::new(TypedExprNode::Let {
            binding,
            bound_expr: Box::new(def),
            body: Box::new(body),
        })
        .with_ty(ty)
    }

    /// [`let_in`](Self::let_in) at a **preserved** identity: the same logical
    /// binding rebuilt at a new spine position, carrying `node_id` rather than
    /// minting. See [`preserve`](Self::preserve).
    pub fn let_in_preserving(
        node_id: NodeId,
        binding: TypedBinding,
        def: Self,
        body: Self,
    ) -> Self {
        let ty = crate::ccl::ccl_utils::closed_let_type(
            &mut Closed::default(),
            &binding,
            &def,
            body.ty.clone(),
        );
        Self::preserve(
            node_id,
            TypedExprNode::Let {
                binding,
                bound_expr: Box::new(def),
                body: Box::new(body),
            },
        )
        .with_ty(ty)
    }

    /// Construct a [`TypedExprNode::LetType`] — the type alias `name = ty`, declared
    /// over `body`.
    pub fn let_type(name: impl Into<String>, ty: AliasType, body: Self) -> Self {
        Self::new(TypedExprNode::LetType {
            name: name.into(),
            ty,
            body: Box::new(body),
        })
    }

    /// Construct a local mutable variable introduction `x := init`.
    /// Use [`Self::storage_decl`] for a root cell.
    ///
    /// `history` is the internal `Mut(V, D)` history: the content type `V`
    /// and the local sequencing domain `D`, each a hole when inferred.
    pub fn mut_decl(
        name: impl Into<Name>,
        occurrence: Occurrence,
        history: Type,
        init: Self,
        body: Self,
    ) -> Self {
        Self::storage_decl(
            StorageKind::Induction,
            name,
            occurrence,
            history,
            init,
            body,
        )
    }

    /// Introduce overwrite storage of the given kind, retaining the internal history
    /// type shared by local accumulators and cells.
    pub fn storage_decl(
        storage: StorageKind,
        name: impl Into<Name>,
        occurrence: Occurrence,
        history: Type,
        init: Self,
        body: Self,
    ) -> Self {
        Self::new(TypedExprNode::MutDecl {
            storage,
            binding: TypedBinding {
                parameter_mode: Default::default(),
                name: name.into(),
                occurrence,
                ty: history,
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                site: None,
            },
            init: Box::new(init),
            body: Box::new(body),
        })
    }

    /// This mutable variable introduction with its binding written at `site`
    /// ([`TypedBinding::site`]).
    pub fn declared_at(mut self, site: std::rc::Rc<crate::ccl::site::Site>) -> Self {
        let TypedExprNode::MutDecl { binding, .. } = &mut self.node else {
            panic!("only a mutable variable introduction is declared at a site");
        };
        binding.site = Some(site);
        self
    }

    /// Construct an annotated let binding expression.
    ///
    /// Like [`Self::let_bind`] but sets [`TypedBinding::user_annotation`] to `annotation`.
    /// Inference validates that the inferred type of `bound_expr` is compatible with
    /// `annotation` and raises [`crate::ccl::infer::InferError::AnnotationMismatch`] on conflict.
    pub fn let_bind_annotated(
        name: impl Into<Name>,
        occurrence: Occurrence,
        bound_expr: Self,
        body: Self,
        annotation: Annotation,
    ) -> Self {
        Self::new(TypedExprNode::Let {
            binding: TypedBinding::new_annotated(name, occurrence, annotation),
            bound_expr: Box::new(bound_expr),
            body: Box::new(body),
        })
    }

    /// Construct a [`TypedExprNode::LetRec`] group.
    ///
    /// Every binding's name is in scope in every binding's body and in
    /// `body` (mutual recursion); the caller is responsible for the
    /// causality well-formedness condition
    /// ([`crate::ccl::letrec::check_letrec_causal`]).
    pub fn letrec(bindings: Vec<(TypedBinding, Self)>, body: Self) -> Self {
        Self::new(TypedExprNode::LetRec {
            bindings,
            body: Box::new(body),
        })
    }

    /// Construct a [`TypedExprNode::DefGroup`] of an `impl` or `instance` block's functions.
    pub fn def_group(bindings: Vec<(TypedBinding, Self)>, body: Self) -> Self {
        Self::new(TypedExprNode::DefGroup {
            bindings,
            body: Box::new(body),
        })
    }

    /// Construct a tuple expression.
    pub fn tuple(elts: Vec<Self>) -> Self {
        Self::new(TypedExprNode::Tuple(elts))
    }

    /// Construct a call's argument list ([`TypedExprNode::Arguments`]).
    pub fn arguments(elts: Vec<Self>) -> Self {
        Self::new(TypedExprNode::Arguments(elts))
    }

    /// Rewrite every call's argument list in the tree to the value it passes: the tuple of
    /// its components, or unit for the empty list. Inference runs it once it has checked each
    /// call's arity, and a predicate reads an argument list as that value too.
    ///
    /// The terms the tree's types quote are rewritten too, since a call in a comprehension's
    /// filter stands in the predicate of its source's type: each shared predicate once, its
    /// copies pointed at the one rewrite, so a predicate keeps its identity across the types
    /// that carry it.
    pub fn erase_argument_lists(&mut self) {
        self.erase_argument_lists_under(&crate::ccl::ccl_utils::PredMemo::replacing());
    }

    fn erase_argument_lists_under(&mut self, memo: &crate::ccl::ccl_utils::PredMemo) {
        if let TypedExprNode::Arguments(elts) = &mut self.node {
            self.node = if elts.is_empty() {
                TypedExprNode::Lit(Lit::Unit)
            } else {
                TypedExprNode::Tuple(std::mem::take(elts))
            };
        }
        self.walk_type_slots_mut(|ty| {
            crate::ccl::ccl_utils::walk_held_terms_mut(ty, memo, &(), &mut |term, memo| {
                let holds = term.holds_an_argument_list();
                if holds {
                    term.erase_argument_lists_under(memo);
                }
                holds
            });
        });
        self.walk_children_mut(|c| c.erase_argument_lists_under(memo));
    }

    /// Whether an argument list stands anywhere in this term, its types' quoted terms included.
    fn holds_an_argument_list(&self) -> bool {
        let mut seen = std::collections::HashSet::new();
        self.holds_an_argument_list_in(&mut |ptr| seen.insert(ptr))
    }

    /// Whether a term contains an argument list depends only on its syntax. A predicate
    /// shared by several types has the same answer at every occurrence, so enter it
    /// just once per query. Stop at the first match while the tree is still borrowed.
    fn holds_an_argument_list_in(&self, first_visit: &mut impl FnMut(*const Self) -> bool) -> bool {
        if matches!(self.node, TypedExprNode::Arguments(_)) {
            return true;
        }
        let mut found = false;
        self.walk_type_slots(|ty| {
            ty.walk_held_terms(&mut |t| {
                if !found && first_visit(std::rc::Rc::as_ptr(t)) {
                    found = t.holds_an_argument_list_in(first_visit);
                }
            });
        });
        self.walk_children(|c| found = found || c.holds_an_argument_list_in(first_visit));
        found
    }

    /// Construct a first-class projection morphism node.
    ///
    /// `Proj(Field(f))` acts as the function `λ t → t.f`.
    pub fn proj_field(field: impl Into<Label>) -> Self {
        Self::new(TypedExprNode::Proj(ProjKey::Field(field.into())))
    }

    /// Construct a first-class projection morphism node.
    ///
    /// `Proj(Index(n))` acts as the function `λ t → t.n`. Tuple projection `t.n`
    /// is lowered as `Expr::apply(t, Expr::proj_index(n))`.
    pub fn proj_index(i: usize) -> Self {
        Self::new(TypedExprNode::Proj(ProjKey::Index(i)))
    }

    /// `binder ▷ .i`: component `i` of the tuple `binder` binds, typed `tuple_ty`
    /// ([`Self::projection_of`]).
    pub fn projection(binder: &Name, tuple_ty: &Type, i: usize) -> Self {
        let mut var = Self::var(binder.clone());
        var.ty = tuple_ty.clone();
        Self::projection_of(&var, i)
    }

    /// `tuple ▷ .i`: component `i` of `tuple`, a copy of it keeping its ids. A dependent
    /// tuple's component is typed opened at the projections of the components before it
    /// ([`Type::component_type`]).
    ///
    /// # Panics
    ///
    /// When `tuple`'s type is not a product with a component `i`.
    pub fn projection_of(tuple: &Self, i: usize) -> Self {
        let projection = tuple
            .ty
            .projection_type(i)
            .unwrap_or_else(|| panic!("component {i} of a product, got {}", tuple.ty));
        let component = crate::ccl::ccl_utils::applied_type(&projection, tuple);
        let mut proj = Self::proj_index(i);
        proj.ty = projection;
        let mut app = Self::apply(tuple.clone_preserving_ids(), proj);
        app.ty = component;
        app
    }

    /// The component of a tuple or record literal selected by `key`.
    pub(crate) fn product_component(&self, key: &ProjKey) -> Option<&Self> {
        match (&self.node, key) {
            (TypedExprNode::Tuple(elts), ProjKey::Index(i)) => elts.get(*i),
            (TypedExprNode::Record(fields), ProjKey::Field(label)) => fields
                .iter()
                .find(|entry| &entry.label == label)
                .map(|entry| &entry.value),
            _ => None,
        }
    }

    /// Construct a unary operation expression.
    pub fn unary(op: UnaryOpKind, operand: Self) -> Self {
        Self::new(TypedExprNode::UnaryOp(
            op,
            Box::new(operand),
            CallObligation::default(),
        ))
    }

    pub fn borrow(place: Place) -> Self {
        Self::new(TypedExprNode::Borrow(place))
    }

    /// Construct an n-ary composition expression.
    ///
    /// `exprs` must contain at least two morphisms. The composition is
    /// left-to-right: `exprs[0]` is applied first, `exprs[1]` second, and so
    /// on.
    pub fn compose(exprs: Vec<Self>) -> Self {
        debug_assert!(exprs.len() >= 2, "Compose requires at least two morphisms");
        Self::new(TypedExprNode::Compose(exprs))
    }

    /// Construct an n-ary [`TypedExprNode::DisjointJoin`] expression.
    ///
    /// Unlike [`Self::copair`] this does **not** splice nested joins: a
    /// join of joins is not automatically one flat join, because flattening would
    /// silently merge two separately-established disjointness claims into one
    /// unchecked claim over the whole set.
    pub fn disjoint_join(operands: Vec<TypedExpr>) -> Self {
        assert!(
            !operands.is_empty(),
            "DisjointJoin requires at least one operand"
        );
        Self::new(TypedExprNode::DisjointJoin(operands))
    }

    /// Construct an n-ary [`TypedExprNode::Copair`] expression.
    ///
    /// `operands` must contain at least two collections.  Any operand
    /// that is itself a [`TypedExprNode::Copair`] is spliced
    /// in-place — this is the **construction-time flattening**
    /// that makes `(a ++ b) ++ c` and `a ++ (b ++ c)` and `a ++ b ++ c`
    /// all produce the same flat 3-ary node, which inference and every
    /// downstream pass then see as canonical.
    ///
    /// The splicing drops the inner wrapper's `ty` / `user_annotation`
    /// fields.  That is safe because the constructor is only used in
    /// positions where either (a) inference has not yet run, so types
    /// are still [`Type::Hole`], or (b) the input is already flat by
    /// invariant (lambda elimination doesn't introduce nesting; it
    /// either preserves a top-level node or rewrites the whole thing
    /// to the point-free `Apply(Tuple, Builtin)` form).
    pub fn copair(operands: Vec<Self>) -> Self {
        let flat: Vec<Self> = operands
            .into_iter()
            .flat_map(|op| match op.node {
                TypedExprNode::Copair(inner) => inner,
                _ => vec![op],
            })
            .collect();
        debug_assert!(
            flat.len() >= 2,
            "Copair requires at least two operands after flattening",
        );
        Self::new(TypedExprNode::Copair(flat))
    }

    /// Construct a binary operation expression.
    pub fn binop(left: Self, op: BinOpKind, right: Self) -> Self {
        Self::new(TypedExprNode::BinOp {
            left: Box::new(left),
            op,
            right: Box::new(right),
            obligation: CallObligation::default(),
        })
    }

    /// Construct a curried function application.
    ///
    /// `argument` is first, `function` is second, mirroring the pipeline style.
    pub fn apply(argument: TypedExpr, function: TypedExpr) -> Self {
        Self::new(TypedExprNode::Apply {
            argument: Box::new(argument),
            function: Box::new(function),
        })
    }

    /// Construct a [`TypedExprNode::Cast`] re-viewing `value` under `target`.
    ///
    /// Lowering goes through [`crate::ccl::ccl_utils::make_cast`]; this is the
    /// bare constructor it builds on.
    pub fn cast(value: TypedExpr, target: Type) -> Self {
        Self::new(TypedExprNode::Cast {
            value: Box::new(value),
            target,
        })
    }

    /// Build an unannotated or pre-annotated [`TypedExprNode::Lambda`] of one parameter.
    ///
    /// Pass [`Type::Hole`] for `param_ty` when the parameter type is not yet
    /// known (lowering phase); pass the concrete type when it is already known.
    /// Do not pass `Type::Infer(fresh_infer_var())` from lowering — `Hole` is
    /// the correct lowering placeholder.
    ///
    /// The lambda is a compute function, typed by [`Type::fun_over`]: a body whose type
    /// reads `param` makes it a Pi over `param`.
    pub fn lambda(
        param: impl Into<Name>,
        occurrence: Occurrence,
        param_ty: Type,
        body: TypedExpr,
    ) -> Self {
        Self::lambda_of(
            vec![TypedBinding {
                parameter_mode: if param_ty.is_place() {
                    crate::ccl::place::ParameterMode::Borrow
                } else {
                    crate::ccl::place::ParameterMode::Value
                },
                name: param.into(),
                occurrence,
                ty: param_ty,
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body,
        )
    }

    /// A compute [`TypedExprNode::Lambda`] over `params`, typed by
    /// [`Type::fun_of_params`].
    pub fn lambda_of(params: Vec<TypedBinding>, body: TypedExpr) -> Self {
        let ty = Type::fun_of_params(
            params
                .iter()
                .map(|p| (p.name.clone(), p.ty.clone()))
                .collect(),
            body.ty.clone(),
            FunKind::Compute,
        );
        Self::new(TypedExprNode::Lambda {
            params,
            body: Box::new(body),
        })
        .with_ty(ty)
    }

    /// [`Self::lambda`] whose parameter is declared `annotation` ([`TypedBinding::declare`]).
    pub fn lambda_declared(
        param: impl Into<Name>,
        occurrence: Occurrence,
        param_ty: Type,
        annotation: Annotation,
        body: TypedExpr,
    ) -> Self {
        let mut lambda = Self::lambda(param, occurrence, param_ty, body);
        let TypedExprNode::Lambda { params, .. } = &mut lambda.node else {
            unreachable!("`lambda` builds a lambda")
        };
        one_param_mut(params).declare(annotation);
        lambda
    }

    /// Construct a [`TypedExprNode::VariantCtor`] node.
    ///
    /// Produces a singleton variant value at the inference layer. Width-
    /// subtyping flows it into any consumer expecting a superset of tags.
    pub fn variant_ctor(
        tag: impl Into<Label>,
        tag_occurrence: Occurrence,
        payload: TypedExpr,
    ) -> Self {
        Self::new(TypedExprNode::VariantCtor {
            tag: tag.into(),
            tag_occurrence,
            payload: Box::new(payload),
        })
    }

    /// Construct a [`TypedExprNode::NominalCtor`] building a value of the nominal type
    /// `decl` with its constructor `ctor`.
    pub fn nominal_ctor(
        decl: std::rc::Rc<crate::ccl::nominal::NominalDecl>,
        ctor: impl Into<SmolStr>,
        payload: TypedExpr,
    ) -> Self {
        Self::new(TypedExprNode::NominalCtor {
            decl,
            ctor: ctor.into(),
            payload: Box::new(payload),
        })
    }

    /// Construct a pattern-matching [`TypedExprNode::Case`] node — a `Case`
    /// with a scrutinee whose branches carry structural [`Pattern`]s.
    pub fn match_expr(scrutinee: TypedExpr, branches: Vec<Branch>) -> Self {
        Self::new(TypedExprNode::Case {
            scrutinee: Some(Box::new(scrutinee)),
            branches,
            refuted: Default::default(),
        })
    }
}

// ---------------------------------------------------------------------------
// Structural traversal helpers
// ---------------------------------------------------------------------------

impl TypedExpr {
    /// Invoke `f` on each direct child [`TypedExpr`] of this node, in child
    /// order.
    ///
    /// "Direct child" means an Expr reachable through this node's value fields
    /// — `function`/`argument`, `left`/`right`, `Case` branch guard/body,
    /// `Lambda` body, `Let` `bound_expr`/`body`, list/tuple/record/compose
    /// elements, and so on.  It does **not** descend through type refinement
    /// predicates or any expression reachable only through [`Type`]; passes
    /// that need those (e.g. [`crate::ccl::ccl_utils::is_free`]) must visit
    /// them explicitly.
    ///
    /// Use this to write structural recursion over the tree without
    /// enumerating every variant.  Binder-aware passes that need to handle
    /// shadowing (e.g. stopping at a [`TypedExprNode::Lambda`] whose param
    /// matches a target name) must still handle the binder variants
    /// explicitly rather than relying on this method.
    ///
    /// This is the single immutable child-structure definition —
    /// [`child_exprs`](Self::child_exprs), [`any_child`](Self::any_child), and
    /// [`fold_children`](Self::fold_children) all route through it, so they
    /// cannot drift out of sync — and it allocates nothing, which is why it is
    /// the form the compile-path walks use.
    ///
    /// `f` receives each child borrowed for `&self`'s full lifetime rather than a
    /// shorter reborrow, so a child borrow may **escape** the closure into an
    /// enclosing binding. That is what lets a value-returning recursion (a
    /// find-by-id that yields `Option<&TypedExpr>`) go through this form instead
    /// of needing the allocating one.
    ///
    /// Recursion through this method checks the remaining stack at each level. A call with
    /// less than 512 KiB remaining continues on a new 1 MiB segment. A walk that descends
    /// directly through `node` must bound its own stack use.
    pub fn walk_children<'a>(&'a self, f: impl FnMut(&'a TypedExpr)) {
        crate::util::ensure_sufficient_stack(|| self.walk_children_here(f))
    }

    /// [`walk_children`](Self::walk_children) on the current stack.
    fn walk_children_here<'a>(&'a self, mut f: impl FnMut(&'a TypedExpr)) {
        match &self.node {
            // Each generator's `iter` then its guards, then the element — source
            // order, which is the order the binders come into scope and what lets
            // `scope::for_each_scoped_item` pair each child with the generator
            // prefix covering it.
            TypedExprNode::Comprehension {
                generators,
                element,
            } => {
                for g in generators {
                    f(&g.iter);
                    g.guards.iter().for_each(&mut f);
                }
                f(element.as_ref());
            }
            TypedExprNode::Lit(_)
            | TypedExprNode::Var(_)
            | TypedExprNode::Builtin(_)
            | TypedExprNode::TraitFn { .. }
            | TypedExprNode::Proj(_)
            | TypedExprNode::Source(..)
            | TypedExprNode::LoadFrom(_)
            | TypedExprNode::Reading(_)
            | TypedExprNode::Defer
            | TypedExprNode::Abstract
            | TypedExprNode::Error => {}
            TypedExprNode::Apply { function, argument } => {
                f(function.as_ref());
                f(argument.as_ref());
            }
            TypedExprNode::Cast { value, .. } => f(value.as_ref()),
            TypedExprNode::Member { key, .. } => f(key.as_ref()),
            TypedExprNode::BinOp { left, right, .. } => {
                f(left.as_ref());
                f(right.as_ref());
            }
            TypedExprNode::UnaryOp(_, inner, _) => f(inner.as_ref()),
            TypedExprNode::Borrow(place) => place.operands().for_each(f),
            TypedExprNode::Lambda { body, .. } => f(body.as_ref()),
            TypedExprNode::Aggregate { input, .. } => f(input.as_ref()),
            TypedExprNode::Let {
                bound_expr: e,
                body,
                ..
            }
            | TypedExprNode::MutDecl { init: e, body, .. }
            | TypedExprNode::For { iter: e, body, .. } => {
                f(e.as_ref());
                f(body.as_ref());
            }
            TypedExprNode::LetType { body, .. } | TypedExprNode::Run { body, .. } => {
                f(body.as_ref())
            }
            TypedExprNode::List(elts)
            | TypedExprNode::Tuple(elts)
            | TypedExprNode::Arguments(elts)
            | TypedExprNode::Compose(elts)
            | TypedExprNode::Copair(elts)
            | TypedExprNode::DisjointJoin(elts)
            | TypedExprNode::Realized { legs: elts, .. } => {
                for e in elts {
                    f(e);
                }
            }
            TypedExprNode::Case {
                scrutinee,
                branches,
                ..
            } => {
                if let Some(s) = scrutinee {
                    f(s.as_ref());
                }
                for b in branches {
                    f(&b.guard);
                    f(&b.body);
                }
            }
            TypedExprNode::Raise { value } => f(value.as_ref()),
            TypedExprNode::Try { body, handlers } => {
                f(body.as_ref());
                handlers.iter().for_each(|h| f(&h.body));
            }
            TypedExprNode::VariantCtor { payload, .. }
            | TypedExprNode::NominalCtor { payload, .. } => f(payload.as_ref()),
            TypedExprNode::Method { candidates, .. } => {
                candidates.iter().for_each(|c| f(&c.function));
            }
            TypedExprNode::Record(fields) => fields.iter().for_each(|entry| f(&entry.value)),
            // `domain` is a `Type`, not an `Expr` child, so the expr-walker
            // skips it (its type residue is reached via `expr.ty` walks). Child
            // order: each key's init, then each writer's source and body.
            TypedExprNode::Transact { keys, writers, .. } => {
                for k in keys {
                    f(&k.init);
                }
                for w in writers {
                    f(&w.source);
                    f(&w.body);
                }
            }
            TypedExprNode::LetRec { bindings, body }
            | TypedExprNode::DefGroup { bindings, body } => {
                for (_, def) in bindings {
                    f(def);
                }
                f(body.as_ref());
            }
            TypedExprNode::ExprStmt { expr, body } => {
                f(expr.as_ref());
                f(body.as_ref());
            }
            TypedExprNode::Feed { value, .. } | TypedExprNode::Define { value, .. } => {
                f(value.as_ref())
            }
            // The key is a child like the value: it is an ordinary expression the
            // write evaluates, so every walk has to reach it or its nodes go
            // unvisited by uniquify, substitution, and the provenance fold.
            TypedExprNode::MutWrite { place, value } => {
                for key in place.operands() {
                    f(key);
                }
                f(value.as_ref());
            }
            TypedExprNode::Begin { body, .. } => f(body.as_ref()),
        }
    }

    /// Collect borrows of the direct child expressions, in
    /// [`walk_children`](Self::walk_children) order.
    ///
    /// Derived from `walk_children`, for the callers that want the children as a
    /// slice — to index them, enumerate them, or hand them to iterator
    /// combinators. It heap-allocates once per internal node, so prefer
    /// `walk_children` anywhere on the compile path; this form is for cold
    /// consumers (the inspector's snapshot queries).
    pub fn child_exprs(&self) -> Vec<&TypedExpr> {
        // Most nodes have ≤ 2 children; the few n-ary variants grow from there.
        let mut out = Vec::with_capacity(2);
        self.walk_children(|c| out.push(c));
        out
    }

    /// Return `true` if `f` returns `true` for any direct child Expr.
    ///
    /// Short-circuits the recursive predicate cheaply: once a match is found,
    /// `walk_children` still finishes iterating remaining siblings but does
    /// not invoke `f` on them.
    pub fn any_child(&self, mut f: impl FnMut(&TypedExpr) -> bool) -> bool {
        let mut found = false;
        self.walk_children(|e| {
            if !found && f(e) {
                found = true;
            }
        });
        found
    }

    /// Fold `f` left-to-right over the direct child Exprs, starting from `init`.
    ///
    /// Useful for value-returning recursions that combine per-child results —
    /// counts, max-depth, set unions, `Option<&Expr>` finders.  For a recursive
    /// helper that returns `T`, the call pattern is:
    ///
    /// ```ignore
    /// fn count_foo(e: &Expr) -> usize {
    ///     let here = if is_foo(e) { 1 } else { 0 };
    ///     here + e.fold_children(0, |acc, child| acc + count_foo(child))
    /// }
    /// ```
    ///
    /// Short-circuit is possible by making `f` skip work when the accumulator
    /// already represents a "done" state (e.g. `acc.or_else(|| find(child))`
    /// for an `Option<&Expr>` finder).  The closure is only invoked for direct
    /// children of the current node; structural recursion is the caller's job.
    pub fn fold_children<T>(&self, init: T, mut f: impl FnMut(T, &TypedExpr) -> T) -> T {
        // Threaded via `Option` so we can move `acc` through a `FnMut` closure
        // without requiring `T: Default`.  Both `take`/`expect` pairs are safe:
        // `walk_children` calls the closure synchronously and `acc` is always
        // refilled before returning from it.
        let mut acc = Some(init);
        self.walk_children(|e| {
            let val = acc
                .take()
                .expect("fold_children: closure invoked re-entrantly");
            acc = Some(f(val, e));
        });
        acc.expect("fold_children: walk_children dropped accumulator")
    }

    /// Mutable analog of [`walk_children`](Self::walk_children): invoke `f` on
    /// each direct child Expr by mutable reference, in the same child order.
    ///
    /// The single mutable child-structure definition —
    /// [`fold_children_mut`](Self::fold_children_mut),
    /// [`map_children`](Self::map_children), and
    /// [`try_map_children`](Self::try_map_children) all route through it, and it
    /// allocates nothing. The immutable and mutable walkers are necessarily
    /// separate match arms (Rust's borrow rules forbid one `&`/`&mut`-generic
    /// body), so these two matches are the irreducible statement of the node's
    /// child structure, short of a codegen macro; a new child-bearing variant
    /// must appear in both.
    ///
    /// Same caveats as `walk_children`: does not descend through type refinement
    /// predicates and does not visit binder name/type fields. Pure-mutator passes
    /// that need to mutate a `Lambda` parameter's `ty`, `Let.binding.ty`, or the refinement
    /// predicate must handle those explicitly before (or after) calling this
    /// method.
    ///
    /// The stack grows on demand, as in `walk_children`.
    pub fn walk_children_mut<'a>(&'a mut self, f: impl FnMut(&'a mut TypedExpr)) {
        crate::util::ensure_sufficient_stack(|| self.walk_children_mut_here(f))
    }

    /// [`walk_children_mut`](Self::walk_children_mut) on the current stack.
    fn walk_children_mut_here<'a>(&'a mut self, mut f: impl FnMut(&'a mut TypedExpr)) {
        match &mut self.node {
            TypedExprNode::Comprehension {
                generators,
                element,
            } => {
                for g in generators {
                    f(&mut g.iter);
                    g.guards.iter_mut().for_each(&mut f);
                }
                f(element.as_mut());
            }
            TypedExprNode::Lit(_)
            | TypedExprNode::Var(_)
            | TypedExprNode::Builtin(_)
            | TypedExprNode::TraitFn { .. }
            | TypedExprNode::Proj(_)
            | TypedExprNode::Source(..)
            | TypedExprNode::LoadFrom(_)
            | TypedExprNode::Reading(_)
            | TypedExprNode::Defer
            | TypedExprNode::Abstract
            | TypedExprNode::Error => {}
            TypedExprNode::Apply { function, argument } => {
                f(function.as_mut());
                f(argument.as_mut());
            }
            // Only `value` is an expression child; `target` is a type (its
            // refinement predicate is reached via type walks, not here).
            TypedExprNode::Cast { value, .. } => f(value.as_mut()),
            TypedExprNode::Member { key, .. } => f(key.as_mut()),
            TypedExprNode::BinOp { left, right, .. } => {
                f(left.as_mut());
                f(right.as_mut());
            }
            TypedExprNode::UnaryOp(_, inner, _) => f(inner.as_mut()),
            TypedExprNode::Borrow(place) => place.operands_mut().for_each(f),
            TypedExprNode::Lambda { body, .. } => f(body.as_mut()),
            TypedExprNode::Aggregate { input, .. } => f(input.as_mut()),
            TypedExprNode::Let {
                bound_expr: e,
                body,
                ..
            }
            | TypedExprNode::MutDecl { init: e, body, .. }
            | TypedExprNode::For { iter: e, body, .. } => {
                f(e.as_mut());
                f(body.as_mut());
            }
            TypedExprNode::LetType { body, .. } | TypedExprNode::Run { body, .. } => {
                f(body.as_mut())
            }
            TypedExprNode::List(elts)
            | TypedExprNode::Tuple(elts)
            | TypedExprNode::Arguments(elts)
            | TypedExprNode::Compose(elts)
            | TypedExprNode::Copair(elts)
            | TypedExprNode::DisjointJoin(elts)
            | TypedExprNode::Realized { legs: elts, .. } => {
                for e in elts {
                    f(e);
                }
            }
            TypedExprNode::Case {
                scrutinee,
                branches,
                ..
            } => {
                if let Some(s) = scrutinee {
                    f(s.as_mut());
                }
                for b in branches {
                    f(&mut b.guard);
                    f(&mut b.body);
                }
            }
            TypedExprNode::Raise { value } => f(value.as_mut()),
            TypedExprNode::Try { body, handlers } => {
                f(body.as_mut());
                handlers.iter_mut().for_each(|h| f(&mut h.body));
            }
            TypedExprNode::VariantCtor { payload, .. }
            | TypedExprNode::NominalCtor { payload, .. } => f(payload.as_mut()),
            TypedExprNode::Method { candidates, .. } => {
                candidates.iter_mut().for_each(|c| f(&mut c.function));
            }
            TypedExprNode::Record(fields) => {
                fields.iter_mut().for_each(|entry| f(&mut entry.value))
            }
            // `domain` is a `Type`, not an `Expr` child (see `walk_children`).
            TypedExprNode::Transact { keys, writers, .. } => {
                for k in keys {
                    f(&mut k.init);
                }
                for w in writers {
                    f(&mut w.source);
                    f(&mut w.body);
                }
            }
            TypedExprNode::LetRec { bindings, body }
            | TypedExprNode::DefGroup { bindings, body } => {
                for (_, def) in bindings {
                    f(def);
                }
                f(body.as_mut());
            }
            TypedExprNode::ExprStmt { expr, body } => {
                f(expr.as_mut());
                f(body.as_mut());
            }
            TypedExprNode::Feed { value, .. } | TypedExprNode::Define { value, .. } => {
                f(value.as_mut())
            }
            TypedExprNode::MutWrite { place, value } => {
                for key in place.operands_mut() {
                    f(key);
                }
                f(value.as_mut());
            }
            TypedExprNode::Begin { body, .. } => f(body.as_mut()),
        }
    }

    /// Invoke `f` on each [`TypedBinding`] this node introduces directly — the
    /// binder slots [`walk_children_mut`](Self::walk_children_mut) deliberately
    /// does **not** visit: a `Lambda`/`Let`/`For` binder, each `LetRec` group
    /// binder, and each `Case` branch's pattern binder. Does not recurse into
    /// child expressions.
    ///
    /// This is the single source of truth for "which nodes bind names", so a
    /// pass that must cover every binder's slot (a type-erasing pass, an
    /// α-renamer, `uniquify`'s post-pass mint check) enumerates them here rather
    /// than re-deriving the set. The match is **exhaustive with no wildcard
    /// arm**, deliberately and for the same reason
    /// [`crate::ccl::scope::for_each_scoped_item`] is: a `_ => {}` catch-all
    /// would make a newly-added binding form silently invisible to every such
    /// pass, which is exactly the failure mode both walks exist to prevent.
    /// Whether the two agree on the declaration set is a test in
    /// `crate::ccl::scope`.
    ///
    /// Immutable analog of [`walk_binders_mut`](Self::walk_binders_mut), which
    /// is kept in lockstep — a new binder-bearing variant appears in both.
    pub fn walk_binders<'a>(&'a self, mut f: impl FnMut(&'a TypedBinding)) {
        match &self.node {
            TypedExprNode::Comprehension { generators, .. } => {
                generators.iter().for_each(|g| f(&g.target));
            }
            TypedExprNode::Lambda { params, .. } => params.iter().for_each(f),
            TypedExprNode::Let { binding: param, .. }
            | TypedExprNode::MutDecl { binding: param, .. } => f(param),
            TypedExprNode::For { target, .. } => f(target),
            TypedExprNode::LetRec { bindings, .. } | TypedExprNode::DefGroup { bindings, .. } => {
                bindings.iter().for_each(|(b, _)| f(b));
            }
            TypedExprNode::Case { branches, .. } => {
                for b in branches {
                    if let Some(p) = &b.pattern {
                        f(&p.binding);
                    }
                }
            }
            TypedExprNode::Try { handlers, .. } => handlers.iter().for_each(|h| f(&h.binding)),
            TypedExprNode::Transact { writers, .. } => {
                for w in writers {
                    w.fed_back.iter().for_each(|(b, _)| f(b));
                }
            }
            // Declares no binder. Enumerated rather than wildcarded — see above.
            TypedExprNode::Lit(_)
            | TypedExprNode::Var(_)
            | TypedExprNode::Builtin(_)
            | TypedExprNode::Proj(_)
            | TypedExprNode::Source(..)
            | TypedExprNode::LoadFrom(_)
            | TypedExprNode::Reading(_)
            | TypedExprNode::Defer
            | TypedExprNode::Abstract
            | TypedExprNode::Error
            | TypedExprNode::Apply { .. }
            | TypedExprNode::Cast { .. }
            | TypedExprNode::Member { .. }
            | TypedExprNode::Raise { .. }
            | TypedExprNode::BinOp { .. }
            | TypedExprNode::UnaryOp(..)
            | TypedExprNode::Borrow(_)
            | TypedExprNode::Aggregate { .. }
            | TypedExprNode::Method { .. }
            | TypedExprNode::TraitFn { .. }
            | TypedExprNode::VariantCtor { .. }
            | TypedExprNode::NominalCtor { .. }
            | TypedExprNode::List(_)
            | TypedExprNode::Tuple(_)
            | TypedExprNode::Arguments(_)
            | TypedExprNode::Record(_)
            | TypedExprNode::Compose(_)
            | TypedExprNode::Copair(_)
            | TypedExprNode::DisjointJoin(_)
            | TypedExprNode::Realized { .. }
            | TypedExprNode::ExprStmt { .. }
            | TypedExprNode::Begin { .. }
            | TypedExprNode::Feed { .. }
            | TypedExprNode::Define { .. }
            | TypedExprNode::MutWrite { .. }
            | TypedExprNode::LetType { .. }
            | TypedExprNode::Run { .. } => {}
        }
    }

    /// Every name a node anywhere in this tree binds, of any kind: each node's
    /// [`walk_bound_names`](Self::walk_bound_names), through
    /// [`walk_children`](Self::walk_children).
    pub fn all_bound_names(&self) -> std::collections::HashSet<Name> {
        fn collect(e: &TypedExpr, out: &mut std::collections::HashSet<Name>) {
            e.walk_bound_names(|n| {
                out.insert(n.clone());
            });
            e.walk_children(|c| collect(c, out));
        }
        let mut out = std::collections::HashSet::new();
        collect(self, &mut out);
        out
    }

    /// Invoke `f` on each [`Occurrence`] this node holds, with what it is the
    /// occurrence of: each binder [`walk_binders`](Self::walk_binders) reaches and its
    /// annotation, then the name a `Feed` or `Define` names, the root and each field key of
    /// a `MutWrite`'s or a `Borrow`'s place, each `Record` entry's label, a `VariantCtor`'s
    /// tag, and each `Case` arm's head. Does not recurse into child expressions.
    ///
    /// Exhaustive with no wildcard arm, for the reason `walk_binders` is: a node that
    /// holds a name and is missing here holds an occurrence no id walk reaches
    /// (`src/ccl/design/provenance.md`, "Walking the ids with occurrences").
    pub fn walk_occurrences<'a>(&'a self, mut f: impl FnMut(&'a Occurrence, OccurrenceOf<'a>)) {
        self.walk_binders(|b| {
            f(&b.occurrence, OccurrenceOf::Binder(b));
            if let Some(annotation) = &b.user_annotation {
                f(&annotation.occurrence, OccurrenceOf::Annotation(b));
            }
        });
        match &self.node {
            TypedExprNode::Feed {
                name,
                name_occurrence,
                ..
            }
            | TypedExprNode::Define {
                name,
                name_occurrence,
                ..
            } => f(name_occurrence, OccurrenceOf::Use(name)),
            TypedExprNode::MutWrite { place, .. } | TypedExprNode::Borrow(place) => {
                if let Some(name) = place.binding() {
                    f(&place.occurrence, OccurrenceOf::Use(name));
                } else {
                    f(&place.occurrence, OccurrenceOf::Dereference);
                }
                for step in &place.path {
                    if let crate::ccl::place::Projection::Field { key, occurrence } = step {
                        f(occurrence, OccurrenceOf::Projection(key));
                    }
                }
            }
            TypedExprNode::Record(entries) => {
                for entry in entries {
                    f(&entry.label_occurrence, OccurrenceOf::Label(entry));
                }
            }
            TypedExprNode::VariantCtor {
                tag,
                tag_occurrence,
                payload,
            } => f(tag_occurrence, OccurrenceOf::Tag { tag, payload }),
            TypedExprNode::Case { branches, .. } => {
                for pattern in branches.iter().filter_map(|b| b.pattern.as_ref()) {
                    f(&pattern.head_occurrence, OccurrenceOf::Head(pattern));
                }
            }
            // Holds no name in a field, or only binders, reached above.
            TypedExprNode::Lit(_)
            | TypedExprNode::Var(_)
            | TypedExprNode::Builtin(_)
            | TypedExprNode::Proj(_)
            | TypedExprNode::Source(..)
            | TypedExprNode::Reading(_)
            | TypedExprNode::Raise { .. }
            | TypedExprNode::Try { .. }
            | TypedExprNode::LoadFrom(_)
            | TypedExprNode::Defer
            | TypedExprNode::Abstract
            | TypedExprNode::Error
            | TypedExprNode::Apply { .. }
            | TypedExprNode::Cast { .. }
            | TypedExprNode::Member { .. }
            | TypedExprNode::Realized { .. }
            | TypedExprNode::Comprehension { .. }
            | TypedExprNode::BinOp { .. }
            | TypedExprNode::UnaryOp(..)
            | TypedExprNode::Lambda { .. }
            | TypedExprNode::Aggregate { .. }
            | TypedExprNode::Let { .. }
            | TypedExprNode::MutDecl { .. }
            | TypedExprNode::For { .. }
            | TypedExprNode::LetRec { .. }
            | TypedExprNode::DefGroup { .. }
            | TypedExprNode::Method { .. }
            | TypedExprNode::TraitFn { .. }
            | TypedExprNode::NominalCtor { .. }
            | TypedExprNode::List(_)
            | TypedExprNode::Tuple(_)
            | TypedExprNode::Arguments(_)
            | TypedExprNode::Compose(_)
            | TypedExprNode::Copair(_)
            | TypedExprNode::DisjointJoin(_)
            | TypedExprNode::ExprStmt { .. }
            | TypedExprNode::Begin { .. }
            | TypedExprNode::LetType { .. }
            | TypedExprNode::Run { .. }
            | TypedExprNode::Transact { .. } => {}
        }
    }

    /// Invoke `f` on each id this node holds: its own `node_id`, then each
    /// occurrence in [`walk_occurrences`](Self::walk_occurrences) order. Every walk that
    /// enumerates a tree's ids is built on this, so each reaches the occurrences.
    pub fn for_each_own_id(&self, mut f: impl FnMut(NodeId)) {
        f(self.node_id);
        self.walk_occurrences(|occurrence, _| f(occurrence.id()));
    }

    /// Mutable analog of [`walk_binders`](Self::walk_binders) — same
    /// declaration set, same deliberate exhaustiveness.
    pub fn walk_binders_mut(&mut self, mut f: impl FnMut(&mut TypedBinding)) {
        match &mut self.node {
            TypedExprNode::Comprehension { generators, .. } => {
                generators.iter_mut().for_each(|g| f(&mut g.target));
            }
            TypedExprNode::Lambda { params, .. } => params.iter_mut().for_each(f),
            TypedExprNode::Let { binding: param, .. }
            | TypedExprNode::MutDecl { binding: param, .. } => f(param),
            TypedExprNode::For { target, .. } => f(target),
            TypedExprNode::LetRec { bindings, .. } | TypedExprNode::DefGroup { bindings, .. } => {
                bindings.iter_mut().for_each(|(b, _)| f(b));
            }
            TypedExprNode::Case { branches, .. } => {
                for b in branches {
                    if let Some(p) = &mut b.pattern {
                        f(&mut p.binding);
                    }
                }
            }
            TypedExprNode::Try { handlers, .. } => {
                handlers.iter_mut().for_each(|h| f(&mut h.binding));
            }
            // Declares no binder. Enumerated rather than wildcarded — see
            // [`walk_binders`](Self::walk_binders).
            TypedExprNode::Lit(_)
            | TypedExprNode::Var(_)
            | TypedExprNode::Builtin(_)
            | TypedExprNode::Proj(_)
            | TypedExprNode::Source(..)
            | TypedExprNode::LoadFrom(_)
            | TypedExprNode::Reading(_)
            | TypedExprNode::Defer
            | TypedExprNode::Abstract
            | TypedExprNode::Error
            | TypedExprNode::Apply { .. }
            | TypedExprNode::Cast { .. }
            | TypedExprNode::Member { .. }
            | TypedExprNode::Raise { .. }
            | TypedExprNode::BinOp { .. }
            | TypedExprNode::UnaryOp(..)
            | TypedExprNode::Borrow(_)
            | TypedExprNode::Aggregate { .. }
            | TypedExprNode::Method { .. }
            | TypedExprNode::TraitFn { .. }
            | TypedExprNode::VariantCtor { .. }
            | TypedExprNode::NominalCtor { .. }
            | TypedExprNode::List(_)
            | TypedExprNode::Tuple(_)
            | TypedExprNode::Arguments(_)
            | TypedExprNode::Record(_)
            | TypedExprNode::Compose(_)
            | TypedExprNode::Copair(_)
            | TypedExprNode::DisjointJoin(_)
            | TypedExprNode::Realized { .. }
            | TypedExprNode::ExprStmt { .. }
            | TypedExprNode::Begin { .. }
            | TypedExprNode::Feed { .. }
            | TypedExprNode::Define { .. }
            | TypedExprNode::MutWrite { .. }
            | TypedExprNode::LetType { .. }
            | TypedExprNode::Run { .. } => {}
            TypedExprNode::Transact { writers, .. } => {
                for w in writers {
                    w.fed_back.iter_mut().for_each(|(b, _)| f(b));
                }
            }
        }
    }

    /// Every term this node holds: each term its type slots hold
    /// ([`Type::walk_held_terms`]), a refinement's predicate or a projection's sum, then the
    /// conditional a [`TypedExprNode::Realized`] stages. Term walks reach none of them; id
    /// enumeration must reach all of them.
    pub fn walk_held_terms<'a>(&'a self, f: &mut impl FnMut(&'a std::rc::Rc<TypedExpr>)) {
        self.walk_type_slots(|t| t.walk_held_terms(f));
        if let TypedExprNode::Realized { staged, .. } = &self.node {
            f(staged);
        }
    }

    /// Invoke `f` on every [`Type`] slot this node carries **directly**: its own
    /// `ty`, its `user_annotation`, a [`TypedExprNode::Cast`]'s `target`, a
    /// [`TypedExprNode::Transact`]'s `domain`, and — for every binder it introduces
    /// ([`walk_binders`](Self::walk_binders)) — both that binder's `ty` **and** its
    /// `user_annotation`. Does not recurse into child expressions.
    ///
    /// This is the single source of truth for "which type slots a node carries",
    /// and it exists because those slots are **independent** values: a refinement
    /// riding a lambda's domain also rides `param.ty`, and a cast's refinement
    /// rides both `ty` and `target`, but each slot holds its *own* immutable
    /// predicate `Rc`. So a pass that rewrites or measures predicates must reach
    /// all of them — `ty` alone silently misses the slot a comprehension filter's
    /// predicate actually lives in (`Cast.target`, which downstream
    /// `lambda_elim` and operator conversion read). Enumerate here rather than
    /// re-deriving the set per pass: a new type-slot-bearing variant then updates
    /// one place instead of every such pass, and a pass cannot acquire a blind
    /// spot by omission.
    ///
    /// **A binder's annotation is a slot, not decoration**, even though it is a
    /// short-lived one: lowering writes the user's declared type there and
    /// inference clears it ([`TypedBinding::user_annotation`]). Any pass that runs
    /// *before* inference completes — and lowering's own rewrites — therefore has a
    /// binder annotation to reach, and a walk that visits only `b.ty` misses every
    /// predicate riding one.
    ///
    /// **Coverage is exact — every variant, no exceptions**, including a
    /// [`TypedExprNode::Transact`]'s `domain` and `parameter`. A `Transact` is born by
    /// `planning::plan_loops` and its sequencing domain is the extent of the source
    /// it iterates, refinements and all, so a `mut` accumulator over a filtered
    /// collection carries that filter's predicate there as well as on every other
    /// slot the same extent reaches; a nested `Transact`'s `parameter` carries the same
    /// filter again, lifted onto the pair. `planning::compile_refinement_predicates`
    /// rewrites predicates through this walk, and the post-planning `typecheck`
    /// compares refinements by structural equality, so a slot this walk skipped
    /// would hold the bare predicate while its siblings hold the compiled one and
    /// the node's own type would contradict it. The exhaustiveness
    /// this claims is checked, not asserted:
    /// `walk_type_slots_covers_every_carried_type_slot`.
    ///
    /// Callers that also need slots reachable *through* a type (a `Fun` domain, a
    /// refinement predicate's own type slots) compose this with
    /// [`Type::walk_children`] — see
    /// [`crate::ccl::ccl_utils::distinct_predicate_rcs`].
    pub fn walk_type_slots<'a>(&'a self, mut f: impl FnMut(&'a Type)) {
        self.walk_ambient_type_slots(&mut f);
        let scoped = match &self.node {
            TypedExprNode::For { target, .. } => std::slice::from_ref(target),
            TypedExprNode::Lambda { params, .. } => params.get(1..).unwrap_or_default(),
            _ => &[],
        };
        for binding in scoped {
            f(&binding.ty);
            if let Some(annotation) = &binding.user_annotation {
                f(&annotation.ty);
            }
        }
    }

    /// The type slots of [`walk_type_slots`](Self::walk_type_slots) that sit in the node's own
    /// scope: every slot but a `For` target's, which the position scopes over, and a lambda's
    /// parameters after the first, which the ones before them scope over
    /// ([`crate::ccl::scope::ScopedItem::TypeSlot`]). A walk reading the names a type reads
    /// takes these here and the others from [`crate::ccl::scope::for_each_scoped_item`].
    pub fn walk_ambient_type_slots<'a>(&'a self, mut f: impl FnMut(&'a Type)) {
        f(&self.ty);
        if let Some(annotation) = &self.user_annotation {
            f(annotation);
        }
        match &self.node {
            TypedExprNode::Begin { domain, .. } => f(domain),
            TypedExprNode::Cast { target, .. } | TypedExprNode::Feed { row: target, .. } => {
                f(target)
            }
            TypedExprNode::Member { domain, source, .. } => {
                f(domain);
                if let Some(source) = source {
                    f(source);
                }
            }
            TypedExprNode::LetType { ty, .. } => ty.walk_types(&mut f),
            TypedExprNode::Run { types, .. } => types.iter().for_each(|(_, _, ty)| f(ty)),
            TypedExprNode::Try { handlers, .. } => handlers.iter().for_each(|h| f(&h.catches)),
            TypedExprNode::Borrow(place) | TypedExprNode::MutWrite { place, .. } => {
                if let Some(ty) = &place.root_ty {
                    f(ty);
                }
            }
            _ => {}
        }
        if let TypedExprNode::TraitFn {
            operands, assoc, ..
        } = &self.node
        {
            operands
                .iter()
                .chain(assoc.iter().map(|(_, t)| t))
                .for_each(&mut f);
        }
        if let TypedExprNode::Transact {
            domain, parameter, ..
        } = &self.node
        {
            f(domain);
            if let Some(parameter) = parameter {
                f(parameter);
            }
        }
        let ambient_binders = match &self.node {
            TypedExprNode::For { .. } => None,
            TypedExprNode::Lambda { params, .. } => Some(params.first()),
            _ => Some(None),
        };
        match ambient_binders {
            None => {}
            Some(Some(first)) => {
                f(&first.ty);
                if let Some(annotation) = &first.user_annotation {
                    f(&annotation.ty);
                }
            }
            Some(None) => self.walk_binders(|b| {
                f(&b.ty);
                if let Some(annotation) = &b.user_annotation {
                    f(&annotation.ty);
                }
            }),
        }
    }

    /// The nominal declarations this node holds outside its type slots: constructor heads,
    /// constructor patterns and method candidates. Child expressions are visited separately.
    pub fn walk_nominal_decls_mut(
        &mut self,
        mut f: impl FnMut(&mut std::rc::Rc<crate::ccl::nominal::NominalDecl>),
    ) {
        match &mut self.node {
            TypedExprNode::NominalCtor { decl, .. } => f(decl),
            TypedExprNode::Case { branches, .. } => {
                for branch in branches {
                    if let Some(Pattern {
                        head: PatternHead::Constructor { decl, .. },
                        ..
                    }) = &mut branch.pattern
                    {
                        f(decl);
                    }
                }
            }
            TypedExprNode::Method { candidates, .. } => {
                for candidate in candidates {
                    f(&mut candidate.decl);
                }
            }
            _ => {}
        }
    }

    /// Mutable analog of [`walk_type_slots`](Self::walk_type_slots), for passes
    /// that rewrite type slots in place. Kept in lockstep with it — any new
    /// type-slot-bearing variant must appear in both.
    pub fn walk_type_slots_mut(&mut self, mut f: impl FnMut(&mut Type)) {
        self.walk_ambient_type_slots_mut(&mut f);
        if let TypedExprNode::For { target, .. } = &mut self.node {
            f(&mut target.ty);
            if let Some(annotation) = &mut target.user_annotation {
                f(&mut annotation.ty);
            }
        }
    }

    /// Mutable analog of [`Self::walk_ambient_type_slots`].
    pub fn walk_ambient_type_slots_mut(&mut self, mut f: impl FnMut(&mut Type)) {
        f(&mut self.ty);
        if let Some(annotation) = &mut self.user_annotation {
            f(annotation);
        }
        match &mut self.node {
            TypedExprNode::Begin { domain, .. } => f(domain),
            TypedExprNode::Cast { target, .. } | TypedExprNode::Feed { row: target, .. } => {
                f(target)
            }
            TypedExprNode::Member { domain, source, .. } => {
                f(domain);
                if let Some(source) = source {
                    f(source);
                }
            }
            TypedExprNode::LetType { ty, .. } => ty.walk_types_mut(&mut f),
            TypedExprNode::Run { types, .. } => types.iter_mut().for_each(|(_, _, ty)| f(ty)),
            TypedExprNode::Try { handlers, .. } => {
                handlers.iter_mut().for_each(|h| f(&mut h.catches));
            }
            TypedExprNode::Borrow(place) | TypedExprNode::MutWrite { place, .. } => {
                if let Some(ty) = &mut place.root_ty {
                    f(ty);
                }
            }
            _ => {}
        }
        if let TypedExprNode::TraitFn {
            operands, assoc, ..
        } = &mut self.node
        {
            operands
                .iter_mut()
                .chain(assoc.iter_mut().map(|(_, t)| t))
                .for_each(&mut f);
        }
        if let TypedExprNode::Transact {
            domain, parameter, ..
        } = &mut self.node
        {
            f(domain);
            if let Some(parameter) = parameter {
                f(parameter);
            }
        }
        if !matches!(self.node, TypedExprNode::For { .. }) {
            self.walk_binders_mut(|b| {
                f(&mut b.ty);
                if let Some(annotation) = &mut b.user_annotation {
                    f(&mut annotation.ty);
                }
            });
        }
    }

    /// The name of every binder this node declares, outermost first: a `For`'s position, which
    /// is a name alone, then each [`walk_binders`](Self::walk_binders) binder's.
    pub fn walk_bound_names<'a>(&'a self, mut f: impl FnMut(&'a Name)) {
        if let TypedExprNode::For { position, .. } = &self.node {
            f(position);
        }
        self.walk_binders(|b| f(&b.name));
    }

    /// Does this node declare any binder? The cheap half of
    /// [`walk_bound_names`](Self::walk_bound_names), for callers that only need to know
    /// whether a node opens a scope at all (see
    /// [`crate::ccl::scope::for_each_scoped_item_mut`], which skips its
    /// scope-collection pass entirely for the overwhelmingly common node that
    /// binds nothing).
    pub fn binds_any(&self) -> bool {
        let mut binds = false;
        self.walk_bound_names(|_| binds = true);
        binds
    }

    /// Each binding statement of the chain this node heads, in order: each `Let`, `MutDecl`
    /// and `DefGroup`, through each `ExprStmt` to the statement after it, down to the chain's
    /// last expression. A module's top level is such a chain.
    pub fn chain_statements(&self) -> Vec<&TypedExpr> {
        let mut statements = Vec::new();
        let mut at = self;
        loop {
            at = match &at.node {
                TypedExprNode::Let { body, .. }
                | TypedExprNode::MutDecl { body, .. }
                | TypedExprNode::DefGroup { body, .. } => {
                    statements.push(at);
                    body
                }
                TypedExprNode::ExprStmt { body, .. } => body,
                _ => return statements,
            };
        }
    }

    /// The binder of each statement of the chain this node heads, in order
    /// ([`chain_statements`](Self::chain_statements)).
    pub fn chain_binders(&self) -> Vec<&TypedBinding> {
        let mut binders = Vec::new();
        for statement in self.chain_statements() {
            match &statement.node {
                TypedExprNode::Let { binding, .. } | TypedExprNode::MutDecl { binding, .. } => {
                    binders.push(binding)
                }
                TypedExprNode::DefGroup { bindings, .. } => {
                    binders.extend(bindings.iter().map(|(binding, _)| binding))
                }
                _ => unreachable!("a chain statement is a `Let`, a `MutDecl` or a `DefGroup`"),
            }
        }
        binders
    }

    /// Mutable analog of [`fold_children`](Self::fold_children).
    ///
    /// Threads `init` through `f` while visiting each direct child by mutable
    /// reference.  Useful for bottom-up rewrites that want to OR a "changed"
    /// flag across children:
    ///
    /// ```ignore
    /// let changed = expr.fold_children_mut(false, |c, e| c | rewrite_once(e));
    /// ```
    pub fn fold_children_mut<T>(
        &mut self,
        init: T,
        mut f: impl FnMut(T, &mut TypedExpr) -> T,
    ) -> T {
        let mut acc = Some(init);
        self.walk_children_mut(|e| {
            let val = acc
                .take()
                .expect("fold_children_mut: closure invoked re-entrantly");
            acc = Some(f(val, e));
        });
        acc.expect("fold_children_mut: walk_children_mut dropped accumulator")
    }

    /// By-value transform of each direct child Expr.
    ///
    /// Moves each child out via [`std::mem::take`], passes it to `f`, and
    /// stores the returned value back in its slot.  Useful as the structural
    /// recursion step in by-value transformers like
    /// [`crate::ccl::lambda_elim::substitute`] — the caller writes
    /// `expr.map_children(|c| transform(c, args))` instead of plumbing
    /// `mem::take` and `walk_children_mut` by hand.
    pub fn map_children(&mut self, mut f: impl FnMut(TypedExpr) -> TypedExpr) {
        self.walk_children_mut(|child| {
            *child = f(std::mem::take(child));
        });
    }

    /// Fallible by-value transform of each direct child Expr.
    ///
    /// Like [`map_children`](Self::map_children), but `f` may return `Err`.
    /// On the first `Err`, the walk stops invoking `f` (remaining siblings
    /// still pass through `walk_children_mut`, but cheaply — just an `is_ok`
    /// check), and the error is returned from this method.  Children
    /// transformed before the failure remain in place.
    pub fn try_map_children<E>(
        &mut self,
        mut f: impl FnMut(TypedExpr) -> Result<TypedExpr, E>,
    ) -> Result<(), E> {
        let mut err: Result<(), E> = Ok(());
        self.walk_children_mut(|child| {
            if err.is_err() {
                return;
            }
            match f(std::mem::take(child)) {
                Ok(new) => *child = new,
                Err(e) => err = Err(e),
            }
        });
        err
    }
}

// Implement Default so that we can use std::mem::take out of Exprs.
impl Default for TypedExpr {
    fn default() -> Self {
        // Built *literally*, not via `Self::new`: a `mem::take` throwaway must
        // not fire `on_mint` and pollute an open recording. It carries the
        // reserved `PLACEHOLDER` id (never minted, ignored by `on_mint`) and is
        // always immediately overwritten, so it never reaches a checked tree.
        // Every default node shares this id, so two defaults compare equal (as
        // they already did — `node_id` is excluded from `PartialEq`).
        TypedExpr {
            node: TypedExprNode::Lit(Lit::int(0)),
            ty: Type::Hole,
            user_annotation: None,
            capabilities: crate::ccl::capabilities::Capabilities::none(),
            own_capabilities: crate::ccl::capabilities::Capabilities::none(),
            node_id: NodeId::PLACEHOLDER,
            site: None,
        }
    }
}

/// One key of a [`TypedExprNode::Transact`] — a single scalar mutable variable sharing
/// the mutable variable's sequencing domain.
#[derive(Debug, PartialEq)]
pub struct TransactKey {
    /// The key — the (α-uniquified) `Name` of the mutable variable. A read of the
    /// variable projects [`Name::field_key`] of the history record (`__hist.k`).
    pub name: Name,
    /// The initial value (the scalar seed), evaluated once outside every writer's
    /// scope: the value the key holds before its domain's first position. The key's history
    /// is `Fun(domain, V)`; a trailing read samples its value `V` where the store finishes
    /// (`final_read(history)`), which is `init` when the mutable variable ran zero positions.
    pub init: TypedExpr,
    /// The site that names the key's store: an induction store's loop, a transactional
    /// store's declaration (`src/ccl/design/sites.md`, "Stores").
    pub site: Option<std::rc::Rc<crate::ccl::site::Site>>,
}

/// One writer of a [`TypedExprNode::Transact`] — loop-shaped, mirroring a
/// mutation-loop accumulator arm but reading the *shared* mutable variables rather than a
/// private accumulator.
#[derive(Debug, PartialEq)]
pub struct WriterSite {
    /// An induction accumulator orders the transactions of its enclosing loop by position.
    pub ordered: bool,
    /// The writer's **read-set**: the mutable variable keys whose snapshot value the body
    /// reads, in body-parameter order. The body is fed `(snap_{k₀}, …,
    /// snap_{k_{r-1}}, item)` — each `read_keys[i]` bound as position `i` — so
    /// an in-body read of a mutable variable resolves to its snapshot by lexical
    /// shadowing (the accumulator pattern, generalized to several keys).
    pub read_keys: Vec<Name>,
    /// The writer's **write-set**: the mutable variable keys the body proposes new values
    /// for. The decision's `writes` is keyed by these keys' `field_key`
    /// spellings, so `writes.k` is the new value for the key spelled `k` and this
    /// order fixes only the layout, not the correspondence.
    pub write_keys: Vec<Name>,
    /// Iteration source — a `Fun(D, item)` whose domain drives this writer and
    /// whose codomain elements are passed to [`Self::body`]. Sits *outside* the
    /// snapshot-parameter scope. Before `channelize`, where `transact_phase` builds the
    /// writer, a loop over a feed holds the channel here, typed `Feed`, and the function is
    /// its read view.
    pub source: TypedExpr,
    /// The per-position decision — ``Fun(Tuple(snap…, item), {writes: {k: {`fired{new} |
    /// `idle}…}, __to_<defer>*})``: reads the mutable variable snapshot and returns each
    /// key's write and each feed's tap, `` `fired `` where its path reaches it. A
    /// transaction that fires no write writes nothing at its tick, and an induction
    /// position that fires none carries every accumulator.
    pub body: TypedExpr,
    /// The item taps of earlier writers of the same `Transact` that [`Self::source`] reads,
    /// each bound in `source` to its name here: a block whose source carries the value of an
    /// earlier block in its own store (`src/ccl/design/mutability.md`, "A block reading
    /// another block's value"). Its value at an item is final at that writer's commit for the
    /// item. Empty for every other writer.
    pub fed_back: Vec<(TypedBinding, Label)>,
}

/// The constructors a `match` states did not build its scrutinee, and who states it
/// ([`TypedExprNode::Case`]'s `refuted`).
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct Refuted {
    /// The tags of the constructors stated.
    pub tags: Vec<Label>,
    /// Whether an unwrap `x!` states them: `x!` is the `match` with the arm
    /// `case Option::none: unreachable`, which the program does not write. A diagnostic names
    /// the unwrap's read rather than an arm.
    pub by_unwrap: bool,
}

/// A single branch in a [`TypedExprNode::Case`] expression.
///
/// A branch carries an optional structural [`Pattern`] (match a variant tag
/// of the enclosing `Case`'s scrutinee, binding its payload) and an optional
/// boolean `guard`. The branch wins when its pattern matches *and* its guard
/// is `true`; `body` is then evaluated in scope of any pattern binding.
///
/// Branch kinds:
/// - guard only (`pattern: None`) — a classic `if`/`elif` condition;
/// - pattern only — a bare `case .Tag(x):` arm; its `guard` is the literal
///   `true` (the structural match alone decides the branch);
/// - both — `case .Tag(x) if x > 0:`, matching structure and logic at once.
#[derive(Debug, PartialEq)]
pub struct Branch {
    /// Optional structural pattern. Requires the enclosing `Case` to have a
    /// scrutinee; `None` for a purely logical branch.
    pub pattern: Option<Pattern>,
    /// Boolean guard; constrained to
    /// [`Type::Base`]`(`[`BaseType::Bool`](crate::ccl::BaseType::Bool)`)` during inference. A pattern
    /// branch with no secondary filter carries a literal `true` guard, so
    /// the "first branch whose guard holds" rule is uniform.
    pub guard: TypedExpr,
    /// Value expression; evaluated when the branch wins.
    pub body: TypedExpr,
}

/// One clause of a [`TypedExprNode::Try`]: the type it catches, the exception's binder,
/// and the value it gives in place of the body's.
#[derive(Debug, PartialEq)]
pub struct Handler {
    /// The type the clause catches: each exception whose type is a subtype of it.
    pub catches: Type,
    /// The caught exception, at `catches`. A clause that names none binds a fresh name
    /// nothing reads.
    pub binding: TypedBinding,
    pub body: TypedExpr,
}

/// One type's method a [`TypedExprNode::Method`] may resolve to.
#[derive(Debug, PartialEq)]
pub struct MethodCandidate {
    /// The nominal type declaring the method.
    pub decl: std::rc::Rc<crate::ccl::nominal::NominalDecl>,
    /// The number of value parameters the method declares after `self`.
    pub params: usize,
    /// A reference to the method's binding.
    pub function: TypedExpr,
    /// Whether linking added the candidate: a run's copy of another module's public
    /// method, which a call takes only where its binding is in scope. A program may hold
    /// several copies of one type's method, and every one is the same function.
    pub copy: bool,
}

/// What a [`Pattern`] matches: a structural variant's tag, or a nominal type's
/// constructor (`docs/chl-spec.md`, "4.9 `match` — tag dispatch").
///
/// Both match a runtime row by the same tag, so a pass that only dispatches reads
/// [`Pattern::tag`]. Inference types the two differently, which is why they are two
/// variants: a tag relates the scrutinee to a structural variant, and a constructor to its
/// declaration ([`crate::ccl::infer`]'s `emit_case`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum PatternHead {
    /// `` `tag ``: a tag of a structural variant.
    Tag(Label),
    /// `N::c`: the constructor `ctor` of the nominal type `decl`. Every head of one `Case`
    /// names the same declaration, or none does.
    Constructor {
        decl: std::rc::Rc<crate::ccl::nominal::NominalDecl>,
        ctor: SmolStr,
    },
}

/// As the source spells the head: `` `tag `` or `N::c`.
impl std::fmt::Display for PatternHead {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            PatternHead::Tag(tag) => write!(f, "`{tag}"),
            PatternHead::Constructor { decl, ctor } => write!(f, "{}::{ctor}", decl.name),
        }
    }
}

impl PatternHead {
    /// The tag a matching row carries: the tag itself, or the constructor's
    /// ([`crate::ccl::nominal::NominalDecl::tag`]).
    pub fn tag(&self) -> Label {
        match self {
            PatternHead::Tag(tag) => tag.clone(),
            PatternHead::Constructor { decl, ctor } => decl.tag(ctor),
        }
    }
}

/// The structural part of a [`Branch`]: a variant tag plus the binding that
/// receives its payload — `` `Tag(binder) ``, the destructuring form mirroring
/// [`TypedExprNode::VariantCtor`]'s construction.
///
/// Matches one tag of the enclosing [`TypedExprNode::Case`]'s scrutinee and
/// binds the payload to `binding.name`; `binding.ty` is filled in by
/// inference to the per-tag narrowed payload type.
#[derive(Debug, PartialEq)]
pub struct Pattern {
    /// What this branch matches; its tag must agree with one of the scrutinee's.
    pub head: PatternHead,
    /// The head occurrence: where the arm writes the tag or the constructor.
    pub head_occurrence: Occurrence,
    /// Payload binding, in scope for the branch's `guard` and `body`.
    ///
    /// Always present, including for an arm whose source named no payload: the name is
    /// then a reserved spelling nothing can refer to. [`Self::empty_payload`] carries
    /// what the source said about the payload's type; the presence of this does not.
    pub binding: TypedBinding,
    /// Whether the arm asserts the tag carries **nothing**: the surface `` case
    /// `tag: ``, as against `` case `tag(_): ``, which has a payload it does not read.
    ///
    /// The claim is about the type, so it is a constraint rather than a formality.
    /// `` `some{Int} `` and `` `some `` are different types, and an arm that names no
    /// payload does not match the first. `emit_case` records it as `payload <: Unit` on
    /// that arm alone, which lets the rejection name the arm.
    pub empty_payload: bool,
}

impl Pattern {
    /// The tag a matching row carries ([`PatternHead::tag`]).
    pub fn tag(&self) -> Label {
        self.head.tag()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn leaf(name: &str) -> TypedExpr {
        TypedExpr::var(name)
    }

    // Both operands at each level have the same refinement. Each level adds one
    // predicate allocation but doubles the number of paths to the innermost one.
    fn shared_predicates(depth: usize, mut predicate: TypedExpr) -> TypedExpr {
        use crate::ccl::{BaseType, CompareKind, Refinement};
        for _ in 0..depth {
            let ty = Type::refined_one(
                Type::Base(BaseType::Int),
                Refinement::born(std::rc::Rc::new(predicate)),
            );
            predicate = TypedExpr::binop(
                leaf("x").with_ty(ty.clone()),
                BinOpKind::Compare(CompareKind::Greater),
                leaf("y").with_ty(ty),
            )
            .with_ty(Type::Base(BaseType::Bool));
        }
        predicate
    }

    #[test]
    fn argument_list_search_visits_each_shared_predicate_once() {
        const DEPTH: usize = 12;
        let tree = shared_predicates(DEPTH, leaf("ready"));
        let mut seen = std::collections::HashSet::new();
        let mut edges = 0;
        assert!(!tree.holds_an_argument_list_in(&mut |ptr| {
            edges += 1;
            seen.insert(ptr)
        }));
        assert_eq!(seen.len(), DEPTH);
        assert_eq!(edges, 2 * DEPTH);
        assert!(!tree.holds_an_argument_list());

        let call = TypedExpr::apply(TypedExpr::arguments(vec![]), leaf("ready"));
        let mut nested = shared_predicates(DEPTH, call);
        assert!(nested.holds_an_argument_list());
        nested.erase_argument_lists();
        assert!(!nested.holds_an_argument_list());
    }

    #[test]
    fn deep_child_walks_visit_every_node() {
        fn count(e: &TypedExpr) -> usize {
            1 + e.fold_children(0, |n, child| n + count(child))
        }
        fn count_mut(e: &mut TypedExpr) -> usize {
            1 + e.fold_children_mut(0, |n, child| n + count_mut(child))
        }

        let mut tree = leaf("x");
        for _ in 0..20_000 {
            tree = TypedExpr::binop(tree, BinOpKind::Concat, leaf("x"));
        }
        let mut copied = tree.duplicate();
        let copied_count = count(&copied);
        while let TypedExprNode::BinOp { left, .. } = copied.node {
            copied = *left;
        }
        assert_eq!(copied_count, 40_001);
        let immutable = count(&tree);
        let mutable = count_mut(&mut tree);
        // Drop the linear tree iteratively. Its destructor recurses outside the child walks.
        while let TypedExprNode::BinOp { left, .. } = tree.node {
            tree = *left;
        }
        assert_eq!((immutable, mutable), (40_001, 40_001));
    }

    /// `Copair([a, b])` with no nested operands is preserved as-is.
    #[test]
    fn copair_flat_input_is_unchanged() {
        let result = TypedExpr::copair(vec![leaf("a"), leaf("b")]);
        let TypedExprNode::Copair(ops) = result.node else {
            panic!("expected Copair node");
        };
        assert_eq!(ops.len(), 2);
        assert!(
            !ops.iter()
                .any(|e| matches!(&e.node, TypedExprNode::Copair(_))),
            "operands must be flat"
        );
    }

    /// `((a ++ b) ++ c)` (left-nested) flattens to a flat 3-ary node.
    #[test]
    fn copair_flattens_left_nested() {
        let ab = TypedExpr::copair(vec![leaf("a"), leaf("b")]);
        let abc = TypedExpr::copair(vec![ab, leaf("c")]);
        let TypedExprNode::Copair(ops) = abc.node else {
            panic!("expected Copair node");
        };
        assert_eq!(ops.len(), 3);
        assert!(
            !ops.iter()
                .any(|e| matches!(&e.node, TypedExprNode::Copair(_))),
            "operands must be flat"
        );
        let names: Vec<&str> = ops
            .iter()
            .map(|e| match &e.node {
                TypedExprNode::Var(n) => n.base(),
                _ => panic!("expected Var operand"),
            })
            .collect();
        assert_eq!(names, vec!["a", "b", "c"]);
    }

    /// `(a ++ (b ++ c))` (right-nested) flattens to a flat 3-ary node.
    #[test]
    fn copair_flattens_right_nested() {
        let bc = TypedExpr::copair(vec![leaf("b"), leaf("c")]);
        let abc = TypedExpr::copair(vec![leaf("a"), bc]);
        let TypedExprNode::Copair(ops) = abc.node else {
            panic!("expected Copair node");
        };
        assert_eq!(ops.len(), 3);
        let names: Vec<&str> = ops
            .iter()
            .map(|e| match &e.node {
                TypedExprNode::Var(n) => n.base(),
                _ => panic!("expected Var operand"),
            })
            .collect();
        assert_eq!(names, vec!["a", "b", "c"]);
    }

    /// `(((a ++ b) ++ c) ++ d)` (two levels of left nesting) flattens to 4.
    #[test]
    fn copair_flattens_double_nested() {
        let ab = TypedExpr::copair(vec![leaf("a"), leaf("b")]);
        let abc = TypedExpr::copair(vec![ab, leaf("c")]);
        let abcd = TypedExpr::copair(vec![abc, leaf("d")]);
        let TypedExprNode::Copair(ops) = abcd.node else {
            panic!("expected Copair node");
        };
        assert_eq!(ops.len(), 4);
        assert!(
            !ops.iter()
                .any(|e| matches!(&e.node, TypedExprNode::Copair(_))),
        );
    }

    /// Every `Type` a node carries *directly* is reached by
    /// [`TypedExpr::walk_type_slots`] — or is a named, justified exception.
    ///
    /// Stamps a distinct `Type::DataSource` marker into each slot and asserts the
    /// walk reports exactly the expected set. A marker is used rather than a real
    /// type because the point is slot *reachability*, not type content.
    ///
    /// The full inventory of directly-carried `Type`s in the AST: `TypedExpr.ty`,
    /// `TypedExpr.user_annotation`, `TypedBinding.ty`, `TypedBinding.user_annotation`,
    /// `TypedExprNode::Cast.target`, and `TypedExprNode::Transact.domain`. The walk
    /// covers all six.
    #[test]
    fn walk_type_slots_covers_every_carried_type_slot() {
        fn marker(name: &str) -> Type {
            Type::DataSource(name.into())
        }
        fn reached(e: &TypedExpr) -> Vec<String> {
            let mut seen = Vec::new();
            e.walk_type_slots(|ty| {
                if let Type::DataSource(n) = ty {
                    seen.push(n.to_string());
                }
            });
            seen.sort();
            seen
        }

        // A binder-bearing node: node type + annotation, binder type + annotation.
        let mut lam = TypedExpr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "x".into(),
                ty: marker("param_ty"),
                user_annotation: Some(Annotation::new(
                    marker("param_annotation"),
                    Occurrence::mint(),
                )),
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(TypedExpr::lit(Lit::Unit)),
        });
        lam.ty = marker("node_ty");
        lam.user_annotation = Some(marker("node_annotation"));
        assert_eq!(
            reached(&lam),
            vec!["node_annotation", "node_ty", "param_annotation", "param_ty"],
            "a binder's annotation carries a mutable variable's history — see \
             `walk_type_slots`"
        );

        // `Cast` carries a target beyond its own type.
        let mut cast = TypedExpr::cast(TypedExpr::lit(Lit::Unit), marker("cast_target"));
        cast.ty = marker("node_ty");
        assert_eq!(reached(&cast), vec!["cast_target", "node_ty"]);

        let mut place = Place::whole("r", Occurrence::mint());
        place.root_ty = Some(Box::new(marker("loan_root")));
        let mut loan = TypedExpr::borrow(place);
        loan.ty = marker("loan_type");
        assert_eq!(reached(&loan), vec!["loan_root", "loan_type"]);
        loan.walk_type_slots_mut(|ty| *ty = marker("rewritten"));
        assert_eq!(reached(&loan), vec!["rewritten", "rewritten"]);

        // A `Transact` carries its sequencing domain beyond its own type, and that
        // domain holds the iterated source's refinements — the predicates
        // `planning::compile_refinement_predicates` rewrites through this walk.
        let mut txn = TypedExpr::new(TypedExprNode::Transact {
            keys: Vec::new(),
            writers: Vec::new(),
            domain: marker("transact_domain"),
            parameter: None,
        });
        txn.ty = marker("node_ty");
        assert_eq!(reached(&txn), vec!["node_ty", "transact_domain"]);

        // A nested `Transact` carries its writers' parameter too, which holds the same
        // filter lifted onto the pair.
        let mut nested = TypedExpr::new(TypedExprNode::Transact {
            keys: Vec::new(),
            writers: Vec::new(),
            domain: marker("transact_domain"),
            parameter: Some(marker("writer_parameter")),
        });
        nested.ty = marker("node_ty");
        assert_eq!(
            reached(&nested),
            vec!["node_ty", "transact_domain", "writer_parameter"]
        );

        // A `TraitFn` carries its trait's operand types, which coalescing resolves to
        // choose the instance, and the associated types it states.
        let mut trait_fn = TypedExpr::new(TypedExprNode::TraitFn {
            trait_: std::rc::Rc::new(crate::ccl::lower::std_instances())
                .std_trait(crate::ccl::infer::solver::traits::StdTrait::Addable),
            function: "add".into(),
            operands: vec![marker("operand")],
            assoc: vec![(
                crate::ccl::infer::solver::traits::Assoc::output(),
                marker("assoc"),
            )],
            obligation: CallObligation::default(),
        });
        trait_fn.ty = marker("node_ty");
        assert_eq!(reached(&trait_fn), vec!["assoc", "node_ty", "operand"]);
    }
}
