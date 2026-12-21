// ---------------------------------------------------------------------------
// Operator/projection scheme registry
// ---------------------------------------------------------------------------

use crate::ccl::F_TIME;
use crate::ccl::F_WRITE;
use crate::ccl::infer::solver::Solver;
use std::borrow::Cow;
use std::collections::BTreeMap;

use crate::ccl::FieldKey;
use crate::ccl::infer::solver::traits::{Assoc, OperatorCall, StdTrait};
use crate::ccl::infer::solver::{PolyScheme, fresh_var, fun, prim};
use crate::ccl::ops::REFINE_OPS;
use crate::ccl::{AggregateKind, BaseType, BinOpKind, Builtin, Level, Type, UnaryOpKind};

use super::product;

/// Where a trait-typed operator's result type comes from, and the refinement the operator
/// states of it.
///
/// This is the operator's half of the contract, which is why it lives here beside the
/// signatures rather than with the traits: a trait *associates* a type when that type
/// depends on the types satisfying it, and an operator whose result is the same
/// whatever it accepts states that itself. Keeping the two apart is what stops a
/// constant from being mis-recorded as an associated type.
///
/// The refinement ([`refinement_of_binop`]) is the operator's in either case, the same
/// whichever instance answers: `^-`'s result is `Subtractable`'s `Output` refined by
/// `__elem == 𝑎 - 𝑏`, and `^<`'s is `Bool` refined by `__elem == (𝑎 < 𝑏)`.
#[derive(Debug, Clone)]
pub enum OperatorResult {
    /// An associated type of the required trait — `+`'s result is `Addable`'s
    /// `Output`.
    Associated(Assoc, Option<crate::ccl::RefinementTemplate>),
    /// Fixed by the operator regardless of the operand types — `==` yields `Bool` for
    /// every pair `Equatable` accepts, which is why `Equatable` associates nothing.
    Fixed(BaseType, Option<crate::ccl::RefinementTemplate>),
}

/// How an operator states what it requires of its operands.
///
/// Two shapes, because there are two genuinely different situations: an operator
/// whose operand types are *fixed* is fully described by a signature, and one that is
/// polymorphic in them is not — the only relation a signature can state between two
/// operands is that they share a variable, which also forces every other lattice
/// dimension to agree.
pub(super) enum OpSignature {
    /// The compiler-generated same-value judgment `≡`, not a trait invocation.
    SameValue,
    /// A fixed signature: `and`, `or`, …, `++`, and `not`, with the refinement the operator
    /// states of its result, if it states one.
    Scheme(PolyScheme, Option<crate::ccl::RefinementTemplate>),
    /// The operands — **all of them, in order** — are the arguments of exactly one
    /// obligation `trait_(𝐴₁, …, 𝐴ₙ)`, and the operator's result is either fixed or
    /// one of *that* obligation's associated types.
    ///
    /// Deliberately narrower than "this operator is trait-typed", and named for the
    /// shape rather than the mechanism because it cannot express: more than one
    /// obligation; an obligation over a subset of the operands; a separate obligation
    /// per operand; or a result drawn from some obligation other than the one
    /// constraining the operands. Every operator has this shape today. One that did
    /// not would want its own rule in `emit_node` rather than a wider variant here,
    /// since a wider variant would have to be interpreted somewhere and that
    /// interpretation is what a rule *is*.
    SingleObligation {
        /// The trait the operands jointly satisfy, which `std` declares.
        trait_: StdTrait,
        /// Where the operator's own result type comes from.
        result: OperatorResult,
    },
}

/// The refinement `op` states of its result, `__elem == 𝑎 op 𝑏`, or `None` for an operator
/// whose result is unrefined. The `^` siblings refine their result: `^+`, `^-`, `^*`, the
/// comparisons other than `!=`, `^and` and `^or`. Under [`REFINE_OPS`] so does each operator
/// that has a `^` sibling.
fn refinement_of_binop(op: BinOpKind) -> Option<crate::ccl::RefinementTemplate> {
    (op.is_refined() || (REFINE_OPS && op.refined().is_some()))
        .then_some(crate::ccl::RefinementTemplate::BinOp(op))
}

/// The refinement `op` states of its result, `__elem == op 𝑎`: `^not`'s, `not`'s under
/// [`REFINE_OPS`], and none for any other unary operator.
fn refinement_of_unary(op: UnaryOpKind) -> Option<crate::ccl::RefinementTemplate> {
    (op.is_refined() || (REFINE_OPS && op.refined().is_some()))
        .then_some(crate::ccl::RefinementTemplate::UnaryOp(op))
}

/// Schemes for operators that lift cleanly to fixed signatures.
///
/// Each scheme is built once per [`InferCtx`](super::context::InferCtx);
/// `instantiate` runs at every use site to mint fresh quantified variables.
/// Operators with structural result types (`BinOp::CollectionUnion`) and nodes
/// whose typing rules require AST-level reasoning (`Apply`, `Lambda`,
/// `Let`, `Case`, `List`, …) are handled by per-case rules in
/// `emit_node` rather than via this registry.
///
/// Arithmetic, comparison and negation are absent for a different reason: they are
/// polymorphic in their operands, which no signature can state without also forcing
/// every other lattice dimension to agree. They state a
/// [`Trait`](crate::ccl::infer::solver::traits::Trait) instead — see [`OpSignature`], which is
/// what a lookup here returns.
pub struct OperatorSchemes {
    /// `Bool → Bool → Bool`.
    bool_logic: PolyScheme,
    /// `String → String → String`.
    concat: PolyScheme,
    /// `Bool → Bool`.
    not_op: PolyScheme,
    /// `∀α. (α → Int) → Int` — the full Sum operator type, applied
    /// directly to the input collection (function), folding its Int
    /// codomain to an Int.
    aggregate_sum: PolyScheme,
    /// `∀α γ. (α → γ) → γ` — the full Max operator type, applied directly
    /// to the input collection (function), folding its codomain γ to a
    /// result of the same type.
    aggregate_max: PolyScheme,
    /// `∀α γ. (α → γ) → γ` — the full Min operator type, applied directly
    /// to the input collection (function), folding its codomain γ to a
    /// result of the same type.
    aggregate_min: PolyScheme,
    /// `∀α γ. (α → γ) → unit` — the terminal aggregate ([`AggregateKind::Drain`]):
    /// consume a collection of any element type and yield `unit`. Used by the
    /// `set` constructor's group collapse.
    aggregate_drain: PolyScheme,
    /// `∀α γ. (α → γ) → γ` — the singleton aggregate ([`AggregateKind::Sole`]):
    /// a group's one element. Shares `Max`'s shape, differing in the fold law.
    /// Used by the `map` constructor's group collapse.
    aggregate_sole: PolyScheme,
    /// `∀α β. ((α → β), β) → β` — extract the final value from a
    /// function-typed collection, falling back to the default scalar when the
    /// collection's domain is empty. Polymorphic in both the collection's domain
    /// (`α`) and the shared codomain/default type (`β`); inline construction
    /// is required because both vars are shared across positions, which
    /// `normalize_annotation` (one fresh var per `Hole`) can't express.
    final_or_default: PolyScheme,
    /// `∀𝑑 𝑣. (𝑑 ⤇ 𝑣) ⇒ Σ (σ : [𝑑]). σ ⤇ 𝑣` — [`Builtin::Box`], the way into a sum.
    /// Inline-built because `𝑑` is shared between the parameter's domain and the sum's
    /// single candidate — a position inside a [`TypeKind`](crate::ccl::ty::TypeKind) rather than a type position
    /// `normalize_annotation` would reach — and `𝑣` between the parameter's codomain and
    /// the sum's.
    box_intro: PolyScheme,
    /// `∀ι ν. ((ι → ν), ι, ν) → ν` — the history value at the predecessor
    /// of the given position, or the default at the first position (the
    /// letrec guard accessor, [`Builtin::GetPrevSeq`]). Inline-built for
    /// the same reason as `final_or_default`: the domain `ι` and value `ν`
    /// are each shared across positions.
    get_prev_seq: PolyScheme,
    /// `∀ι τ ν. ((ι ⤇ {time: τ, write: ν}), τ, ν) → ν` — the write carried
    /// by the latest commit strictly before the given time, or the default if
    /// none (the transaction-domain guard accessor, [`Builtin::GetPrevTxn`]).
    /// The search position and each record's time share the store's commit domain `τ`.
    /// The write field, default, and result share `ν`.
    get_prev_txn: PolyScheme,
    /// `∀τ ν. Mut(ν, τ) → ν` — the terminal read of a root cell
    /// ([`Builtin::AwaitFinal`]). Lowering admits only a declared transactional place.
    await_final: PolyScheme,
    history: PolyScheme,
    /// `∀ι κ. (ι ⤇ κ) ⇒ (κ ⇒ Bool)` — [`Builtin::CollectionContains`], the
    /// characteristic predicate of a collection's outputs. Inline-built because `κ` is
    /// shared between the argument's codomain and the result's domain, and that sharing
    /// is what pins a key domain's key type from inside that domain's own
    /// refinement.
    collection_contains: PolyScheme,
    /// `∀𝑑 𝑣. ((𝑘: 𝑑) ⤇ 𝑣) ⇒ (𝑑 ⤇ 𝑑)` — [`Builtin::MapDomain`], a collection's keys, each at
    /// itself. Inline-built because `𝑑` is shared between the parameter's domain and both
    /// positions of the result.
    map_domain: PolyScheme,
}

/// The level every operator scheme is quantified at.
const SCHEME_LEVEL: Level = 0;
/// The level a scheme's own variables are minted at, so `instantiate(0)` mints fresh copies.
const BODY_LEVEL: Level = 1;

impl OperatorSchemes {
    /// Build the registry. Schemes are quantified at level 0; their
    /// internal fresh vars live at level 1 so `instantiate(0)` mints
    /// fresh copies at the active inference level.
    pub fn new(solver: &mut Solver) -> Self {
        // Box: ∀δ ε. ((k: δ) ⤇ ε) ⇒ Σ (σ : [δ]). (k: σ) ⤇ ε — the sum over the one
        // candidate δ, the argument's *domain*. `δ` occurs among the candidates, which is
        // an *invariant* position, so the domain is pinned exactly rather than widened on
        // the way in; the element type `ε` is shared by the argument and the sum's
        // codomain, which is what makes the sum a collection over one of its candidates
        // rather than a value of one of them.
        //
        // The parameter is a **data function**, so boxing anything else is a type error at
        // the call rather than a sum nothing can consume
        // (`src/ccl/design/type-inference.md`, "Only a term builds a sum").
        //
        // **Both functions name their element binder, and name it the same.** A dependent
        // collection's element type mentions the index — `groupby` produces
        // `(__gb_k: Int) ⤇ ({0..3 | … == __gb_k} ⤇ Int)` — so the argument's binder
        // corresponds to `k` on the way in, and `ε` comes back mentioning `k`. The sum's
        // body declares it on the witness domain, which is what the binder meant: it ranges
        // over elements of whichever domain the witness picked. A body written `σ ⤇ ε`
        // would leave `k` free, which the escape check reports as an out-of-scope binder.
        //
        // `ε` stands under that binder in both functions, so its telescope holds it, and an
        // instantiation enters the binder its copy names into the copy's telescope
        // (`FreshenCache::site_telescope`).
        let elem = crate::ccl::Name::from("__box_k");
        let delta = fresh_var(solver, BODY_LEVEL);
        let epsilon = Type::Infer(crate::ccl::InferVar::fresh_in(
            solver,
            BODY_LEVEL,
            &crate::ccl::infer_var::Telescope::empty().extended(elem.clone()),
        ));
        let box_intro = PolyScheme::poly(
            SCHEME_LEVEL,
            fun(
                Type::Fun {
                    binder: crate::ccl::FunBinder::Whole(elem.clone()),
                    fun_kind: crate::ccl::FunKind::Data(None),
                    domain: Box::new(delta.clone()),
                    codomain: Box::new(epsilon.clone()),
                    capabilities: crate::ccl::capabilities::Capabilities::none(),
                },
                Type::sum_over(
                    crate::ccl::ty::TypeKind::Enumerated(vec![delta]),
                    Some(elem),
                    epsilon,
                ),
            ),
        );

        // CollectionContains: ∀ι κ. (ι ⤇ κ) ⇒ (κ ⇒ Bool). The argument is a **data**
        // function: membership in a collection's outputs is defined only where the
        // domain is the data, so the `⤇` rejects a compute function here rather than leaving
        // that to a convention. `κ` is shared between the morphism's codomain and the
        // predicate's domain, which is what resolves the refinement base at the use
        // site — a key domain `{κ | __elem ▷ (𝑚 ▷ collection_contains)}`
        // takes its key type from `𝑚` and needs nothing outside the predicate to pin it.
        let iota = fresh_var(solver, BODY_LEVEL);
        let kappa = fresh_var(solver, BODY_LEVEL);
        let collection_contains = PolyScheme::poly(
            SCHEME_LEVEL,
            fun(
                Type::data_fun(iota, kappa.clone()),
                fun(kappa, prim(BaseType::Bool)),
            ),
        );

        // MapDomain: ∀δ ε. ((k: δ) ⤇ ε) ⇒ (δ ⤇ δ). The parameter is a data function, whose
        // domain is invariant, so `δ` is the argument's key domain exactly. A dependent
        // collection's element type mentions its key, as `box`'s does, so `ε` stands under
        // the parameter's binder.
        let elem = crate::ccl::Name::from("__keys_k");
        let delta = fresh_var(solver, BODY_LEVEL);
        let epsilon = Type::Infer(crate::ccl::InferVar::fresh_in(
            solver,
            BODY_LEVEL,
            &crate::ccl::infer_var::Telescope::empty().extended(elem.clone()),
        ));
        let map_domain = PolyScheme::poly(
            SCHEME_LEVEL,
            fun(
                Type::Fun {
                    binder: crate::ccl::FunBinder::Whole(elem),
                    fun_kind: crate::ccl::FunKind::Data(None),
                    domain: Box::new(delta.clone()),
                    codomain: Box::new(epsilon),
                    capabilities: crate::ccl::capabilities::Capabilities::none(),
                },
                Type::data_fun(delta.clone(), delta),
            ),
        );

        // BoolLogic: Bool → Bool → Bool
        let bool_logic = PolyScheme::mono(fun(
            prim(BaseType::Bool),
            fun(prim(BaseType::Bool), prim(BaseType::Bool)),
        ));

        // Concat: String → String → String
        let concat = PolyScheme::mono(fun(
            prim(BaseType::String),
            fun(prim(BaseType::String), prim(BaseType::String)),
        ));

        // Not: Bool → Bool
        let not_op = PolyScheme::mono(fun(prim(BaseType::Bool), prim(BaseType::Bool)));

        // Sum: ∀α. (α ⤇ Int) → Int. The full operator type: consumes a
        // **collection** (a data function whose domain α is unconstrained) and
        // folds its Int codomain to an Int. Inline-built so α gets its own
        // fresh var even though it's unconstrained. The parameter function is a
        // consumer: data by construction, polymorphic in the slot, so a plain
        // collection and a sum satisfy it alike ([`Type::consumer_fun`]).
        let alpha = fresh_var(solver, BODY_LEVEL);
        let aggregate_sum = PolyScheme::poly(
            SCHEME_LEVEL,
            fun(
                Type::consumer_fun(
                    solver,
                    BODY_LEVEL,
                    &crate::ccl::infer_var::Telescope::empty(),
                    alpha.clone(),
                    prim(BaseType::Int),
                ),
                prim(BaseType::Int),
            ),
        );

        // Max: ∀α γ. (α ⤇ γ) → γ. Consumes a collection and folds its
        // codomain γ to a result of the same type.
        let alpha = fresh_var(solver, BODY_LEVEL);
        let gamma = fresh_var(solver, BODY_LEVEL);
        let aggregate_max = PolyScheme::poly(
            SCHEME_LEVEL,
            fun(
                Type::consumer_fun(
                    solver,
                    BODY_LEVEL,
                    &crate::ccl::infer_var::Telescope::empty(),
                    alpha,
                    gamma.clone(),
                ),
                gamma,
            ),
        );

        // Min: ∀α γ. (α ⤇ γ) → γ. Consumes a collection and folds its
        // codomain γ to a result of the same type.
        let alpha = fresh_var(solver, BODY_LEVEL);
        let gamma = fresh_var(solver, BODY_LEVEL);
        let aggregate_min = PolyScheme::poly(
            SCHEME_LEVEL,
            fun(
                Type::consumer_fun(
                    solver,
                    BODY_LEVEL,
                    &crate::ccl::infer_var::Telescope::empty(),
                    alpha,
                    gamma.clone(),
                ),
                gamma,
            ),
        );

        // Drain: ∀α γ. (α ⤇ γ) → unit. Consumes a collection of any element
        // type and yields the trivial `unit` — the terminal aggregate. `set`
        // uses it to collapse each key's (duplicate-bearing) group to the single
        // `unit` payload of `Set(K)`; consuming the group is also what abstracts its
        // key-dependence, since that is where the sum is consumed.
        let alpha = fresh_var(solver, BODY_LEVEL);
        let gamma = fresh_var(solver, BODY_LEVEL);
        let aggregate_drain = PolyScheme::poly(
            SCHEME_LEVEL,
            fun(Type::data_fun(alpha, gamma), prim(BaseType::Unit)),
        );

        // Sole: ∀α γ. (α ⤇ γ) → γ. Consumes a collection and yields its one
        // element, faulting on a collection holding more. `map` uses it to
        // collapse each key's group to that key's single entry; the fault is the
        // duplicate-key rejection.
        let alpha = fresh_var(solver, BODY_LEVEL);
        let gamma = fresh_var(solver, BODY_LEVEL);
        let aggregate_sole = PolyScheme::poly(
            SCHEME_LEVEL,
            fun(Type::data_fun(alpha, gamma.clone()), gamma),
        );

        // FinalOrDefault: ∀α β. ((α ⤇ β), β) → β. The first field is a
        // collection stream. Inline-built (not via `normalize_annotation`) so
        // the codomain of the stream and the default share one variable `β`.
        let alpha = fresh_var(solver, BODY_LEVEL);
        let beta = fresh_var(solver, BODY_LEVEL);
        let mut tup: BTreeMap<FieldKey, Type> = BTreeMap::new();
        tup.insert(
            FieldKey::Index(0),
            Type::data_fun(alpha.clone(), beta.clone()),
        );
        tup.insert(FieldKey::Index(1), beta.clone());
        let final_or_default = PolyScheme::poly(SCHEME_LEVEL, fun(product(tup), beta));

        // GetPrevSeq: ∀ι ν. ((ι ⤇ ν), ι, ν) → ν — history (a collection),
        // position, default.
        let iota = fresh_var(solver, BODY_LEVEL);
        let nu = fresh_var(solver, BODY_LEVEL);
        let mut tup: BTreeMap<FieldKey, Type> = BTreeMap::new();
        tup.insert(FieldKey::Index(0), Type::data_fun(iota.clone(), nu.clone()));
        tup.insert(FieldKey::Index(1), iota);
        tup.insert(FieldKey::Index(2), nu.clone());
        let get_prev_seq = PolyScheme::poly(SCHEME_LEVEL, fun(product(tup), nu));

        // GetPrevTxn: ∀ι ν. ((ι → {time: Txn, write: ν}), Txn, ν) → ν. The commit
        // stream is indexed by the writer's *iteration* domain `ι` (a UIntRange /
        // DataSource — the site's source, *not* `Txn`, per the builtin table in
        // design/mutability.md and the view type `transact_phase` stamps); the
        // search position and the record's `time` field are the concrete
        // commit-time `Txn`, and the carried write value `ν` is shared across the
        // record's `write` field, the default, and the result. Quantifying `ι`
        // (rather than pinning it to `Txn`, as `get_prev_seq` quantifies its
        // domain) keeps the scheme faithful to the site-indexed stream, so a
        // future routing of it through inference would not reject the real
        // commit view — inline-built like `get_prev_seq`.
        let iota = fresh_var(solver, BODY_LEVEL);
        let nu = fresh_var(solver, BODY_LEVEL);
        let time = fresh_var(solver, BODY_LEVEL);
        let commit_record = Type::Record(vec![(F_TIME, time.clone()), (F_WRITE, nu.clone())]);
        let mut tup: BTreeMap<FieldKey, Type> = BTreeMap::new();
        tup.insert(FieldKey::Index(0), Type::data_fun(iota, commit_record));
        tup.insert(FieldKey::Index(1), time);
        tup.insert(FieldKey::Index(2), nu.clone());
        let get_prev_txn = PolyScheme::poly(SCHEME_LEVEL, fun(product(tup), nu));

        let clock = fresh_var(solver, BODY_LEVEL);
        let nu = fresh_var(solver, BODY_LEVEL);
        let history = PolyScheme::poly(
            SCHEME_LEVEL,
            fun(
                Type::mutable(clock.clone(), nu.clone()),
                Type::map_of(clock.clone(), nu.clone()),
            ),
        );
        let await_final = PolyScheme::poly(SCHEME_LEVEL, fun(Type::mutable(clock, nu.clone()), nu));

        Self {
            box_intro,
            collection_contains,
            map_domain,
            bool_logic,
            concat,
            not_op,
            aggregate_sum,
            aggregate_max,
            aggregate_min,
            aggregate_drain,
            aggregate_sole,
            final_or_default,
            get_prev_seq,
            get_prev_txn,
            await_final,
            history,
        }
    }

    /// How `op`'s signature is stated — a fixed scheme, or a trait requirement.
    ///
    /// The split is total and exclusive: an operator whose operand types are fixed
    /// has a scheme, and one that is polymorphic in them has a trait. There is no
    /// operator with both, because a scheme that quantified over its operands could
    /// only relate them by *sharing a variable*, which is precisely the claim that
    /// is wrong in both polarities (see [`OpSignature::SingleObligation`]).
    /// Which typing rule `op` states.
    ///
    /// The arithmetic and comparison operators are polymorphic in their operands, so
    /// they state the trait their [`OperatorCall`] names; `and`/`or`/… and `++` have fixed
    /// operand types, so an ordinary scheme says everything there is to say and an
    /// obligation would add a mechanism with no choice to make.
    ///
    /// A scheme is cloned rather than borrowed so the caller's `ctx` borrow is
    /// released before the rule takes `ctx` mutably; a [`PolyScheme`] is `Rc`-shaped,
    /// so this is cheap.
    pub(super) fn binop(&self, op: BinOpKind) -> OpSignature {
        if op == BinOpKind::Compare(crate::ccl::CompareKind::SameValue) {
            return OpSignature::SameValue;
        }
        let refinement = refinement_of_binop(op);
        let Some(trait_) = OperatorCall::trait_of_binop(op) else {
            let scheme = match op {
                BinOpKind::BoolLogic(_) => self.bool_logic.clone(),
                BinOpKind::Concat => self.concat.clone(),
                _ => unreachable!("`{op:?}` requires a trait"),
            };
            return OpSignature::Scheme(scheme, refinement);
        };
        let result = match op {
            // Every comparison yields `Bool` whatever operands it accepts, so the result
            // is the operator's to state and `Equatable`/`Orderable` associate nothing.
            BinOpKind::Compare(_) => OperatorResult::Fixed(BaseType::Bool, refinement),
            _ => OperatorResult::Associated(Assoc::output(), refinement),
        };
        OpSignature::SingleObligation { trait_, result }
    }

    /// See [`Self::binop`] — the same split. `not` is genuinely monomorphic
    /// (`Bool → Bool`), so it keeps a scheme.
    pub(super) fn unary(&self, op: UnaryOpKind) -> OpSignature {
        let refinement = refinement_of_unary(op);
        match op {
            UnaryOpKind::Neg => OpSignature::SingleObligation {
                trait_: StdTrait::Negatable,
                result: OperatorResult::Associated(Assoc::output(), refinement),
            },
            UnaryOpKind::Not | UnaryOpKind::NotRefined => {
                OpSignature::Scheme(self.not_op.clone(), refinement)
            }
        }
    }

    pub(super) fn aggregate(&self, kind: AggregateKind) -> &PolyScheme {
        match kind {
            AggregateKind::Sum => &self.aggregate_sum,
            AggregateKind::Max => &self.aggregate_max,
            AggregateKind::Min => &self.aggregate_min,
            AggregateKind::Drain => &self.aggregate_drain,
            AggregateKind::Sole => &self.aggregate_sole,
        }
    }

    /// Polymorphic-builtin lookup. Returns `Some` for builtins whose
    /// signature has shared type variables across positions (and so cannot
    /// be expressed via the generic `Hole → fresh_var` conversion); `None`
    /// for builtins whose pre-stamped `expr.ty` is already monomorphic
    /// (or polymorphic only in independent vars).
    pub(super) fn builtin(&self, solver: &mut Solver, b: Builtin) -> Option<Cow<'_, PolyScheme>> {
        let stored = match b {
            Builtin::Box => &self.box_intro,
            Builtin::CollectionContains => &self.collection_contains,
            Builtin::MapDomain => &self.map_domain,
            Builtin::Uncurry(n) => return Some(Cow::Owned(uncurry_scheme(solver, n))),
            Builtin::FinalOrDefault => &self.final_or_default,
            Builtin::CtorIs(ctor) => {
                return ctor_observer_scheme(solver, &ctor, false).map(Cow::Owned);
            }
            Builtin::CtorPayload(ctor) => {
                return ctor_observer_scheme(solver, &ctor, true).map(Cow::Owned);
            }
            Builtin::GetPrevSeq => &self.get_prev_seq,
            Builtin::GetPrevTxn => &self.get_prev_txn,
            Builtin::AwaitFinal => &self.await_final,
            Builtin::History => &self.history,
            Builtin::EditHistory(_, option) => {
                let clock = fresh_var(solver, BODY_LEVEL);
                let key = fresh_var(solver, BODY_LEVEL);
                let value = fresh_var(solver, BODY_LEVEL);
                let map = Type::map_of(key.clone(), value.clone());
                let input = Type::mutable(clock.clone(), map);
                let edits = Type::map_of(key, Type::option_of(&option, value));
                let row = Type::tuple(vec![clock.clone(), edits]);
                return Some(Cow::Owned(PolyScheme::poly(
                    SCHEME_LEVEL,
                    Type::fun(input, Type::map_of(clock, row)),
                )));
            }
            _ => return None,
        };
        Some(Cow::Borrowed(stored))
    }
}

/// An instantiated `uncurry(𝑛)` with its result's value read through the flattened tuple:
/// `((𝑘₁ : 𝛼₁) ⤇ (… ⤇ 𝜈)) ⇒ ((𝑝 : (𝑘₁ : 𝛼₁) × …) ⤇ 𝜈[𝑘ᵢ ↦ 𝑝.𝑖])`, each `𝑝.𝑖` typed as its
/// component opened at the projections before it. The substitution suspends on `𝜈`, so a value
/// that reads no key is `𝜈` once it resolves.
pub(super) fn uncurried_value_at_its_tuple(
    solver: &mut Solver,
    instantiated: Type,
    at: crate::ccl::provenance::NodeId,
) -> Type {
    // The projections are machinery of the `uncurry` node the type is read for.
    let _g = crate::ccl::provenance::enter(
        at,
        "infer.uncurry_tuple_read",
        crate::ccl::provenance::Nature::Machinery,
    );
    let Type::Fun {
        binder,
        fun_kind,
        domain: argument,
        codomain,
        capabilities,
    } = instantiated
    else {
        unreachable!("uncurry's scheme is a function")
    };
    let Type::Fun {
        fun_kind: result_kind,
        domain: tuple,
        codomain: value,
        ..
    } = *codomain
    else {
        unreachable!("uncurry's scheme returns a collection")
    };
    let Type::DepTuple(components) = tuple.as_ref() else {
        unreachable!("uncurry's scheme is keyed by a dependent tuple")
    };
    let p = crate::ccl::Name::fresh("__uncurry_p");
    let project = |j: usize, ty: &Type| {
        crate::ccl::TypedExpr::apply(
            crate::ccl::TypedExpr::var(&p).with_ty((*tuple).clone()),
            crate::ccl::TypedExpr::proj_index(j).with_ty(Type::fun((*tuple).clone(), ty.clone())),
        )
        .with_ty(ty.clone())
    };
    // During inference a component reads the ones before it by name, so each is read at the
    // projections before it by discharging those names, outermost first.
    let mut env: std::collections::HashMap<crate::ccl::Name, crate::ccl::TypedExpr> =
        std::collections::HashMap::new();
    for (i, (k, component)) in components.iter().enumerate() {
        let at_earlier = crate::ccl::subst::Subst::discharging(&env, crate::ccl::Ids::Fresh)
            .apply_type_in(solver, component);
        if let Some(k) = k {
            env.insert(k.clone(), project(i, &at_earlier));
        }
    }
    let read = crate::ccl::subst::Subst::discharging(&env, crate::ccl::Ids::Fresh)
        .apply_type_in(solver, &value);
    Type::Fun {
        binder,
        fun_kind,
        domain: argument,
        codomain: Box::new(Type::Fun {
            binder: crate::ccl::FunBinder::Whole(p),
            fun_kind: result_kind,
            domain: tuple,
            codomain: Box::new(read),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }),
        capabilities,
    }
}

/// `∀𝛼₁ … 𝛼ₙ 𝜈. ((𝑘₁ : 𝛼₁) ⤇ (… ⤇ ((𝑘ₙ : 𝛼ₙ) ⤇ 𝜈))) ⇒ (((𝑘₁ : 𝛼₁) × … × 𝛼ₙ) ⤇ 𝜈)` —
/// [`Builtin::Uncurry`] at arity `n`, one scheme per arity, built where it is used.
///
/// **A level's keys may read the keys outside it**, so `𝛼ᵢ` stands under `𝑘₁ … 𝑘ᵢ₋₁`, and the
/// flattened domain is the dependent tuple whose component `𝑖` stands under the same binders:
/// a nest whose inner domains differ per outer key is read as one collection
/// (`src/ccl/design/type-inference.md`, "4.8 Dependent tuples"). The tuple is built as a
/// `DepTuple` whether or not a component reads an earlier one, since a variable reads nothing
/// yet; compaction collapses it to a plain tuple where none does. `𝜈` stands under every
/// binder, since a value may read the keys it stands at (a flattened nest whose values are
/// collections over the inner keys). A function over a dependent tuple binds the tuple and not
/// its components' names, so the result reads `𝜈` through the tuple's projections, which emission
/// puts in at each use ([`uncurried_value_at_its_tuple`]).
/// `∀𝑃…. N(𝑃…) ⇒ Bool` for [`Builtin::CtorIs`], or `∀𝑃…. N(𝑃…) ⇒ 𝑃ᶜ` for
/// [`Builtin::CtorPayload`], `𝑃ᶜ` the payload the constructor takes. `None` for a declaration
/// with a family parameter, whose argument is no variable: such a node keeps its stamped type.
fn ctor_observer_scheme(
    solver: &mut Solver,
    ctor: &crate::ccl::CtorRef,
    payload: bool,
) -> Option<PolyScheme> {
    if ctor.decl.has_family_params() {
        return None;
    }
    let args: Vec<Type> = ctor
        .decl
        .params()
        .iter()
        .map(|_| fresh_var(solver, BODY_LEVEL))
        .collect();
    let result = if payload {
        ctor.payload_at(solver, &args)
    } else {
        prim(BaseType::Bool)
    };
    Some(PolyScheme::poly(
        SCHEME_LEVEL,
        fun(Type::Nominal(std::rc::Rc::clone(&ctor.decl), args), result),
    ))
}

fn uncurry_scheme(solver: &mut Solver, n: usize) -> PolyScheme {
    assert!(
        n >= 2,
        "uncurry flattens at least two collection levels, got {n}"
    );
    let names: Vec<crate::ccl::Name> = (0..n)
        .map(|i| crate::ccl::Name::from(format!("__uncurry_k{i}").as_str()))
        .collect();
    let mut telescope = crate::ccl::infer_var::Telescope::empty();
    let mut keys = Vec::with_capacity(n);
    for name in &names {
        keys.push(Type::Infer(crate::ccl::InferVar::fresh_in(
            solver, BODY_LEVEL, &telescope,
        )));
        telescope = telescope.extended(name.clone());
    }
    let value = Type::Infer(crate::ccl::InferVar::fresh_in(
        solver, BODY_LEVEL, &telescope,
    ));
    let nested = names
        .iter()
        .zip(&keys)
        .rev()
        .fold(value.clone(), |inner, (name, key)| Type::Fun {
            binder: crate::ccl::FunBinder::Whole(name.clone()),
            fun_kind: crate::ccl::FunKind::Data(None),
            domain: Box::new(key.clone()),
            codomain: Box::new(inner),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        });
    let components = names.into_iter().map(Some).zip(keys).collect();
    PolyScheme::poly(
        SCHEME_LEVEL,
        fun(nested, Type::data_fun(Type::DepTuple(components), value)),
    )
}

#[cfg(test)]
mod tests {
    use super::super::test_helpers::*;
    use super::OperatorSchemes;
    use crate::ccl::Occurrence;
    use crate::ccl::RecordEntry;
    use crate::ccl::infer::solver::Solver;
    use crate::ccl::{
        AggregateKind, BindingTransparency, Builtin, Type, TypedBinding, TypedExpr, TypedExprNode,
    };

    /// `GetPrevTxn`'s scheme instantiates to
    /// `((ι ⇒ {time: Txn, write: ν}), Txn, ν) ⇒ ν`: the history domain `ι` is a
    /// fresh variable (the writer's iteration domain — *not* `Txn`), while the
    /// `time` field and the search position are the concrete commit-time `Txn`,
    /// and the carried write value / default / result share one variable `ν`.
    #[test]
    fn get_prev_txn_scheme_shape() {
        let solver = &mut Solver::new();
        let schemes = OperatorSchemes::new(solver);
        let scheme = schemes
            .builtin(solver, Builtin::GetPrevTxn)
            .expect("GetPrevTxn has a scheme");
        let inst = scheme.instantiate(solver, 0);

        let Type::Fun {
            domain, codomain, ..
        } = &inst
        else {
            panic!("expected a function type, got {inst}");
        };
        let Type::Tuple(args) = domain.as_ref() else {
            panic!("expected a tupled argument, got {domain}");
        };
        assert_eq!(args.len(), 3, "history, time, default");

        // arg 0: Txn ⇒ {time: Txn, write: ν}
        let Type::Fun {
            domain: hist_dom,
            codomain: rec,
            ..
        } = &args[0]
        else {
            panic!("history must be a function, got {}", args[0]);
        };
        // The history domain is the writer's iteration domain — a fresh
        // quantified variable, distinct from the write value `ν` — not `Txn`.
        assert!(
            matches!(**hist_dom, Type::Infer(_)),
            "history domain is a fresh variable ι, got {hist_dom}"
        );
        assert_ne!(
            **hist_dom,
            Type::default_txn_for_tests(),
            "history domain is ι (iteration domain), not Txn"
        );
        let Type::Record(fields) = rec.as_ref() else {
            panic!("history codomain must be a record, got {rec}");
        };
        assert_eq!(fields[0].0, "time".into());
        assert_eq!(
            fields[0].1, args[1],
            "time and search share the commit domain"
        );
        assert_eq!(fields[1].0, "write".into());

        // The write field, default (arg 2), and result share ν, distinct from ι.
        assert!(
            matches!(args[1], Type::Infer(_)),
            "commit domain is quantified"
        );
        assert_eq!(fields[1].1, args[2], "write field and default share ν");
        assert_eq!(**codomain, args[2], "result and default share ν");
        assert_ne!(
            **hist_dom, args[2],
            "history domain ι is distinct from the write value ν"
        );
    }

    /// `max` is defined at eval only for orderable bases (see identity and merge in
    /// `ccl/aggregate.rs`), and its scheme `∀α γ. (α ⤇ γ) ⇒ γ` cannot say so: `γ` is
    /// the codomain it *returns*, so nothing about it is constrained.
    ///
    /// `Orderable(γ, γ)` says it — a **pure requirement**, associating nothing, since
    /// the scheme already supplies the result type. A codomain the program never
    /// determines is still accepted here, as an unresolved variable rather than a
    /// missing instance; that is the ordinary limit of narrowing, not a gap
    /// specific to `max`.
    ///
    /// Closes `type-checker-traits-comparability` (P3) in the project vault.
    #[test]
    fn max_over_a_non_orderable_codomain_is_rejected() {
        // Aggregate { input: λx → (a=1, b=2), kind: Max }. The input stands in for a
        // data collection of records (what `max` really consumes), so it carries
        // the `data_fun` provenance stamp lowering puts on a collection — without
        // it, the bare lambda is a `Compute` function and `max`'s `Data` demand
        // rejects it on *kind* before the codomain orderability under test.
        let lam = TypedExpr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "x".into(),
                ty: Type::Hole,
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(TypedExpr::new(TypedExprNode::Record(vec![
                RecordEntry::new("a", Occurrence::mint(), lit_int(1)),
                RecordEntry::new("b", Occurrence::mint(), lit_int(2)),
            ]))),
        })
        .with_user_annotation(Type::data_fun(Type::Hole, Type::Hole));
        let mut e = TypedExpr::aggregate(lam, AggregateKind::Max);
        let errs = run_inference(&mut e).expect_err("a record codomain is not orderable");
        assert!(
            errs.iter().any(|e| matches!(
                e,
                crate::ccl::infer::InferError::NoTraitInstance { trait_, .. }
                    if trait_ == "Orderable"
            )),
            "expected NoTraitInstance for Orderable, got {errs:?}"
        );
    }
}
