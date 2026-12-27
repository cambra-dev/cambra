//! Feed channelization — the feed-routing step of the unified phase.
//!
//! Eliminates `Defer`/`Feed`/`Define`/`ExprStmt` nodes by assembling each
//! `defer` channel from its `<<` / `<<=` contributions and binding each channel
//! as a **`Feed`-kind `LetRec` group** of its own at its first reader, the model's
//! "feeds are the letrec's outputs". The letrec causality rule rejects a reference
//! *cycle* among channels (channels carry no guard, so a cycle has no well-founded
//! solution), so the channels a cross-channel reference (`x <<= y`) relates bind in
//! dependency order. Recognition later flattens each group to a `let`.
//!
//! Runs **immediately after [`crate::ccl::mut_elim::run`]** in
//! [`crate::ccl::context::compile_program`], on a typed, inlined tree — but
//! *before* `lambda_elim` and `planning::plan_loops` (recognition consumes
//! the point-free normal form post-elim, so both mutable-variable and channel letrec
//! groups travel through this step and elimination intact). The phase has
//! already hoisted every in-loop feed out of its recurrence as a loop over the tap it
//! rode, `for x in tap: defer << x` ([`crate::ccl::mut_elim::hoist_feeds`]), so
//! channelization is **origin-agnostic**: it never distinguishes a feed of a loop with
//! accumulators from a feed of a loop with none, or from a scalar feed.
//!
//! Inference checks defer constructs on the user-shaped tree; channelization
//! validates the channel shapes it consumes. For the history constraint rules,
//! see `design/type-inference.md`, "Feed places as invariant histories".
//!
//! **Type-preserving by construction.** Every channel node this module builds is
//! stamped with its concrete type from its children (mirroring how
//! [`crate::ccl::mut_elim`] emits a well-typed `LetRec`). The one residue
//! that construction cannot know up front — the channel *domains* — is named
//! rigidly at inference ([`Type::ChanDom`], minted per `let d = Defer`), so a
//! defer read and every node that consumes one (`d ++ d`, `sum(d)`, the trailing
//! spine) types *concretely* against the rigid name, with no `Infer` residue.
//! Closing the tree is then the pure whole-tree substitution
//! [`erase_chan_domains`] — map each `ChanDom(d)` to its assembled channel's
//! concrete domain and erase each `Feed`-kind history to its bare `Fun` — the
//! exact feed-side analog of `mut_elim::erase_mut`. There is no re-typing
//! pass; the strict post-channelization `typecheck` in `compile_program`
//! backstops the invariant.
//!
//! After this step, no [`TypedExprNode::Defer`], [`TypedExprNode::Feed`],
//! [`TypedExprNode::Define`], or [`TypedExprNode::ExprStmt`] nodes — and no
//! `Feed`/`Hole`/`Infer` types — remain in the tree; every downstream pass treats
//! those variants as `unreachable!`.
//!
//! A feed under nested loops is keyed by the tuple of the loops' positions
//! (`docs/chl-spec.md`, "8.4 Deferred collections";
//! [`crate::ccl::feed_nest`]). How many levels are positions is the number of loops the walk
//! crossed to reach the feed ([`Contribution`]), never read off a type. Each
//! contribution is recorded as the product of the feed it came from (`channelize.feed`), and
//! one fed in a loop's step blames the loop as well.
//!
//! The feeds in a loop's step contribute over the loop's source ([`step_contributions`]).
//! The writer walk reads the step ([`crate::ccl::mut_elim::step_feeds`]) and gives each feed
//! the path it fires on through the step's conditionals, `if`/`elif` chains and `match`es. A
//! feed on a path restricts the source to the positions where the path holds. Feeds that share
//! a binding of the step read their slots of the step's shared value, which binds it once
//! (`src/ccl/design/mutability.md`, "A loop step's shared value"). Each pass takes
//! the feeds of one deferred collection and erases only those from the step
//! ([`erase_feeds`]), so two defers fed from complementary arms are two channels over one
//! conditional. A `Case` outside every loop of the defer's scope stands at the top position, `()`
//! (`src/ccl/design/mutability.md`, "The top position"), and its feeds are the step's of a loop
//! over that position ([`top_position_contributions`]).
//!
//! # Vocabulary
//!
//! Throughout this module, a **channel** is the expression that
//! resolves a deferred binding: the value its letrec group
//! binds to `d_i`.  For a single `<<` feed the channel is
//! that feed's value, lifted to `Fun(Unit, T)` at top level whatever `T`
//! is; for multiple feeds it is their `++`-union; for feeds
//! inside an iteration scope it is the companion `Apply`/`Compose`/
//! `Loop` that mirrors the iteration shape and yields the feed value
//! instead of `Unit`.
//!
//! # Transformation (cluster algorithm)
//!
//! For a cluster of consecutive `let d_i = Defer in …` bindings,
//! `channelize_expr` performs three steps:
//!
//! 1. **Feed extraction.**  Walk the cluster body and collect every
//!    `Feed(d_i, V)` / `Define(d_i, V)` plus the iteration context
//!    they sit in (Compose/Apply/Loop/Case), producing a channel
//!    expression for each `d_i`.
//! 2. **Channel assembly.**  Combine multiple feeds per defer via
//!    `++` ([`TypedExprNode::Copair`]); lift scalar feeds
//!    to `Fun(Unit, T)`; emit refined-source channels for filter-feed
//!    Case shapes.
//! 3. **Letrec emission.**  [`check_letrec_causal`] rejects a reference
//!    cycle among the cluster's channels. Each channel then binds as a
//!    `Feed`-kind `LetRec` group of its own, above the first expression
//!    that reads it ([`bind_cluster_at_scope`]). The channels are placed
//!    readers first ([`readers_first`]), so a channel binds above every
//!    channel that reads it. The cluster's channels share no binding point:
//!    one channel may read a binding that stands below another's first reader.
//!    A channel that reads a recurrence group at or below its first reader
//!    binds below that group instead, and the spine bindings between them move
//!    with it rather than being copied ([`recurrence_placement`]). Where the
//!    group reads the channel back, the channel joins the group.
//!
//! There is deliberately no α-renaming step: uniquification runs before
//! channelization, so a channel's captured free variable can never be shadowed
//! by a `Let` on the wrap-to-feed spine (a body binder and a captured outer
//! variable never share a `uid`). [`assert_no_shadowed_captures`] enforces this
//! in debug builds.
//!
//! ## Cross-cluster sequencing
//!
//! Defers separated by intervening non-`Defer` lets (`let d_1 = D in
//! let z = E in let d_2 = D in …`) form *separate* clusters.  Each
//! is processed innermost-first.  When [`bind_cluster_at_scope`] places
//! an outer cluster's channel in the post-inner-processing chain and finds
//! a `Let` whose `bound_expr` references it, the channel is bound at that
//! `Let`'s position rather than at the body's terminal, so a defer
//! is always bound before any expression that mentions it.
//!
//! # Where to read more
//!
//! `src/ccl/design/mutability.md` ("Compilation pipeline") is the design
//! of record for this step and where it sits in the unified phase. The
//! function-level docs in this file explain individual moving parts (the cluster
//! channelization algorithm, per-shape extraction paths, defer-returning lift,
//! alias inlining, error modes); this module comment is the entry point.

use crate::ccl::Occurrence;
use crate::ccl::RecordEntry;
use std::collections::{HashMap, HashSet};
use std::fmt;

use std::rc::Rc;

use crate::ccl::Duplicate;
use crate::ccl::ccl_utils::{
    PredMemo, make_cast, walk_refined_predicates, walk_refined_predicates_mut,
};
use crate::ccl::feed_nest::{FeedValue, LoopFeed, index_chain, key_by_positions};
use crate::ccl::subst::Subst;
use crate::ccl::{
    BaseType, BindingTransparency, Branch, Expr, FieldKey, FunKind, HistoryKind, Lit, Name,
    PredicateId, Refinement, Type, TypedBinding, TypedExpr, TypedExprNode,
    ccl_utils::{typed_compose, unit_expr},
    letrec::check_letrec_causal,
    provenance::{self, Located, NodeId},
};

/// A **channel type**, which this pass is the one that erases: a nominal channel
/// domain, or the `Feed` history the defer elimination dissolves.
fn is_channel_type(ty: &Type) -> bool {
    matches!(
        ty,
        Type::ChanDom(..)
            | Type::History {
                history_kind: HistoryKind::Append,
                ..
            }
    )
}

/// A type node that must not survive channelization: a channel type, or a `Hole` /
/// undetermined type stamped on a node this pass constructed or invalidated.
#[cfg(debug_assertions)]
fn is_type_residue(ty: &Type) -> bool {
    ty.is_unresolved() || is_channel_type(ty)
}

/// `true` when `ty` carries channelization-erasable residue anywhere in it.
///
/// [`slot_holds_type`] is the read-only mirror of [`erase_chan_domains_in_slot`], so the
/// checker reaches exactly what the eraser is answerable for: type structure and the
/// refinement predicates hanging off it.
///
/// Debug-only: its sole consumer is the `assert_no_type_residue` invariant
/// walk (the strict `typecheck` wall is the release-visible enforcement).
#[cfg(debug_assertions)]
fn has_type_residue(ty: &Type) -> bool {
    slot_holds_type(ty, &is_type_residue, &mut HashSet::new())
}

/// Errors that can arise while channelizing `Defer`/`Feed`/`Define` nodes.
#[derive(Debug, PartialEq)]
pub enum DeferError {
    /// A deferred binding had no corresponding `Feed` or `Define` in its scope, and the program
    /// must define it ([`run_requiring`]).
    NoFeedOrDefine(Name),
    /// A deferred binding with no `Feed` or `Define` whose element type inference left
    /// undetermined: its empty collection has no type.
    UndeterminedElement(Name),
    /// A deferred binding had more than one `Define` in its scope.
    MultipleDefinitions(Name),
    /// Both `Feed` and `Define` were found for the same deferred binding.
    FeedsAndDefinesMixed(Name),
    /// A `Define` appeared inside a context where it is not allowed
    /// (e.g. inside a Loop body, Compose element, or Case branch).
    NestedDefinition(Name),
    /// A `Feed` references a feed place that was never bound by a
    /// surrounding `let d = Defer`.
    UnboundDeferPlace(Name),
    /// A cluster of defers has channels that reference each other
    /// cyclically (e.g. `x ≪= y; y ≪= x`). Channels are `Feed`-kind letrec
    /// bindings and carry no `get_prev_*` guard, so a cycle has no
    /// well-founded solution — rejected by the letrec causality rule
    /// ([`crate::ccl::letrec::check_letrec_causal`]), the same law that
    /// governs overwrite recursion. The payload names one of the defers on the
    /// cycle.
    MutuallyRecursiveCycle(Name),
    /// A feed or define whose declaration no deferred binding's cluster reached.
    /// Compiler parameter transport retains references until inlining resolves them;
    /// source data structures store collection reads (`docs/chl-spec.md`,
    /// "A deferred collection inside a data structure"). The payload names the target.
    UnreachedFeedPlace(Name),
    /// A feed under a condition on a value a recursive group computes, whose value's type reads
    /// the iteration it is fed in: the gate's projection has no type for it
    /// ([`crate::ccl::ccl_utils::gate_values`]). The payload names the defer.
    GatedValueReadsItsIteration(Name),
    /// A channel on a cycle through two recurrence groups: binding it would merge them into
    /// one group, which the compiler does not do ([`recurrence_placement`]). A gap, not a
    /// refusal of the program. The payload names the defer.
    CycleThroughTwoRecurrences(Name),
    /// A channel computed from a loop's recurrence that the loop reads. Binding it would add
    /// the channel to the loop's group, which holds the loop's one writer
    /// ([`recurrence_placement`]). A gap, not a refusal of the program: where the values fed do
    /// not depend on what the loop reads, the program has no cycle. The payload names the
    /// defer.
    CycleThroughAnInductionLoop(Name),
}

impl fmt::Display for DeferError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let subject = format!("deferred binding '{}'", self.defer().base());
        write!(f, "{}", self.message(&subject))
    }
}

impl DeferError {
    /// The deferred binding the error is about.
    pub fn defer(&self) -> &Name {
        match self {
            DeferError::NoFeedOrDefine(name)
            | DeferError::UndeterminedElement(name)
            | DeferError::MultipleDefinitions(name)
            | DeferError::FeedsAndDefinesMixed(name)
            | DeferError::NestedDefinition(name)
            | DeferError::UnboundDeferPlace(name)
            | DeferError::MutuallyRecursiveCycle(name)
            | DeferError::UnreachedFeedPlace(name)
            | DeferError::GatedValueReadsItsIteration(name)
            | DeferError::CycleThroughTwoRecurrences(name)
            | DeferError::CycleThroughAnInductionLoop(name) => name,
        }
    }

    /// The error's message, naming the deferred binding as `subject`,
    /// `deferred binding 'out'`.
    pub fn message(&self, subject: &str) -> String {
        match self {
            DeferError::NoFeedOrDefine(_) => format!("{subject} has no feed or define"),
            DeferError::UndeterminedElement(_) => format!(
                "nothing feeds {subject}, so nothing determines its element type; write the \
                 type in its declaration, as in `Feed(Int)`"
            ),
            DeferError::MultipleDefinitions(_) => format!("{subject} has multiple definitions"),
            DeferError::FeedsAndDefinesMixed(_) => {
                format!("{subject} has both feeds and a define")
            }
            DeferError::NestedDefinition(_) => "<<= must occur as a top-level statement".into(),
            DeferError::UnboundDeferPlace(name) => format!(
                "feed/define references unbound feed place '{}'",
                name.base()
            ),
            DeferError::MutuallyRecursiveCycle(_) => {
                format!("deferred bindings form a mutually recursive cycle through {subject}")
            }
            DeferError::UnreachedFeedPlace(_) => "internal compiler error: this feeds a place \
                 that inlining did not resolve to its declaration, so what it is fed would be \
                 lost"
                .into(),
            DeferError::GatedValueReadsItsIteration(_) => "a feed whose value's type depends \
                 on the iteration it is fed in, under a condition on a value the loop computes, \
                 is not compiled yet"
                .into(),
            DeferError::CycleThroughTwoRecurrences(_) => format!(
                "internal compiler error: {subject} is on a cycle through two recursive groups, \
                 which the compiler does not merge yet"
            ),
            DeferError::CycleThroughAnInductionLoop(_) => format!(
                "internal compiler error: {subject} is computed from a loop that reads it, which \
                 the compiler does not compile yet"
            ),
        }
    }
}

/// A loop's step, `body` in the loop `prefix ≫ (λ param → body)`, the node `loop_id`.
/// `position` names the loop's position where the loop is indexed by it. A `Case` outside every
/// loop is the step of the top position ([`crate::ccl::mut_elim::top_position`];
/// `src/ccl/design/mutability.md`, "The top position"), which no loop node iterates, and has no
/// `loop_id`.
struct Step<'a> {
    body: Expr,
    param: &'a TypedBinding,
    prefix: &'a [Expr],
    position: Option<&'a Name>,
    loop_id: Option<NodeId>,
}

/// Each feed of the deferred collection that the loop's step makes: a contribution of its own
/// over the loop's source, in written order. Returns the step less those feeds, each replaced by
/// `unit`.
///
/// The writer walk reads the step ([`crate::ccl::mut_elim::step_feeds`]), as it reads a
/// recurrence's: it gives each feed the path it fires on through the conditionals around it, the
/// fed value, and the number of loops inside the step around it. A feed on every path maps the
/// source through its value. A feed on a path restricts the source to the positions where the
/// path holds ([`restricted_contribution`]). Feeds that share a binding of the step read their
/// slots of the step's shared value instead, one more contribution over the source, which
/// [`share_out`] binds around the channel ([`slot_contribution`]). The loop is
/// one more level of the contribution's keys either way, and a conditional adds none
/// (`docs/chl-spec.md`, "8.4 Deferred collections").
///
/// Each contribution is the product of its feed, and blames the loop: the loop iterates, and
/// what it iterates for is its feeds, so the loop answers for their products without having
/// produced them.
///
/// The top position ([`crate::ccl::mut_elim::is_top_position`]; `src/ccl/design/mutability.md`,
/// "The top position") is a scope's one position, and no source: a feed there on a path is one
/// row at `param`, `λ param : {Unit | 𝑝} → 𝑣`, as a feed outside every conditional is
/// ([`FeedValue::one_row`]). A feed under a loop in the step is keyed by that loop's positions
/// alone ([`crate::ccl::mut_elim::keyed_by_loops`]).
fn step_contributions(
    Step {
        body: step,
        param,
        prefix,
        position,
        loop_id,
    }: Step<'_>,
    cx: &Extract<'_>,
    feeds: &mut Vec<Contribution>,
) -> Result<Expr, Located<DeferError>> {
    let defer_name = cx.defer_name;
    if let Some(define) = define_of(&step, defer_name) {
        return Err(Located::new(
            DeferError::NestedDefinition(defer_name.clone()),
            define,
        ));
    }
    // The walk takes the step apart, so the residual is a copy of the step, and the
    // contributions keep the step's own nodes: a refusal of a fed value points at what the
    // program wrote.
    let fed = count_feeds(&step, defer_name);
    let (residual, crate::ccl::mut_elim::StepFeeds { own, shared }) = {
        let _g = provenance::enter(
            step.node_id(),
            "channelize.feed",
            provenance::Nature::Expansion,
        );
        let residual = erase_feeds(step.duplicate(), defer_name);
        (residual, crate::ccl::mut_elim::step_feeds(step, defer_name))
    };
    assert_eq!(
        own.len() + shared.as_ref().map_or(0, |s| s.slots.len()),
        fed,
        "the walk of a loop's step reaches each feed of `{defer_name}` that erasing them removes"
    );
    let source = if prefix.len() == 1 {
        prefix[0].duplicate()
    } else {
        typed_compose(prefix.iter().map(Duplicate::duplicate).collect())
    };
    if let Some(crate::ccl::mut_elim::SharedFeeds { value, slots }) = shared {
        // The step's value at each position, mapped over the source as a feed on every path
        // is: one level, the loop's.
        let feed = slots[0].site.effect();
        let g = slots[0]
            .site
            .enter("channelize.feed", provenance::Nature::Expansion);
        if let Some(loop_id) = loop_id {
            g.blame(&[loop_id]);
        }
        let value = value
            .lambda(param, None)
            .after(prefix.iter().map(Duplicate::duplicate).collect());
        drop(g);
        let binding = crate::ccl::mut_elim::binding(Name::fresh("__step"), value.value.ty.clone());
        let read = FeedValue::new(
            Expr::var(&binding.name).with_ty(binding.ty.clone()),
            value.row.clone(),
        );
        feeds.push(Contribution {
            value,
            levels: 1,
            feed,
            role: Role::Shared(Box::new(binding)),
        });
        for (index, slot) in slots.into_iter().enumerate() {
            let feed = slot.site.effect();
            let g = slot
                .site
                .enter("channelize.feed", provenance::Nature::Expansion);
            if let Some(loop_id) = loop_id {
                g.blame(&[loop_id]);
            }
            let value = slot_contribution(&read, index, &slot, &source, param, position, cx, feed)?;
            // A slot's loops iterate the collections the step's value holds, so each level
            // reads the one around it. Below the top position the cluster indexes such levels
            // ([`crate::ccl::feed_nest::key_by_positions`]). The top position's level is dropped
            // here, which leaves the cluster no level to read them from.
            let value = match prefix {
                [only] if slot.levels > 0 && crate::ccl::mut_elim::is_top_position(only) => {
                    value.indexed(slot.levels + 1)
                }
                _ => value,
            };
            let (value, levels) =
                crate::ccl::mut_elim::keyed_by_loops(value, slot.levels + 1, prefix);
            feeds.push(Contribution {
                value,
                levels,
                feed,
                role: Role::Fed(slot.fed_at),
            });
        }
    }
    for f in own {
        let feed = f.site.effect();
        let g = f
            .site
            .enter("channelize.feed", provenance::Nature::Expansion);
        if let Some(loop_id) = loop_id {
            g.blame(&[loop_id]);
        }
        let value = if matches!(f.fire.node, TypedExprNode::Lit(Lit::Bool(true))) {
            // `Expr::lambda` stamps `Fun(param.ty, v.ty)`; the param carries the matched
            // lambda's own (concrete) type, so the companion value lambda is fully typed. The
            // compose type is `Fun(prefix-domain, v.ty)`; a prefix that is itself a defer read
            // carries its place's rigid `ChanDom` domain, closed by the final
            // `erase_chan_domains` substitution.
            f.value
                .lambda(param, None)
                .after(prefix.iter().map(Duplicate::duplicate).collect())
        } else {
            restricted_contribution(&source, param, position, f.fire, f.value, cx, feed)?
        };
        // The loop keys the feed by its positions: one more level.
        let (value, levels) = crate::ccl::mut_elim::keyed_by_loops(value, f.levels + 1, prefix);
        feeds.push(Contribution {
            value,
            levels,
            feed,
            role: Role::Fed(f.fed_at),
        });
    }
    Ok(residual)
}

/// The feeds of the defer that `case` makes, a `Case` outside every loop of the defer's scope:
/// the step of a loop over the top position, `()` (`src/ccl/design/mutability.md`, "The top
/// position"). Returns `case` less those feeds.
///
/// A `Case` whose value the program reads (`r = match m: …`) is walked as that value's binding,
/// which the writer walk merges as it merges a bound `Case` in a loop body, and its arms' values
/// stay in the `Case`.
fn top_position_contributions(
    case: Expr,
    cx: &Extract<'_>,
    feeds: &mut Vec<Contribution>,
) -> Result<Expr, Located<DeferError>> {
    let top = crate::ccl::mut_elim::top_position();
    let param = crate::ccl::mut_elim::binding(Name::fresh("__top"), Type::Base(BaseType::Unit));
    let has_value = !matches!(case.ty, Type::Base(BaseType::Unit));
    let body = if has_value {
        let value = crate::ccl::mut_elim::binding(Name::fresh("__value"), case.ty.clone());
        Expr::let_in(value, case, unit_expr())
    } else {
        case
    };
    let step = Step {
        body,
        param: &param,
        prefix: std::slice::from_ref(&top),
        position: None,
        loop_id: None,
    };
    let residual = step_contributions(step, cx, feeds)?;
    if !has_value {
        return Ok(residual);
    }
    let TypedExprNode::Let { bound_expr, .. } = residual.node else {
        unreachable!("erasing feeds keeps the binding of the `Case`'s value")
    };
    Ok(*bound_expr)
}

/// The contribution of a feed of `value` at the positions of the loop
/// `source ≫ (λ param → …)` where `condition` holds: the source restricted to those positions,
/// mapped through the value.
///
/// The restriction is a refinement of the source's domain, the element predicate
/// `__elem ▷ source ▷ (λ param → condition)`, the form a filtered comprehension builds
/// (`crate::ccl::comprehension`), so planning restricts the iteration to the positions that pass.
/// The predicate reads the domain element `__elem`: planning's `compile_refinement_predicates`
/// η-expands `λ 𝑒 → pred[__elem ↦ 𝑒]` and lambda-eliminates it, so a predicate constant in `𝑒`
/// collapses to `const(_)` and drops the per-element test. It is typed here, since a
/// `Refinement` predicate is immutable and no later pass re-derives it.
///
/// A condition the channel's type cannot state gates the values instead
/// ([`gated_contribution`]): one reading a value bound after the deferred collection is declared,
/// one holding the recurrence of a loop in the step, or one computing an aggregate where the fed
/// type reads no iteration binding.
///
/// Every feed restricts its own copy of the source, so `𝑁` feeds under one conditional compile
/// to `𝑁` restricted scans of the same source and `𝑁` evaluations of the condition. The
/// restrictions of feeds in different branches are disjoint by first match, so there is no one
/// domain their channels could share a scan over.
///
/// At the top position ([`crate::ccl::mut_elim::is_top_position`]) the restriction refines
/// `param`'s own type, and the contribution is one row at `param`.
fn restricted_contribution(
    source: &Expr,
    param: &TypedBinding,
    position: Option<&Name>,
    condition: Expr,
    value: FeedValue,
    cx: &Extract<'_>,
    feed: NodeId,
) -> Result<FeedValue, Located<DeferError>> {
    let top = crate::ccl::mut_elim::is_top_position(source);
    let reads_iteration = crate::ccl::subst::type_free_vars(&value.row).contains(&param.name);
    let Some(refinement) =
        domain_restriction(source, param, position, &condition, reads_iteration, cx)
    else {
        // Value gating accepts a uniform payload type, independent of the step and its locals.
        if reads_iteration {
            return Err(Located::new(
                DeferError::GatedValueReadsItsIteration(cx.defer_name.clone()),
                feed,
            ));
        }
        return Ok(gated_contribution(
            (!top).then(|| source.duplicate()),
            param,
            condition,
            value,
        ));
    };
    if top {
        let row = TypedBinding {
            ty: crate::ccl::ccl_utils::refine_with_bare(param.ty.clone(), &refinement.predicate),
            ..param.duplicate()
        };
        // The top position is a collection, and so is the row at it.
        return Ok(value.lambda(&row, Some(&source.ty)));
    }
    let mut refined = source.duplicate();
    refine_source_domain(&mut refined, refinement);
    Ok(value.lambda(param, None).after(vec![refined]))
}

/// The refinement of the domain of the loop `source ≫ (λ param → …)` to the positions where
/// `condition` holds: the element predicate `__elem ▷ source ▷ (λ param → condition)`, which
/// [`restricted_contribution`] says more of. `None` where the channel's type cannot state the
/// condition, which `reads_iteration`, whether the fed row reads `param`, decides for a
/// condition computing an aggregate.
fn domain_restriction(
    source: &Expr,
    param: &TypedBinding,
    position: Option<&Name>,
    condition: &Expr,
    reads_iteration: bool,
    cx: &Extract<'_>,
) -> Option<Refinement> {
    let top = crate::ccl::mut_elim::is_top_position(source);
    let src_domain = if top {
        param.ty.clone()
    } else {
        source.ty.domain().unwrap_or(Type::Hole)
    };
    let elem = Expr::var(Name::elem()).with_ty(src_domain);
    let source_at_elem = if top {
        elem
    } else {
        // The item at the element: a family's item reads its key.
        let item_at_elem = match source.ty.peel_refinements() {
            Type::Fun {
                binder: crate::ccl::FunBinder::Whole(key),
                codomain,
                ..
            } => crate::ccl::subst::discharge_codomain(key, &elem, codomain),
            _ => source.ty.codomain().unwrap_or(Type::Hole),
        };
        Expr::apply(elem, source.duplicate()).with_ty(item_at_elem)
    };
    let mut pred_lambda = Expr::lambda(
        &param.name,
        param.occurrence.duplicate(),
        param.ty.clone(),
        condition.duplicate(),
    );
    // The predicate's element is the loop's position, which the element's type may read.
    if let Some(position) = position {
        pred_lambda = Subst::rename(position, Name::elem()).apply_expr(&pred_lambda);
    }
    let pred_on_source =
        Expr::apply(source_at_elem, pred_lambda).with_ty(Type::Base(BaseType::Bool));
    if reads_any(&pred_on_source, cx.recursive_values)
        || holds_recurrence(condition)
        || (!reads_iteration && has_aggregate(condition))
    {
        return None;
    }
    Some(Refinement::born(Rc::new(pred_on_source)))
}

/// Whether `e` feeds `defer_name` anywhere.
fn feeds_defer(e: &Expr, defer_name: &Name) -> bool {
    collect_feed_target_names(e).contains(defer_name)
}

/// The first `<<=` of `defer_name` in `e`.
fn define_of(e: &Expr, defer_name: &Name) -> Option<NodeId> {
    if matches!(&e.node, TypedExprNode::Define { name, .. } if name == defer_name) {
        return Some(e.node_id());
    }
    let mut found = None;
    e.walk_children(|child| {
        if found.is_none() {
            found = define_of(child, defer_name);
        }
    });
    found
}

/// How many feeds of `defer_name` `e` holds.
fn count_feeds(e: &Expr, defer_name: &Name) -> usize {
    let own =
        usize::from(matches!(&e.node, TypedExprNode::Feed { name, .. } if name == defer_name));
    let mut inner = 0;
    e.walk_children(|child| inner += count_feeds(child, defer_name));
    own + inner
}

/// `e` with each feed of `defer_name` replaced by `unit` at the feed's node, each node above
/// one doing what its children now do.
fn erase_feeds(mut e: Expr, defer_name: &Name) -> Expr {
    if matches!(&e.node, TypedExprNode::Feed { name, .. } if name == defer_name) {
        // A `Feed` types as `Unit` ([`crate::ccl::infer::emit`], the `Feed` rule), so `unit`
        // takes its place at its type.
        e.node = TypedExprNode::Lit(Lit::Unit);
        e.own_capabilities = crate::ccl::capabilities::Capabilities::none();
        return e.absorbing_children_capabilities();
    }
    e.map_children(|child| erase_feeds(child, defer_name));
    e.absorbing_children_capabilities()
}

/// The defer-returning lift's output.
struct DeferLift {
    /// `let y = Defer in …` — the two defer scopes merged into one.
    expr: Expr,
    /// The inner defer binder, which the lift renamed to the outer name.
    inner_name: Name,
    /// The channel domain of the inner place the lift replaced, when its type
    /// records one.
    inner_chan_dom: Option<(Name, crate::ccl::ChanLevel)>,
}

/// Whether `bound_expr` has the defer-returning lift's shape: any `ExprStmt`
/// prefix, then `let x = Defer in body_x` with `body_x` defer-returning.
///
/// [`lift_defer`] consumes its input, so the shape is decided here first. A
/// matcher that failed partway through would have to rebuild what it had already
/// taken apart, or work on a copy.
fn is_lift_shape(bound_expr: &Expr) -> bool {
    let mut current = bound_expr;
    while let TypedExprNode::ExprStmt { body, .. } = &current.node {
        current = body;
    }
    matches!(
        &current.node,
        TypedExprNode::Let { binding, bound_expr: inner_be, body }
            if matches!(inner_be.node, TypedExprNode::Defer)
                && is_defer_returning(body, &binding.name)
    )
}

/// Apply the defer-returning lift to a `Let` binding whose `bound_expr` has
/// passed [`is_lift_shape`].
///
/// Pattern: `let y = (let x = Defer in body_x) in body_y` where
/// `body_x` is *defer-returning* (ends in `Var(x)` after walking
/// through any `ExprStmt`/`Let` chains).
///
/// Rewrites to: `let y = Defer in body_x[x → y] with Var(y) replaced
/// by body_y`.  The rename `x → y` is done via [`channelize_rename`],
/// which also renames the target name of `Feed`/`Define` nodes, so
/// `Feed("x", …)` becomes `Feed("y", …)`.
///
/// Also handles an optional `ExprStmt` prefix on `bound_expr`: the
/// heads of any leading ExprStmts become a prefix that's prepended to
/// the lifted body, with stale Feed/Define target names renamed to `y`.
fn lift_defer(
    binding_name: &Name,
    binding_occurrence: Occurrence,
    bound_expr: Expr,
    body: &Expr,
) -> DeferLift {
    let mut prefix: Vec<Expr> = Vec::new();
    let mut current = bound_expr;
    loop {
        match current.node {
            TypedExprNode::ExprStmt {
                expr: head,
                body: tail,
            } => {
                prefix.push(*head);
                current = *tail;
            }
            // Put the node back on the expression the match moved it out of; the
            // spine ends here.
            node => {
                current.node = node;
                break;
            }
        }
    }
    let TypedExprNode::Let {
        binding: inner_binding,
        bound_expr: inner_be,
        body: inner_body,
    } = current.node
    else {
        unreachable!("`lift_defer` requires the `is_lift_shape` shape")
    };
    debug_assert!(
        matches!(inner_be.node, TypedExprNode::Defer)
            && is_defer_returning(&inner_body, &inner_binding.name),
        "`lift_defer` requires the spine to end in `let x = Defer in body_x` with a \
         defer-returning `body_x` — check `is_lift_shape` first"
    );
    // Read the inner place's channel domain off the binding this lift replaces:
    // the entry the caller records has to key on the domain name consumer types
    // carry, which for a specialization clone differs from the term binder name.
    let inner_chan_dom = channel_domain(&inner_binding.ty).or_else(|| channel_domain(&inner_be.ty));
    // Keep the inner defer's recorded place type (`feed(ChanDom(F) ⤇ V)`) — the
    // lifted binding must carry it so cluster discovery keys the channel by the
    // domain name consumer types reference, not by the term name. (`Hole` on an
    // untyped tree, harmlessly.)
    let (inner_name, inner_place_ty, inner_body_x) = (inner_binding.name, inner_be.ty, *inner_body);

    // `body_x[x → y]` — also renames Feed/Define targets named `x` to `y`.
    let inner_subst = channelize_rename(inner_body_x, &inner_name, binding_name);

    // Wrap `body_y` with the prefix (renaming stale feed targets to `y`).
    let mut new_outer_body = body.duplicate();
    for head in prefix.into_iter().rev() {
        let renamed_head = match head.node {
            TypedExprNode::Feed {
                name_occurrence,
                name: _,
                value,
                row,
                site: fed_at,
            } => TypedExpr {
                ty: head.ty,
                capabilities: crate::ccl::capabilities::of_feed(binding_name, &value.capabilities),
                own_capabilities: crate::ccl::capabilities::of_feed(
                    binding_name,
                    &crate::ccl::capabilities::Capabilities::none(),
                ),
                node: TypedExprNode::Feed {
                    name_occurrence,
                    name: binding_name.clone(),
                    value,
                    row,
                    site: fed_at,
                },
                user_annotation: None,
                // Preserve: the lifted prefix head is the same node with its
                // feed target renamed, so carry its id onto the rebuild.
                // TODO(preserve): hand-rolled preserve — fold into `Expr::preserve`.
                node_id: head.node_id,
                site: head.site,
            },
            TypedExprNode::Define {
                name_occurrence,
                name: _,
                value,
            } => TypedExpr {
                ty: head.ty,
                capabilities: crate::ccl::capabilities::of_feed(binding_name, &value.capabilities),
                own_capabilities: crate::ccl::capabilities::of_feed(
                    binding_name,
                    &crate::ccl::capabilities::Capabilities::none(),
                ),
                node: TypedExprNode::Define {
                    name_occurrence,
                    name: binding_name.clone(),
                    value,
                },
                user_annotation: None,
                // TODO(preserve): hand-rolled preserve — fold into `Expr::preserve`.
                node_id: head.node_id,
                site: head.site,
            },
            _ => head,
        };
        new_outer_body = Expr::expr_stmt(renamed_head, new_outer_body);
    }
    // Splice `new_outer_body` in at the trailing `Var(y)` of
    // `inner_subst`, so the lifted body comes BEFORE the original outer
    // body (preserving execution order: inner-then-outer).
    let spliced = replace_result_var(inner_subst, new_outer_body);

    // Rebuild the lifted let type-preservingly: the `Defer` node (and, via
    // `let_bind`, the binding slot) carries the inner place type, and the
    // `Let` node itself the body's type.
    let out_ty = spliced.ty.clone();
    let mut defer_node = Expr::new(TypedExprNode::Defer);
    defer_node.ty = inner_place_ty;
    let mut lifted = Expr::let_bind(binding_name, binding_occurrence, defer_node, spliced);
    lifted.ty = out_ty;
    DeferLift {
        expr: lifted,
        inner_name,
        inner_chan_dom,
    }
}

/// Return `true` if `expr` ends in `Var(name)` after walking through
/// any leading `ExprStmt`/`Let` chains (the body's terminal position).
fn is_defer_returning(expr: &Expr, name: &Name) -> bool {
    match &expr.node {
        TypedExprNode::Var(n) => n == name,
        TypedExprNode::ExprStmt { body, .. } => is_defer_returning(body, name),
        TypedExprNode::Let { binding, body, .. } => {
            &binding.name != name && is_defer_returning(body, name)
        }
        _ => false,
    }
}

/// Replace the trailing `Var(_)` at the terminal of `expr` (walking
/// through `ExprStmt`/`Let` chains) with `replacement`.
///
/// Every spine node on the way takes its **type from the new terminal**: a
/// statement's type is its body's, so a spine whose terminal is swapped for a
/// value of another type has a stale type at every node above the swap. The
/// stale type outlives channelization — a `let` that carried the lifted
/// defer's place type still claims it over a body that now ends in the
/// program's result — and surfaces as an `Expected function type` at the
/// letrec-recognition typecheck rather than here.
///
/// Caller is responsible for ensuring `expr` actually ends in a
/// `Var` (e.g. via [`is_defer_returning`]).
fn replace_result_var(expr: Expr, replacement: Expr) -> Expr {
    let TypedExpr {
        node,
        ty: _,
        user_annotation,
        capabilities,
        own_capabilities,
        node_id,
        site,
    } = expr;
    let new_node = match node {
        TypedExprNode::Var(_) => return replacement,
        TypedExprNode::ExprStmt { expr: e, body } => TypedExprNode::ExprStmt {
            expr: e,
            body: Box::new(replace_result_var(*body, replacement)),
        },
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => TypedExprNode::Let {
            binding,
            bound_expr,
            body: Box::new(replace_result_var(*body, replacement)),
        },
        _ => panic!("replace_result_var: expression doesn't end in a Var"),
    };
    let ty = match &new_node {
        TypedExprNode::ExprStmt { body, .. } | TypedExprNode::Let { body, .. } => body.ty.clone(),
        _ => unreachable!("only the two spine arms above reach here"),
    };
    TypedExpr {
        node: new_node,
        ty,
        user_annotation,
        capabilities,
        own_capabilities,
        node_id,
        site,
    }
}

/// What one feed contributes to its channel: the values it feeds, keyed by the positions of
/// the loops around it, curried one collection level per loop, outermost first. `levels`
/// counts those loops as the walk crosses them ([`extract_for_defer`]): 0 for a fed value
/// still inside its loop's body, and a feed outside every loop is keyed by the unit, one
/// level. The count is the structure's, so no type has to say which of the value's levels are
/// positions and which are the fed value's own.
struct Contribution {
    value: FeedValue,
    levels: usize,
    /// The `Feed` this contribution is what became of, which records each node built
    /// around it as its product.
    feed: NodeId,
    role: Role,
}

/// What a [`Contribution`]'s value is.
enum Role {
    /// The values a feed feeds, tagged in the channel by the feed's site
    /// ([`crate::ccl::site`]).
    Fed(Option<Rc<crate::ccl::site::Site>>),
    /// The value a loop's step shares among the feeds that read its bindings
    /// ([`crate::ccl::mut_elim::SharedFeeds`]), which their contributions read by this binder
    /// ([`slot_contribution`]). It is bound once, where the contributions are assembled
    /// ([`share_out`]), and each scope the walk wraps around the contributions wraps it too.
    /// Boxed: a step has one, and its feeds' many contributions are the other variant.
    Shared(Box<TypedBinding>),
}

impl Contribution {
    /// The contribution under a copy of `let binding = definition`, if it reads `binding`.
    fn bind_let(&mut self, binding: &TypedBinding, definition: &Expr) {
        if self.value.reads(&binding.name) {
            let _g = provenance::enter(self.feed, "channelize.feed", provenance::Nature::Expansion);
            self.value
                .bind_let(binding.duplicate(), definition.duplicate());
        }
    }

    /// The contribution under a copy of the `letrec` group `bindings`, if the group binds
    /// channels and the contribution reads one. A recurrence group is not copied: a copy would
    /// be a second recurrence.
    fn bind_group(&mut self, bindings: &[(TypedBinding, Expr)]) {
        let feed = &mut self.value;
        if crate::ccl::letrec::group_has_causal(bindings)
            || !bindings.iter().any(|(b, _)| feed.reads(&b.name))
        {
            return;
        }
        // A group is not discharged out of a type the way a `let` is, its
        // bindings being recursive, so the contribution's type must not read them.
        let mut ty_fvs = crate::ccl::subst::type_free_vars(&feed.value.ty);
        ty_fvs.extend(crate::ccl::subst::type_free_vars(&feed.row));
        assert!(
            !bindings.iter().any(|(b, _)| ty_fvs.contains(&b.name)),
            "a contribution's type reads a `letrec` binding it is extracted from under: \
             fed value {}, row {}",
            feed.value.ty,
            feed.row
        );
        let _g = provenance::enter(self.feed, "channelize.feed", provenance::Nature::Expansion);
        let placeholder = Expr::throwaway(TypedExprNode::Lit(Lit::Unit));
        let original = std::mem::replace(&mut feed.value, placeholder);
        let ty = original.ty.clone();
        feed.value = Expr::new(TypedExprNode::LetRec {
            bindings: bindings.iter().map(Duplicate::duplicate).collect(),
            body: Box::new(original),
        })
        .with_ty(ty);
    }
}

/// The contributions a loop with no accumulator makes, one per feed in it, each with the deferred
/// collection it feeds: what channelization assembles a loop's channel from, here for a loop
/// inside another loop's step, which a writer walk reaches
/// ([`crate::ccl::mut_elim::WriterWalk`]). Each is a chain over the loop's source with the
/// number of loops it is keyed by. A recurrence holds each as a tap, a collection per position
/// of the recurrence ([`crate::ccl::feed_nest::indexed_nest`]), and hoists it
/// ([`crate::ccl::mut_elim::hoist_feeds`]), which flattens the levels. A feed is a tap of its
/// own rather than combined with the loop's other feeds of the same collection, because feeds
/// at different depths are keyed by different numbers of positions.
///
/// `feed_loop` is a loop, `λ 𝑟 → (𝑟 ▷ 𝑠) ▷ (λ 𝑥 → body)`, with no mutable variable written in
/// `body`.
///
/// Extraction lifts the fed value and its row through the same loop scopes.
pub(crate) fn loop_contributions(feed_loop: Expr) -> (Vec<(TypedBinding, Expr)>, Vec<LoopFeed>) {
    let mut shared = Vec::new();
    let mut contributions = Vec::new();
    let mut rest = feed_loop;
    for defer in collect_feed_target_names(&rest) {
        let mut feeds = Vec::new();
        let mut define = None;
        let recursive = recursive_values(&rest);
        rest = extract_for_defer(
            rest,
            &Extract {
                defer_name: &defer,
                recursive_values: &recursive,
                // The loop is a lambda, so no binding of it is on a spine: each channel
                // escapes every one, as a tap hoisted out of the recurrence.
                spine: &HashSet::new(),
            },
            &mut feeds,
            &mut define,
            false,
        )
        .unwrap_or_else(|e| {
            panic!(
                "a loop with no accumulator inside a recurrence: {}",
                e.error
            )
        });
        assert!(
            define.is_none(),
            "a `<<=` inside a loop defines its collection once per iteration"
        );
        let (bindings, feeds) = share_out(feeds);
        shared.extend(bindings.into_iter().map(|b| (b.binding, b.value)));
        for Contribution {
            value,
            levels,
            role,
            ..
        } in feeds
        {
            let Role::Fed(site) = role else {
                unreachable!("`share_out` leaves the contributions of feeds alone")
            };
            contributions.push(LoopFeed {
                defer: defer.clone(),
                view: value,
                levels,
                site,
            });
        }
    }
    (shared, contributions)
}

/// Return `true` if `expr` contains any `Feed(target, …)` or
/// `Define(target, …)` node where `target == name`, respecting shadowing
/// by `Let`/`Lambda` bindings that rebind `name`.
///
/// Debug-only: the sole caller is the `channelize_expr` invariant assert that a
/// bare-`Var` defer alias never survives `inline` into channelize.
#[cfg(debug_assertions)]
fn contains_feed_or_define_for(expr: &Expr, name: &Name) -> bool {
    match &expr.node {
        // Hit: the Feed/Define's target name matches.  Also recurse into
        // the value (a Feed value could itself contain another
        // Feed/Define of the same name).
        TypedExprNode::Feed {
            name_occurrence: _,
            name: t,
            value,
            row: _,
            site: _,
        }
        | TypedExprNode::Define {
            name_occurrence: _,
            name: t,
            value,
        } => t == name || contains_feed_or_define_for(value, name),
        // Binder variants need shadowing-aware recursion: descend into
        // bodies only when the binder doesn't shadow `name`.  The
        // bound_expr / init_args / source positions are outside the
        // binder's scope and are walked unconditionally.
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            contains_feed_or_define_for(bound_expr, name)
                || (&binding.name != name && contains_feed_or_define_for(body, name))
        }
        TypedExprNode::Lambda { params, body } => {
            params.iter().all(|p| &p.name != name) && contains_feed_or_define_for(body, name)
        }
        _ => expr.any_child(|c| contains_feed_or_define_for(c, name)),
    }
}

/// Rename every free occurrence of `from` in `expr` to `to`: `Var`s,
/// `Feed`/`Define` targets, and refinement predicates in type slots (`Cast`
/// targets, annotations). A binder of `from` ends the rename in its scope.
///
/// A thin wrapper over the uniform engine's in-place mode
/// ([`Subst::rewrite_expr`]).
fn channelize_rename(expr: Expr, from: &Name, to: &Name) -> Expr {
    let mut expr = expr;
    // A **rename**, not a discharge of a bare variable. Both rewrite the same
    // occurrences, but the species is what carries the occurrence's type onto the
    // replacement (`Mapping::as_expr`): α-renaming cannot change a term's type, while a
    // discharge substitutes a term that brings its own — and a hand-built `Expr::var`
    // brings `Type::Hole`, which `subst`'s typedness assertion now rejects. Keeping the
    // species honest also keeps `Subst::invert`/`split_renames` exact here.
    Subst::rename(from.clone(), to.clone()).rewrite_expr(&mut expr);
    expr
}

/// State threaded through the channelize walk: the channel domains it resolves.
struct ChannelizeCtx<'a> {
    /// each channelized defer's concrete channel domain,
    /// keyed by its (nominal) `ChanDom` name — recorded as clusters are
    /// assembled, then closed and substituted over the whole tree by [`run`].
    /// A recorded domain may itself reference another cluster name (an alias
    /// `x <<= y` records `x ↦ ChanDom(y)`); [`close_chan_domains`] resolves
    /// those before the substitution.
    resolved_domains: Vec<(Name, Type)>,
    /// Each channelized defer's **binder slot**, keyed the same way as
    /// [`Self::resolved_domains`]. A channel over a conditional source is a collection over
    /// that source's witness — `Σ (σ : 𝐾). σ ⤇ 𝑉` — and only the assembled channel's own
    /// type says so: a witness reference carries no kind, so the slot cannot be
    /// reconstructed from the substituted domain. An alias records none and erases
    /// unbound, as it did before.
    channel_kinds: Vec<(Name, FunKind)>,
    /// The `let d = Defer` node that declares each deferred binding, which is
    /// where an error about the binding as a whole is raised
    /// ([`Self::at_declaration`]). Recorded as the walk reaches each declaration,
    /// before it processes the cluster the binding opens.
    defer_decls: HashMap<Name, NodeId>,
    /// The deferred bindings that must have a feed or a define ([`run_requiring`]).
    required: &'a HashSet<Name>,
    /// Every deferred binding in the tree. A channel whose place type's domain is another one's
    /// `ChanDom` runs over that channel's positions, and records no domain for it.
    defers: HashSet<Name>,
}

impl<'a> ChannelizeCtx<'a> {
    fn new(required: &'a HashSet<Name>, defers: HashSet<Name>) -> Self {
        Self {
            resolved_domains: Vec::new(),
            channel_kinds: Vec::new(),
            defer_decls: HashMap::new(),
            required,
            defers,
        }
    }

    /// `error` at the declaration of the binding it names: an error about the
    /// binding as a whole rather than about one of its feeds or defines.
    ///
    /// # Panics
    ///
    /// If the walk has not reached the binding's declaration. Only a cluster
    /// raises these errors, and the walk records every declaration of a cluster
    /// before processing it.
    fn at_declaration(&self, error: DeferError) -> Located<DeferError> {
        let node = *self.defer_decls.get(error.defer()).unwrap_or_else(|| {
            panic!(
                "`{}` is reported before the walk reached its declaration",
                error.defer()
            )
        });
        Located::new(error, node)
    }
}

/// Eliminate all `Defer`/`Feed`/`Define` nodes from `expr`.
///
/// Walks the expression top-down.  Every `let d = Defer in body` triggers
/// the channelization rewrite described in the module docs.  After this
/// pass returns, no `Defer`, `Feed`, or `Define` nodes remain — any
/// residue is reported as [`DeferError::UnboundDeferPlace`].
///
/// **Runs on an inferred tree.** The pass reads types it cannot re-derive — a
/// feed place's rigid `ChanDom`, a channel's concrete domain — and closes the
/// tree by substituting each `ChanDom(d)` to its assembled channel's domain. Its
/// unit tests type their fixtures for the same reason.
///
/// As a final step, every `ExprStmt(e, b)` is collapsed to `b`.  The
/// variant only existed as a vehicle for surfacing `Feed`/`Define` sites
/// in statement position; once those have been extracted into source
/// channels, the surrounding `ExprStmt`'s `e` argument is a pure
/// `Unit`-typed value that can be dropped.  Doing this in `channelize`
/// (rather than leaving it for `simplify`) means no later pass needs to
/// pattern-match `ExprStmt`.
pub fn run(expr: Expr) -> Result<Expr, Located<DeferError>> {
    run_requiring(expr, &HashSet::new())
}

/// [`run`], where each deferred binding in `required` must have a feed or a define: its channel
/// has no empty form, and one with neither is [`DeferError::NoFeedOrDefine`]. Every other
/// deferred binding with neither is the empty collection.
pub fn run_requiring(expr: Expr, required: &HashSet<Name>) -> Result<Expr, Located<DeferError>> {
    check_predicate_defers(&expr, &mut HashSet::new())?;
    // Keying a contribution builds a function type per level over the same predicates, so one
    // memo serves every binder conversion of a predicate shared across them.
    crate::ccl::subst::with_conversion_memo(|| run_memoized(expr, required))
}

fn run_memoized(expr: Expr, required: &HashSet<Name>) -> Result<Expr, Located<DeferError>> {
    let mut bound = HashMap::new();
    feed_bindings(&expr, &mut bound);
    let mut ctx = ChannelizeCtx::new(required, defer_binders(&expr));
    // Cluster channelization.  Walks the tree, processes `let d = Defer in …`
    // clusters, extracting feeds and building each defer's channel.
    //
    // Defer-mediating UDFs (`def g(out): out << e`, `def f(n): x: Feed(_);
    // …; x`) never reach here: `inline` beta-reduces every such function at its
    // call site *before* this pass (it runs pre-channelize — see the `inline`
    // module docs), leaving only the flattened `let d = Defer in …` chains this
    // walk handles. The former Phase-1 chain rewriter and the call-site smart
    // walker that existed for the un-inlined higher-order case are retired.
    let rewritten = channelize_expr(expr, &mut ctx)?;
    check_unrouted_feeds(&rewritten, &bound, &rewritten.all_bound_names())?;
    let mut rewritten = drop_expr_stmts(rewritten);
    assert_no_defer_residue(&rewritten)?;
    // With nominal channel domains, every consumer of a defer read typed
    // *concretely* against `ChanDom(d)` at inference — there is no `Infer`
    // channel-domain residue to re-derive. Closing the tree is therefore a pure
    // whole-tree type substitution: map each `ChanDom(d)` to its assembled
    // channel's concrete domain, and erase each `Feed`-kind history to its bare
    // `Fun` — the exact feed-side analog of `mut_elim::erase_mut`. The
    // strict post-channelize `typecheck` in `compile_program` backstops the
    // invariant.
    let mut map = close_chan_domains(std::mem::take(&mut ctx.resolved_domains));
    let kinds: HashMap<Name, FunKind> =
        std::mem::take(&mut ctx.channel_kinds).into_iter().collect();
    // One predicate memo for the whole erasure, so occurrences that shared a predicate
    // term still share one afterwards ([`PredMemo`], "One memo per pass").
    let predicates: PredMemo<()> = PredMemo::default();
    erase_chan_domains(&mut rewritten, &mut map, &kinds, &predicates);
    #[cfg(debug_assertions)]
    assert_no_type_residue(&rewritten);
    // A channel's domain can name the witness of a sum a loop's exit states, through a term
    // reading the loop's history, so the substitution can write it outside that loop's scope.
    crate::ccl::mut_read::hide_loop_exits(&mut rewritten);
    // Every feed is a channel's union now, so nothing appends to one, and this is the last
    // pass that compiles an effectful construct away: what any top or clause variable stands
    // for is gone too. Only the input a source opens is still required, which the run supplies.
    crate::ccl::capabilities::discharge(&mut rewritten, &|item| {
        !matches!(item, crate::ccl::capabilities::Capability::Requires(r)
            if *r == crate::ccl::capabilities::Requirement::observe_world())
    });
    Ok(rewritten)
}

/// The channel-domain name and inference level of a Feed or its collection read.
/// This is the name consumer types actually reference. For a specialization
/// clone it differs from the term binder name (channel identity is
/// per-instantiation, freshened at `specialize_use`), so channel recording
/// and lift-alias entries key on it, never on the term name.
fn channel_domain(ty: &Type) -> Option<(Name, crate::ccl::ChanLevel)> {
    match ty.read_value_type().domain()?.peel_refinements() {
        Type::ChanDom(n, l) => Some((n.clone(), *l)),
        _ => None,
    }
}

/// The binder of every `let 𝑑 = Defer` in `expr`.
fn defer_binders(expr: &Expr) -> HashSet<Name> {
    fn walk(e: &Expr, out: &mut HashSet<Name>) {
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &e.node
            && matches!(bound_expr.node, TypedExprNode::Defer)
        {
            out.insert(binding.name.clone());
        }
        e.walk_children(|c| walk(c, out));
    }
    let mut out = HashSet::new();
    walk(expr, &mut out);
    out
}

/// close the recorded name → domain entries over each other
/// (an alias `x <<= y` recorded `x ↦ ChanDom(y)`; resolve it to `y`'s concrete
/// domain). Terminates because cross-references are acyclic (the per-cluster
/// topo sort rejects cycles); a duplicate name with *disagreeing* domains —
/// which specialization of a polymorphic defer-returning UDF would produce —
/// is a structural failure of the nominal scheme, so refuse loudly.
fn close_chan_domains(entries: Vec<(Name, Type)>) -> HashMap<Name, Type> {
    let mut map: HashMap<Name, Type> = HashMap::new();
    for (name, dom) in entries {
        if let Some(prev) = map.get(&name) {
            assert!(
                *prev == dom,
                "channel domain for `{name}` recorded twice with \
                 disagreeing domains ({prev} vs {dom}) — nominal domains cannot \
                 distinguish specialized copies of one defer binder"
            );
            continue;
        }
        map.insert(name, dom);
    }
    // Substitute the map into its own values until no value references a map
    // key. Bounded by the map size (each pass must resolve at least one
    // reference or the reference chain is a cycle).
    for _ in 0..=map.len() {
        let mut changed = false;
        let snapshot = map.clone();
        for dom in map.values_mut() {
            let before = dom.clone();
            subst_chan_domains_in_type(dom, &snapshot);
            changed = changed || *dom != before;
        }
        if !changed {
            return map;
        }
    }
    panic!("cyclic channel-domain references survived topo sort");
}

/// rewrite `ty` in place — every `ChanDom(d)` becomes its
/// concrete channel domain from `map` (unmapped names are left for
/// [`assert_no_type_residue`] / the strict wall to flag).
fn subst_chan_domains_in_type(ty: &mut Type, map: &HashMap<Name, Type>) {
    if let Type::ChanDom(name, _) = ty {
        if let Some(dom) = map.get(name) {
            *ty = dom.clone();
            // The substituted domain is drawn from a *constructed* channel
            // type; it may nest another feed place only through an unmapped
            // alias, which the residue assert flags. Recurse for totality —
            // the closed map cannot re-introduce a mapped name, so this
            // terminates.
            subst_chan_domains_in_type(ty, map);
        }
        return;
    }
    ty.walk_children_mut(|t| subst_chan_domains_in_type(t, map));
}

/// erase every `Feed`-kind `Type::History` in `ty` to its
/// bare `Fun(domain, value)` and substitute every `ChanDom` via
/// [`subst_chan_domains_in_type`] — the feed-side analog of
/// `mut_elim::erase_mut_in_type`.
fn erase_chan_domains_in_type(
    ty: &mut Type,
    map: &HashMap<Name, Type>,
    kinds: &HashMap<Name, FunKind>,
) -> bool {
    if let Type::History {
        function,
        history_kind: HistoryKind::Append,
    } = ty
    {
        // The place names its channel, and the channel's assembled type is what says
        // whether the read view binds a witness. Read it before the domain is substituted:
        // afterwards the domain is a bare reference, and a reference carries no kind.
        let Type::Fun {
            binder,
            domain,
            codomain: value,
            ..
        } = std::mem::replace(function.as_mut(), Type::Hole)
        else {
            unreachable!("a history's function is an unrefined function")
        };
        let fun_kind = match domain.peel_refinements() {
            Type::ChanDom(n, _) => kinds.get(n).cloned(),
            _ => None,
        };
        // A feed channel reads as a collection: erase History to its function, a data function
        // keeping the function's binder.
        *ty = Type::Fun {
            binder,
            fun_kind: fun_kind.unwrap_or(FunKind::Data(None)),
            domain,
            codomain: value,
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        erase_chan_domains_in_type(ty, map, kinds);
        return true;
    }
    if let Type::ChanDom(name, _) = ty {
        let Some(dom) = map.get(name) else {
            return false;
        };
        *ty = dom.clone();
        erase_chan_domains_in_type(ty, map, kinds);
        return true;
    }
    let mut changed = false;
    ty.walk_children_mut(|t| changed |= erase_chan_domains_in_type(t, map, kinds));
    changed
}

/// Whether any refinement predicate reachable from `ty` holds a type satisfying `hit` in
/// one of its own node slots. Such a slot is a slot like any other, so a refinement sitting
/// in one contributes its predicate too, at whatever depth. That re-entry mirrors the one
/// [`erase_chan_domains_in_predicates`] makes through [`erase_chan_domains_in_slot`], and
/// `visited` dedups the predicate DAG across it.
///
/// Read-only, and the two things that ask are the eraser and its checker: the gate on
/// [`erase_chan_domains_in_predicates`] asks for a channel type, and [`has_type_residue`]
/// asks for anything channelization must have removed.
///
/// Gating the eraser on a read-only scan is what keeps node ids stable. Rebuilding a
/// predicate copies it, and the copy draws fresh ids whether or not the rebuild is kept,
/// so a walk that entered unconditionally would renumber every later node in programs
/// with nothing to erase. The scan lives here rather than in
/// [`walk_refined_predicates_mut`] because that helper clones before it can ask; a probe
/// that ran on the shared term first belongs there, and every pass with a conditional
/// predicate rewrite will want it.
fn predicates_hold_type(
    ty: &Type,
    hit: &dyn Fn(&Type) -> bool,
    visited: &mut HashSet<PredicateId>,
) -> bool {
    fn in_expr(e: &Expr, hit: &dyn Fn(&Type) -> bool, visited: &mut HashSet<PredicateId>) -> bool {
        let mut found = false;
        e.walk_type_slots(|t| found |= slot_holds_type(t, hit, visited));
        e.walk_children(|c| found |= in_expr(c, hit, visited));
        found
    }
    let mut found = false;
    walk_refined_predicates(ty, visited, &mut |pred, vis| {
        // A predicate in source form keeps its channel and history types: this pass does not
        // rewrite inside a predicate, and lifting the predicate channelizes it
        // (`planning::predicates::eliminate_lifted`).
        if !in_source_form(pred) {
            found |= in_expr(pred, hit, vis);
        }
    });
    found
}

/// A definition stays in the scope that declares its Feed. Check after inlining, before
/// transaction and induction lowering consume statement chains that cannot contain `Define`.
pub(crate) fn check_definition_scopes(expr: &Expr) -> Result<(), Located<DeferError>> {
    fn go(
        expr: &Expr,
        depth: usize,
        declarations: &mut HashMap<Name, usize>,
    ) -> Result<(), Located<DeferError>> {
        match &expr.node {
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } if matches!(bound_expr.node, TypedExprNode::Defer) => {
                let previous = declarations.insert(binding.name.clone(), depth);
                let result = go(body, depth, declarations);
                if let Some(previous) = previous {
                    declarations.insert(binding.name.clone(), previous);
                } else {
                    declarations.remove(&binding.name);
                }
                return result;
            }
            TypedExprNode::Define { name, .. }
                if declarations
                    .get(name)
                    .is_some_and(|declared| *declared != depth) =>
            {
                return Err(Located::new(
                    DeferError::NestedDefinition(name.clone()),
                    expr.node_id(),
                ));
            }
            TypedExprNode::For { iter, body, .. } => {
                go(iter, depth, declarations)?;
                return go(body, depth + 1, declarations);
            }
            TypedExprNode::Case {
                scrutinee,
                branches,
                ..
            } => {
                if let Some(scrutinee) = scrutinee {
                    go(scrutinee, depth, declarations)?;
                }
                for branch in branches {
                    go(&branch.guard, depth + 1, declarations)?;
                    go(&branch.body, depth + 1, declarations)?;
                }
                return Ok(());
            }
            _ => {}
        }
        let depth = depth
            + usize::from(matches!(
                expr.node,
                TypedExprNode::Lambda { .. } | TypedExprNode::Begin { .. }
            ));
        let mut result = Ok(());
        expr.walk_children(|child| {
            if result.is_ok() {
                result = go(child, depth, declarations);
            }
        });
        result
    }
    go(expr, 0, &mut HashMap::new())
}

/// Report the first error in a `defer` block that a refinement predicate in `expr` holds.
///
/// This pass leaves a predicate holding a `defer` in source form, and planning channelizes
/// it where it lifts it (`crate::ccl::planning::predicates::eliminate_lifted`). An error in
/// the block is the program's, so this pass reports it as it reports one in the tree: it runs
/// the lift's passes on a copy of the predicate ([`through_channelize`]) and discards the
/// result. The copy keeps the predicate's ids, so the error points at the source.
fn check_predicate_defers(
    expr: &Expr,
    visited: &mut HashSet<PredicateId>,
) -> Result<(), Located<DeferError>> {
    let mut result = Ok(());
    let mut in_predicate = |pred: &Expr, visited: &mut HashSet<PredicateId>| {
        if result.is_ok() {
            result = if holds_defer(pred) {
                through_channelize(pred.clone_preserving_ids()).map(drop)
            } else {
                check_predicate_defers(pred, visited)
            };
        }
    };
    expr.walk_type_slots(|ty| walk_refined_predicates(ty, visited, &mut in_predicate));
    result?;
    let mut result = Ok(());
    expr.walk_children(|child| {
        if result.is_ok() {
            result = check_predicate_defers(child, visited);
        }
    });
    result
}

/// Whether a refinement predicate's term is in source form: it holds a loop, a mutable variable
/// or a `defer` block, which the passes from mutability elimination through channelize leave
/// where it stands. Lifting the predicate runs those passes on it ([`through_channelize`]).
pub(crate) fn in_source_form(pred: &Expr) -> bool {
    holds_defer(pred) || crate::ccl::mut_elim::holds_mutation(pred)
}

/// `term`, a refinement predicate's term or a term lifted out of one, after the passes from
/// mutability elimination through channelize, which skip a predicate: `mut_elim` folds the loops
/// and mutable variables it holds, and channelize routes the `defer` blocks it holds. A
/// generator's channel is fed from inside its loop until `mut_elim` folds the loop.
pub(crate) fn through_channelize(term: Expr) -> Result<Expr, Located<DeferError>> {
    let term = if crate::ccl::mut_elim::holds_mutation(&term) {
        // A loop the rewrite leaves uncompiled feeds a block, which no predicate holds.
        crate::ccl::mut_elim::run(term)
            .unwrap_or_else(|gap| panic!("a refinement predicate holds a block: {}", gap.error))
    } else {
        term
    };
    if holds_defer(&term) {
        run(term)
    } else {
        Ok(term)
    }
}

/// Whether `e` contains a `Defer` node, at `e` or at any descendant expression. Refinement
/// predicates in type slots are not searched; a caller that needs one passes the predicate itself.
pub(crate) fn holds_defer(e: &Expr) -> bool {
    matches!(e.node, TypedExprNode::Defer) || e.any_child(holds_defer)
}

/// Whether one type slot holds a type satisfying `hit`, structure and refinement predicates
/// alike. The checker half of [`erase_chan_domains_in_slot`].
fn slot_holds_type(
    ty: &Type,
    hit: &dyn Fn(&Type) -> bool,
    visited: &mut HashSet<PredicateId>,
) -> bool {
    ty.holds_type(hit) || predicates_hold_type(ty, hit, visited)
}

/// Erase channel types inside `ty`'s refinement **predicates**, which
/// [`erase_chan_domains_in_type`] does not reach: `Type::walk_children_mut` visits a
/// `Type::Refinement`'s base and not its predicate.
///
/// A predicate over a channel-domain source carries that domain in its node types.
/// The post-channelization type check visits predicates and rejects residual
/// channel domains. See `src/ccl/design/type-inference.md`,
/// "Feed places as invariant histories".
///
/// A predicate's own type slots go back through [`erase_chan_domains_in_slot`], so a
/// refinement sitting in one has its predicate erased too. `walk_refined_predicates_mut`
/// hands the callback the memo for exactly that re-entry.
///
/// `predicates` is the pass's one memo, so occurrences that shared a predicate term leave
/// sharing it ([`PredMemo`]).
///
/// Returns whether anything was rewritten.
fn erase_chan_domains_in_predicates(
    ty: &mut Type,
    map: &HashMap<Name, Type>,
    kinds: &HashMap<Name, FunKind>,
    predicates: &PredMemo<()>,
) -> bool {
    if !predicates_hold_type(ty, &is_channel_type, &mut HashSet::new()) {
        return false;
    }
    walk_refined_predicates_mut(ty, predicates, &(), &mut |pred, memo| {
        fn go(
            e: &mut Expr,
            map: &HashMap<Name, Type>,
            kinds: &HashMap<Name, FunKind>,
            memo: &PredMemo<()>,
        ) -> bool {
            let mut changed = false;
            e.walk_type_slots_mut(|t| changed |= erase_chan_domains_in_slot(t, map, kinds, memo));
            e.walk_children_mut(|c| changed |= go(c, map, kinds, memo));
            changed
        }
        go(pred, map, kinds, memo)
    })
}

/// Erase channel types from one type slot: its structure and its refinement predicates
/// alike. [`has_type_residue`] checks the same pair through [`slot_holds_type`], so the
/// eraser and its checker cannot disagree about what a slot holds. Returns whether
/// anything was rewritten.
fn erase_chan_domains_in_slot(
    ty: &mut Type,
    map: &HashMap<Name, Type>,
    kinds: &HashMap<Name, FunKind>,
    predicates: &PredMemo<()>,
) -> bool {
    let mut changed = erase_chan_domains_in_type(ty, map, kinds);
    changed |= erase_chan_domains_in_predicates(ty, map, kinds, predicates);
    changed
}

/// whole-tree erasure — node types, user annotations, and
/// the binder slots `walk_children_mut` does not reach (mirroring
/// `mut_elim::erase_mut`'s coverage of the strict-wall checker).
///
/// The walk is **bottom-up and scope-aware**: a substituted channel domain may
/// carry a refinement predicate that closes over a `let`-bound variable (a
/// filter-feed guard `x > n` referencing `let n = 0`). Inference never saw
/// that predicate above the binder — the rigid `ChanDom` hid it — so its §6.2
/// Let-closing discharge was vacuous there. Replay it here: after a `Let`'s
/// subtree is erased, discharge `[name ↦ bound]` into every map value, so any
/// substitution *above* the binder injects the closed form the strict checker
/// derives. Still derivation-free — a discharge transport, not re-inference.
fn erase_chan_domains(
    expr: &mut Expr,
    map: &mut HashMap<Name, Type>,
    kinds: &HashMap<Name, FunKind>,
    predicates: &PredMemo<()>,
) {
    // Erase this node's binder-declared type slots — both the declared type and
    // the annotation, since a place type can ride either. Deliberately *not*
    // `walk_type_slots_mut` (which `mut_elim::erase_mut` uses): the slots here are
    // visited in three separate phases — binders, then children, then this node's
    // own `ty`/annotation *after* the `Let`-discharge below has updated `map` —
    // and one combined call would collapse that ordering. This is order-invariant
    // w.r.t. the `Let`-discharge below: a binder's type resolves against `map` as
    // it stands, and a child's discharge only closes variables bound *inside*
    // that child — never in scope at this binder — so erasing binders before the
    // child recursion sees the same substitutions the old inline order did.
    expr.walk_binders_mut(|b| {
        erase_chan_domains_in_slot(&mut b.ty, map, kinds, predicates);
        if let Some(ann) = &mut b.user_annotation {
            erase_chan_domains_in_slot(&mut ann.ty, map, kinds, predicates);
        }
    });
    if let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &mut expr.node
    {
        erase_chan_domains(bound_expr, map, kinds, predicates);
        erase_chan_domains(body, map, kinds, predicates);
        // §6.2 Let-closing on the substitution content (see fn docs).
        // A discharge template is not a tree node: it is cloned again at every
        // read, and that read is where the sibling is minted. An opaque binder, a
        // mutable variable's read, is not discharged: a type lifted past it keeps the
        // binder (`crate::ccl::BindingTransparency`).
        if binding.transparency == BindingTransparency::Transparent {
            let discharge = Subst::discharge(&binding.name, bound_expr.clone_preserving_ids());
            // Only a domain naming the binder is rewritten. A `let` under a loop's position
            // lambda can read the position, and a domain built from that loop names a binder
            // after it, which a discharge passing under it would report as a capture.
            for dom in map.values_mut() {
                if crate::ccl::subst::type_free_vars(dom).contains(&binding.name) {
                    *dom = discharge.apply_type(dom);
                }
            }
        }
    } else {
        expr.walk_children_mut(|c| erase_chan_domains(c, map, kinds, predicates));
    }
    erase_chan_domains_in_slot(&mut expr.ty, map, kinds, predicates);
    if let Some(ann) = &mut expr.user_annotation {
        erase_chan_domains_in_slot(ann, map, kinds, predicates);
    }
}

/// Debug-only invariant: after [`run`] on a typed input, no expression or
/// binder slot may still carry a `Hole`, `Infer`, or `Feed` type — channelize
/// erased the defer constructs, so their transient types must be gone too. A slot's
/// refinement predicates are part of it ([`has_type_residue`]), since
/// [`erase_chan_domains_in_predicates`] is what clears them.
#[cfg(debug_assertions)]
fn assert_no_type_residue(expr: &Expr) {
    assert!(
        !has_type_residue(&expr.ty),
        "type residue survived channelize on `{}` : {}",
        crate::ccl::symbolic::symbolic(expr),
        expr.ty
    );
    match &expr.node {
        TypedExprNode::Lambda { params, .. } => {
            for param in params {
                assert!(
                    !has_type_residue(&param.ty),
                    "type residue survived channelize on lambda param `{}` : {}",
                    param.name,
                    param.ty
                );
            }
        }
        TypedExprNode::Let { binding, .. } => assert!(
            !has_type_residue(&binding.ty),
            "type residue survived channelize on let binding `{}` : {}",
            binding.name,
            binding.ty
        ),
        _ => {}
    }
    expr.walk_children(assert_no_type_residue);
}

/// Attach the filter-feed guard refinement to a channel source's *domain*,
/// stamping the refined function type directly on `source.ty`.
///
/// The refinement rides a **`cast`** wrapping the source: inference has already
/// run, so nothing would consume an annotation, and the refinement needs a term
/// to carry it. Planning reifies a domain refinement into the source's
/// `restrict`, but only where it recognizes the site as not-yet-materialized,
/// which is a question about the *term* ([`crate::ccl::planning`]'s
/// `is_iteration_bearing`); refining `source.ty` in place would answer it with
/// whatever node sits underneath, dropping the guard for a source that already
/// reads as iterating.
///
/// A channel source is always a concrete function type by the time this runs, so
/// the non-`Fun` case is a compiler bug rather than a shape to handle: the
/// refinement has nowhere to go and the filter would be **silently dropped**
/// (planning reifies it off `expr.ty.domain()`, and no pass after this one could
/// recover it). Assert rather than drop it quietly.
pub(crate) fn refine_source_domain(source: &mut Expr, refinement: Refinement) {
    if let Type::Fun {
        domain, codomain, ..
    } = &source.ty
    {
        let refined_domain =
            crate::ccl::ccl_utils::refine_with_bare((**domain).clone(), &refinement.predicate);
        let codomain = (**codomain).clone();
        let target = Type::fun_like(&source.ty, refined_domain, codomain);
        // `take` rather than clone: the source subtree can be arbitrarily large and
        // the placeholder is overwritten on the next line.
        let inner = std::mem::replace(source, Expr::lit(Lit::Unit));
        *source = make_cast(inner, target.clone()).with_ty(target);
        return;
    }
    // Not a `debug_assert!`: the failure this guards is a *dropped filter*, which is
    // a wrong answer rather than a crash, so a release build must not sail past it.
    unreachable!(
        "refine_source_domain: channel source is not a function type ({}); \
         its filter refinement would be silently dropped",
        source.ty
    );
}

/// Whether `e` reads, in its value or its types, a name in `names`.
fn reads_any(e: &Expr, names: &HashSet<Name>) -> bool {
    !names.is_empty()
        && crate::ccl::ccl_utils::free_names(e)
            .iter()
            .any(|n| names.contains(n))
}

/// Whether `e` holds a recurrence group: an inner loop's, which a condition closed over the step's
/// bindings takes with it ([`crate::ccl::mut_elim::step_feeds`]). A refinement predicate cannot
/// hold one.
pub(crate) fn holds_recurrence(e: &Expr) -> bool {
    matches!(e.node, TypedExprNode::LetRec { .. }) || e.any_child(holds_recurrence)
}

/// Whether a condition computes an aggregate, whose collection filters belong in code
/// rather than being copied into every occurrence of the channel's domain type.
pub(crate) fn has_aggregate(e: &Expr) -> bool {
    let mut found = matches!(e.node, TypedExprNode::Aggregate { .. });
    e.walk_children(|child| found |= !found && has_aggregate(child));
    found
}

/// A conditional feed's contribution where its condition cannot be a refinement of the
/// channel's domain: `source ≫ (λ 𝑝 → {𝑐 → `fired(𝑣); true → `idle} ▷ variant_project(`fired))`.
/// With no `source`, at a scope's one position, the step is one row at `param`, and the
/// projection keeps it where `𝑐` holds ([`crate::ccl::ccl_utils::gate_values`]).
///
/// A refinement is a type, and the channel's type stands where the deferred collection is
/// declared ([`recursive_values`]). A condition reading a value bound after that, such as a value
/// a recursive group computes, has no spelling there, so the contribution keeps the source's
/// unrefined domain and gates its values, as a tap of a recurrence or a transaction does
/// (`src/ccl/design/mutability.md`, "A condition the channel's type cannot state").
/// Aggregate conditions use this path too where the fed type reads no iteration binding:
/// their nested collection filters are compiled as code once, rather than held in every
/// occurrence of the channel's domain.
fn gated_contribution(
    source: Option<Expr>,
    param: &TypedBinding,
    condition: Expr,
    value: FeedValue,
) -> FeedValue {
    let row = value.row;
    let fun_kind = if source.is_some() {
        FunKind::Compute
    } else {
        FunKind::Data(None)
    };
    let value = crate::ccl::ccl_utils::gate_values(
        source,
        param,
        fun_kind,
        condition,
        value.value,
        |tap| tap,
    );
    let row = Type::fun_like(
        &value.ty,
        value
            .ty
            .read_view()
            .domain()
            .expect("a gated contribution is a collection"),
        row,
    );
    FeedValue::new(value, row)
}

/// What a `let` binds, as far as feeding it goes, read before any cluster is rewritten: a
/// cluster replaces its `Defer` with the channel it assembles, which is no feed.
enum Bound {
    /// Another binding's value, `log = out`.
    Alias(Name),
    /// A feed place: a `Defer`, or a value of a feed type.
    Feed,
    /// Any other value.
    Other,
}

/// Record what each `let` in `expr` binds ([`Bound`]).
fn feed_bindings(expr: &Expr, out: &mut HashMap<Name, Bound>) {
    if let TypedExprNode::Let {
        binding,
        bound_expr,
        ..
    } = &expr.node
    {
        let bound = match &bound_expr.node {
            TypedExprNode::Var(name) => Bound::Alias(name.clone()),
            TypedExprNode::Defer => Bound::Feed,
            _ if bound_expr.ty.as_feed().is_some() => Bound::Feed,
            _ => Bound::Other,
        };
        out.insert(binding.name.clone(), bound);
    }
    expr.walk_children(|child| feed_bindings(child, out));
}

/// What `name` is bound to, through the aliases between: `None` for a name no `let` binds.
fn bound_through_aliases<'a>(name: &Name, bound: &'a HashMap<Name, Bound>) -> Option<&'a Bound> {
    let mut seen = HashSet::new();
    let mut at = bound.get(name)?;
    while let Bound::Alias(next) = at {
        if !seen.insert(next) {
            return None;
        }
        at = bound.get(next)?;
    }
    Some(at)
}

/// Refuse a feed or define every cluster has passed over, which [`drop_expr_stmts`] would
/// otherwise drop with the statement it stands in, and its contribution with it: one into a
/// place a compiler `let` still transports, which inlining should have resolved.
///
/// Inference has made every target a feed, so a target bound to anything else is a compiler
/// bug. A target a binder other than a `let` binds is a parameter of a function nothing
/// calls, which never runs.
fn check_unrouted_feeds(
    expr: &Expr,
    bound: &HashMap<Name, Bound>,
    binders: &HashSet<Name>,
) -> Result<(), Located<DeferError>> {
    if let TypedExprNode::Feed { name, .. } | TypedExprNode::Define { name, .. } = &expr.node {
        match bound_through_aliases(name, bound) {
            Some(Bound::Feed) => {
                return Err(Located::new(
                    DeferError::UnreachedFeedPlace(name.clone()),
                    expr.node_id,
                ));
            }
            Some(Bound::Other) => unreachable!(
                "`{name}` is fed, and inference typed it as a feed, but its `let` binds a value \
                 of another type"
            ),
            None if !binders.contains(name) => {
                unreachable!(
                    "`{name}` is fed, and inference typed it as a feed, but nothing binds it"
                )
            }
            Some(Bound::Alias(_)) | None => {}
        }
    }
    let mut found = Ok(());
    expr.walk_children(|child| {
        if found.is_ok() {
            found = check_unrouted_feeds(child, bound, binders);
        }
    });
    found
}

/// What [`extract_for_defer`] reads the same way throughout its walk for one deferred
/// collection.
struct Extract<'a> {
    /// The deferred collection whose feeds and define the walk extracts.
    defer_name: &'a Name,
    /// The names in the declaration's scope whose values a recursive group computes
    /// ([`recursive_values`]), which a condition the channel's type states cannot read.
    recursive_values: &'a HashSet<Name>,
    /// The names the scope's spine binds ([`spine_binders`]). The walk copies none of them
    /// into a contribution: whether the channel is bound inside one's scope is known only
    /// once every channel of the cluster is extracted ([`under_spine`]).
    spine: &'a HashSet<Name>,
}

/// Every name `expr`, the body a deferred collection's declaration scopes, binds to a value a
/// recursive group computes: a name a `letrec` binds, a deferred collection, which this pass binds
/// in a `letrec` of its own, and a name a `let` binds to a value that reads one or holds a
/// `letrec` of its own. The channel's type stands where the channel is bound
/// ([`bind_cluster_at_scope`]), which may be outside such a group, where no type can state the
/// value. A `let` whose value reads none is not among them: the channel is bound in its scope, or a
/// contribution reading its binder takes a copy of the `let` along, its type lifted past the
/// binder ([`crate::ccl::ccl_utils::closed_let_type`]). Nor is a loop's variable: a feed's keys
/// bind it ([`crate::ccl::feed_nest`]). A `match` arm's payload is among them where its scrutinee
/// is: the guard form a `match` converts to reads the payload off the scrutinee, as the arm's
/// `variant_project` does.
fn recursive_values(expr: &Expr) -> HashSet<Name> {
    fn walk(expr: &Expr, out: &mut HashSet<Name>) {
        match &expr.node {
            TypedExprNode::Let {
                binding,
                bound_expr: value,
                body,
            }
            | TypedExprNode::MutDecl {
                binding,
                init: value,
                body,
                ..
            } => {
                walk(value, out);
                if matches!(value.node, TypedExprNode::Defer)
                    || holds_recurrence(value)
                    || reads_any(value, out)
                {
                    out.insert(binding.name.clone());
                }
                walk(body, out);
            }
            TypedExprNode::LetRec { bindings, .. } => {
                out.extend(bindings.iter().map(|(b, _)| b.name.clone()));
                expr.walk_children(|child| walk(child, out));
            }
            TypedExprNode::Case {
                scrutinee: Some(scrutinee),
                branches,
                ..
            } => {
                if reads_any(scrutinee, out) {
                    out.extend(
                        branches
                            .iter()
                            .filter_map(|b| b.pattern.as_ref())
                            .map(|p| p.binding.name.clone()),
                    );
                }
                expr.walk_children(|child| walk(child, out));
            }
            _ => expr.walk_children(|child| walk(child, out)),
        }
    }
    let mut out = HashSet::new();
    walk(expr, &mut out);
    out
}

/// Collapse every `ExprStmt(e, b)` to `b`, recursing structurally.
///
/// Safe to do after the main channelize walk: every remaining `e` is pure
/// (its `Feed`/`Define` sites have been extracted, leaving `Unit`
/// residue), so dropping it is value-preserving.
fn drop_expr_stmts(mut expr: Expr) -> Expr {
    match expr.node {
        TypedExprNode::Member { .. } => {
            unreachable!("a Member reached channelize; it stands only in a refinement predicate")
        }
        TypedExprNode::Raise { .. } | TypedExprNode::Try { .. } => unreachable!(
            "a Raise or Try reached channelize; exception elimination removes every one"
        ),
        TypedExprNode::Borrow(_) => unreachable!("a borrow reached channelization"),
        TypedExprNode::Comprehension { .. } => {
            unreachable!(
                "a Comprehension reached channelize; the comprehension phase eliminates it"
            )
        }
        TypedExprNode::DefGroup { .. } => {
            unreachable!("a DefGroup reached channelize; inference rewrites it into `Let`s")
        }
        TypedExprNode::Method { .. } | TypedExprNode::TraitFn { .. } => {
            unreachable!("a Method or TraitFn reached channelize; inference resolves every one")
        }
        TypedExprNode::LetType { .. } => {
            unreachable!("uniquify removes every `LetType`")
        }
        TypedExprNode::Run { .. } => unreachable!("linking expands every `Run`"),
        TypedExprNode::Abstract => unreachable!(
            "the linked program holds no `Abstract`: each run binds its module's parameters"
        ),
        // `mut_elim::run` (before channelize) eliminates every mutable variable
        // introduction, so this arm is unreachable in the production pipeline.
        TypedExprNode::MutDecl { .. } => {
            unreachable!("a MutDecl reached channelize; mut_elim must have eliminated it")
        }
        // `Transact` is born by recognition, which runs after channelize
        // (post-`lambda_elim`), so none can reach this pass.
        TypedExprNode::Transact { .. } => {
            unreachable!("channelize: Transact is born by recognition, after this pass")
        }
        // `mut_elim::run` eliminates every `For`/`MutWrite` marker and
        // `transact_phase::run` every `Begin`, both before channelize.
        TypedExprNode::For { .. }
        | TypedExprNode::MutWrite { .. }
        | TypedExprNode::Begin { .. } => {
            unreachable!(
                "a For/MutWrite/Begin reached channelize; mut_elim and transact_phase must have \
                 eliminated it"
            )
        }
        TypedExprNode::Error => crate::unexpected_error_node!(),
        // The effect is walked before it is discarded, so a `For`/`MutWrite`/`Begin`
        // marker inside it reaches the `unreachable!` arm above instead of vanishing.
        TypedExprNode::ExprStmt { expr: effect, body } => {
            let _ = drop_expr_stmts(*effect);
            drop_expr_stmts(*body)
        }
        // A surviving `Feed`/`Define` is reported by `assert_no_defer_residue`,
        // which runs next and does not look inside it, so its value is left as it is.
        TypedExprNode::Feed { .. } | TypedExprNode::Define { .. } => expr,
        TypedExprNode::Defer
        | TypedExprNode::Lit(_)
        | TypedExprNode::Var(_)
        | TypedExprNode::Builtin(_)
        | TypedExprNode::Proj(_)
        | TypedExprNode::Source(..)
        | TypedExprNode::LoadFrom(_)
        | TypedExprNode::Reading(_)
        | TypedExprNode::Apply { .. }
        | TypedExprNode::Cast { .. }
        | TypedExprNode::BinOp { .. }
        | TypedExprNode::UnaryOp(..)
        | TypedExprNode::Lambda { .. }
        | TypedExprNode::Aggregate { .. }
        | TypedExprNode::Let { .. }
        | TypedExprNode::List(_)
        | TypedExprNode::Tuple(_)
        | TypedExprNode::Arguments(_)
        | TypedExprNode::Record(_)
        | TypedExprNode::Case { .. }
        | TypedExprNode::VariantCtor { .. }
        | TypedExprNode::NominalCtor { .. }
        | TypedExprNode::LetRec { .. }
        | TypedExprNode::Compose(_)
        | TypedExprNode::Copair(_)
        | TypedExprNode::DisjointJoin(_)
        | TypedExprNode::Realized { .. } => {
            expr.map_children(drop_expr_stmts);
            expr
        }
    }
}

/// Confirm that no `Defer`/`Feed`/`Define` nodes remain after channelize, and
/// report the first one left at itself.
fn assert_no_defer_residue(expr: &Expr) -> Result<(), Located<DeferError>> {
    match &expr.node {
        TypedExprNode::Member { .. } => {
            unreachable!("a Member reached channelize; it stands only in a refinement predicate")
        }
        TypedExprNode::Raise { .. } | TypedExprNode::Try { .. } => unreachable!(
            "a Raise or Try reached channelize; exception elimination removes every one"
        ),
        TypedExprNode::Borrow(_) => unreachable!("a borrow reached channelization"),
        TypedExprNode::Comprehension { .. } => {
            unreachable!(
                "a Comprehension reached channelize; the comprehension phase eliminates it"
            )
        }
        TypedExprNode::DefGroup { .. } => {
            unreachable!("a DefGroup reached channelize; inference rewrites it into `Let`s")
        }
        TypedExprNode::Method { .. } | TypedExprNode::TraitFn { .. } => {
            unreachable!("a Method or TraitFn reached channelize; inference resolves every one")
        }
        TypedExprNode::LetType { .. } => {
            unreachable!("uniquify removes every `LetType`")
        }
        TypedExprNode::Run { .. } => unreachable!("linking expands every `Run`"),
        TypedExprNode::Abstract => unreachable!(
            "the linked program holds no `Abstract`: each run binds its module's parameters"
        ),
        // `mut_elim::run` (before channelize) eliminates every mutable variable
        // introduction, so this arm is unreachable in the production pipeline.
        TypedExprNode::MutDecl { .. } => {
            unreachable!("a MutDecl reached channelize; mut_elim must have eliminated it")
        }
        TypedExprNode::Transact { .. } => {
            unreachable!("channelize: Transact is born by recognition, after this pass")
        }
        // `mut_elim::run` eliminates every `For`/`MutWrite` marker and
        // `transact_phase::run` every `Begin`, both before channelize.
        TypedExprNode::For { .. }
        | TypedExprNode::MutWrite { .. }
        | TypedExprNode::Begin { .. } => {
            unreachable!(
                "a For/MutWrite/Begin reached channelize; mut_elim and transact_phase must have \
                 eliminated it"
            )
        }
        TypedExprNode::Error => crate::unexpected_error_node!(),
        TypedExprNode::Defer => Err(Located::new(
            DeferError::UnboundDeferPlace(Name::from("<defer>")),
            expr.node_id,
        )),
        TypedExprNode::Feed { name, .. } | TypedExprNode::Define { name, .. } => Err(Located::new(
            DeferError::UnboundDeferPlace(name.clone()),
            expr.node_id,
        )),
        // Children in `walk_children` order, stopping at the first residue.
        TypedExprNode::Lit(_)
        | TypedExprNode::Var(_)
        | TypedExprNode::Builtin(_)
        | TypedExprNode::Proj(_)
        | TypedExprNode::Source(..)
        | TypedExprNode::LoadFrom(_)
        | TypedExprNode::Reading(_)
        | TypedExprNode::Apply { .. }
        | TypedExprNode::Cast { .. }
        | TypedExprNode::BinOp { .. }
        | TypedExprNode::UnaryOp(..)
        | TypedExprNode::Lambda { .. }
        | TypedExprNode::Aggregate { .. }
        | TypedExprNode::Let { .. }
        | TypedExprNode::List(_)
        | TypedExprNode::Tuple(_)
        | TypedExprNode::Arguments(_)
        | TypedExprNode::Record(_)
        | TypedExprNode::Case { .. }
        | TypedExprNode::VariantCtor { .. }
        | TypedExprNode::NominalCtor { .. }
        | TypedExprNode::LetRec { .. }
        | TypedExprNode::Compose(_)
        | TypedExprNode::Copair(_)
        | TypedExprNode::DisjointJoin(_)
        | TypedExprNode::Realized { .. }
        | TypedExprNode::ExprStmt { .. } => {
            let mut result = Ok(());
            expr.walk_children(|child| {
                if result.is_ok() {
                    result = assert_no_defer_residue(child);
                }
            });
            result
        }
    }
}

/// Recursively walk `expr`, looking for `let d = Defer in body` bindings.
///
/// When found, collects the cluster of consecutive defers and processes it via
/// [`channelize_cluster`].  All other nodes are recursed into structurally.
fn channelize_expr(expr: Expr, ctx: &mut ChannelizeCtx) -> Result<Expr, Located<DeferError>> {
    // One stack frame per node over the whole tree; grow on demand, as the other
    // pass-level walks do. A node rebuilt over channelized children does what they do.
    crate::util::ensure_sufficient_stack(|| channelize_inner(expr, ctx))
        .map(Expr::absorbing_children_capabilities)
}

fn channelize_inner(expr: Expr, ctx: &mut ChannelizeCtx) -> Result<Expr, Located<DeferError>> {
    if matches!(expr.node, TypedExprNode::Error) {
        crate::unexpected_error_node!();
    }
    let TypedExpr {
        node,
        ty,
        user_annotation,
        capabilities,
        own_capabilities,
        node_id,
        site,
    } = expr;
    match node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } if matches!(bound_expr.node, TypedExprNode::Defer) => {
            // Collect the entire cluster of consecutive `let d_i = Defer`
            // bindings so their channels bind as one letrec group, each in
            // scope of the others: cross-defer channel references like
            // `define(x, y)` then resolve in either direction.
            //
            // Stripping one defer at a time and stacking the bindings in
            // processing order breaks for at least one of `x ≪= y; y ≪=
            // [0,1]` (where x depends on y) or `x ≪= [0,1]; y ≪= x`
            // (where y depends on x) — the wrap site doesn't know which.
            // Alongside the term names, capture each defer's *channel-domain
            // name* off its recorded place type — the name consumer types
            // carry, which the cluster's domain recording keys on (it differs
            // from the term name for a specialization clone).
            // And each defer's element type, which types the union of its feeds.
            let mut chan_names: HashMap<Name, Name> = HashMap::new();
            let mut elements: HashMap<Name, Type> = HashMap::new();
            let mut record =
                |name: &Name, place_tys: [&Type; 2], decl: NodeId, ctx: &mut ChannelizeCtx| {
                    if let Some((n, _)) = place_tys.iter().find_map(|ty| channel_domain(ty))
                        && (n == *name || !ctx.defers.contains(&n))
                    {
                        chan_names.insert(name.clone(), n);
                    }
                    ctx.defer_decls.insert(name.clone(), decl);
                    if let Some(element) = place_tys.iter().find_map(|ty| place_element(ty)) {
                        elements.insert(name.clone(), element);
                    }
                };
            record(&binding.name, [&binding.ty, &bound_expr.ty], node_id, ctx);
            // Each defer binder with its occurrence, which its channel's binder in the
            // cluster's group keeps.
            let mut defer_names = vec![(binding.name, binding.occurrence)];
            let mut current_body = *body;
            loop {
                let cur_let_id = current_body.node_id;
                match current_body.node {
                    TypedExprNode::Let {
                        binding: b,
                        bound_expr: be,
                        body: inner,
                    } if matches!(be.node, TypedExprNode::Defer) => {
                        record(&b.name, [&b.ty, &be.ty], cur_let_id, ctx);
                        defer_names.push((b.name, b.occurrence));
                        current_body = *inner;
                    }
                    _ => break,
                }
            }
            // Recurse into the body first to handle any nested
            // non-clustered defers (inner `let d = Defer in ...`
            // separated from this cluster by other lets).
            let body_rewritten = channelize_expr(current_body, ctx)?;
            // The recording names the **outermost** `let d = Defer`: the cluster's
            // whole product replaces it. A cluster's inner defers are consumed too but
            // are not named, because naming them would assert they die, and a
            // defer whose place survives in a type does not.
            let _g =
                provenance::enter(node_id, "channelize.cluster", provenance::Nature::Expansion);
            channelize_cluster(defer_names, &chan_names, &elements, body_rewritten, ctx)
        }
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            // Defer-returning let-lift: `let y = (… let x = Defer in
            // body_x) in body_y` where body_x is defer-returning (ends
            // in `Var(x)`) merges the inner and outer defer scopes
            // into `let y = Defer in body_y` — the inner `x` is renamed
            // to `y` so any `Feed("x", …)` becomes `Feed("y", …)` and
            // the surrounding cluster channelization picks them up.
            //
            // This pattern arises from UDF inlining of defer-returning
            // functions: `let y = f(arg)` where f's body is `let x =
            // Defer in x` inlines to `let y = (let x = Defer in x) in
            // body_y`, and the lift collapses the two scopes.
            if is_lift_shape(&bound_expr) {
                // Read before the lift consumes the binding.
                let (outer, lvl) = channel_domain(&binding.ty)
                    .unwrap_or_else(|| (binding.name.clone(), crate::ccl::ChanLevel(0)));
                // The lift *mints*: `replace_result_var` replaces the inner
                // scope's trailing `Var` with the outer body, and any `ExprStmt`
                // prefix is rebuilt onto the lifted spine. Those products stand in
                // for this `let`, which the lift consumes, so the recording names it.
                // `Machinery` — merging two defer scopes is plumbing that undoes an
                // inlining artifact, not anything the user wrote.
                //
                // The recursion below runs outside the recording, so a nested lift
                // attributes to its own `let`.
                let lift = {
                    let _g = provenance::enter(
                        node_id,
                        "channelize.defer_lift",
                        provenance::Nature::Machinery,
                    );
                    // The lifted `let` stands for the outer one, so its binder copies the
                    // outer binder's occurrence.
                    lift_defer(
                        &binding.name,
                        binding.occurrence.duplicate(),
                        *bound_expr,
                        &body,
                    )
                };
                // The lift renames the inner defer binder to the outer name,
                // but *consumer types outside the lifted subtree* may carry
                // the inner place's rigid `ChanDom`. Record the alias so the
                // final substitution closes `chan(inner) ↦ chan(outer) ↦
                // concrete`. Both sides key on the *channel-domain names the
                // recorded place types carry* — for a specialization clone
                // these differ from the term binder names (channel identity
                // is per-instantiation, freshened at `specialize_use`), and
                // post-freshening the two scopes usually already share one
                // name, in which case no entry is needed. Term names are the
                // fallback for places whose type records no domain.
                let inner_key = lift
                    .inner_chan_dom
                    .map(|(n, _)| n)
                    .unwrap_or(lift.inner_name);
                if inner_key != outer {
                    ctx.resolved_domains
                        .push((inner_key, Type::ChanDom(outer, lvl)));
                }
                return channelize_expr(lift.expr, ctx);
            }
            // Let-of-defer-returning-let collapse: `let y = (let z =
            // E in Var(z)) in body_y` is equivalent to `let z = E in
            // body_y[y → z]`.  Surfaces a deeper `Defer` (inside E)
            // so the outer defer lift can fire on a subsequent
            // pass.  Triggered by nested UDF inlines whose ANF
            // introduced an intermediate alias.
            if let TypedExprNode::Let {
                binding: inner_binding,
                bound_expr: inner_be,
                body: inner_body,
            } = &bound_expr.node
                && is_defer_returning(inner_body, &inner_binding.name)
                && holds_defer(inner_be)
            {
                // This arm rebuilds: it copies the inner scope out of the
                // borrowed tree and splices the outer body into its tail, so the
                // collapsed `let` and both copies are new nodes standing in for
                // this `let`. Same parent and same reason as the lift above.
                let _g = provenance::enter(
                    node_id,
                    "channelize.defer_collapse",
                    provenance::Nature::Machinery,
                );
                let inner_name = inner_binding.name.clone();
                let inner_be = (**inner_be).duplicate();
                let inner_body = (**inner_body).duplicate();
                // Replace the trailing Var(inner_name) inside inner_body
                // with the outer body_y, so the inner scope's contents
                // run *before* body_y (preserving execution order).
                let spliced = replace_result_var(inner_body, *body);
                // Rename inner_name → binding.name in the spliced body
                // so the inner defer is exposed under the outer let-y
                // name for subsequent passes.
                let renamed = channelize_rename(spliced, &inner_name, &binding.name);
                // Same alias recording as the lift above — types outside this
                // subtree may carry the inner place's rigid name.
                let inner_key = channel_domain(&inner_binding.ty)
                    .map(|(n, _)| n)
                    .unwrap_or_else(|| inner_name.clone());
                let (outer, lvl) = channel_domain(&binding.ty)
                    .unwrap_or_else(|| (binding.name.clone(), crate::ccl::ChanLevel(0)));
                if inner_key != outer {
                    ctx.resolved_domains
                        .push((inner_key, Type::ChanDom(outer, lvl)));
                }
                // The collapsed `let` stands for the outer one, so its binder copies
                // the outer binder's occurrence.
                let collapsed = Expr::let_bind(
                    binding.name.clone(),
                    binding.occurrence.duplicate(),
                    inner_be,
                    renamed,
                );
                drop(_g);
                return channelize_expr(collapsed, ctx);
            }
            // Recurse first so any inner aliases / UDF-inlines get
            // resolved before we check this outer binding.
            let bound_expr = channelize_expr(*bound_expr, ctx)?;
            let body = channelize_expr(*body, ctx)?;
            // Alias inlining (`let y = Var(x) in body` → `body[y → x]`) is
            // `inline`'s job, not channelize's: `inline` unconditionally collapses
            // a bare-`Var` alias before this pass runs — post-uniquify its
            // `!is_let_bound(x)` guard always holds, since a unique `x` is never
            // re-bound in the body. So a bare-`Var` alias whose body feeds the
            // alias place must never reach here; a survivor would silently
            // mis-route `Feed(y, …)` to the wrong place. Assert that loudly in
            // debug rather than re-implementing the collapse. (The defer-*returning*
            // lifts above — `lift_defer` / the collapse — survive `inline`
            // because their bound-expr is a `let`, not a bare `Var`.)
            #[cfg(debug_assertions)]
            {
                if matches!(&bound_expr.node, TypedExprNode::Var(_)) {
                    debug_assert!(
                        !contains_feed_or_define_for(&body, &binding.name),
                        "channelize: a defer alias `let {} = <var>` with a feed for \
                         it survived inline — expected `inline` to collapse it (see \
                         module docs)",
                        binding.name
                    );
                }
            }
            Ok(TypedExpr {
                node: TypedExprNode::Let {
                    binding,
                    bound_expr: Box::new(bound_expr),
                    body: Box::new(body),
                },
                ty,
                user_annotation,
                capabilities,
                own_capabilities,
                node_id,
                site,
            })
        }
        // All other variants (Apply/BinOp/Lambda/Loop/…, leaves, and the
        // Feed/Define pass-through that gets caught by
        // [`assert_no_defer_residue`] if it survives) just recurse
        // structurally into every child.
        other => {
            let mut expr = TypedExpr {
                node: other,
                ty,
                user_annotation,
                capabilities,
                own_capabilities,
                node_id,
                site,
            };
            expr.try_map_children(|c| channelize_expr(c, ctx))?;
            Ok(expr)
        }
    }
}

/// The element type of a feed place: what one `<<` appends. It types a channel's union
/// ([`copair_type`]), and decides nothing about the channel's shape.
fn place_element(ty: &Type) -> Option<Type> {
    ty.as_feed().map(|(_, element)| element.clone())
}

/// Process a cluster of consecutive `let d_i = Defer in …` bindings.
///
/// Walks `body` once per defer to extract its feeds/defines, then binds
/// each channel as a `Feed`-kind letrec group at its first reader, readers
/// first ([`readers_first`]), so both `x ≪= y; y ≪= [0, 1]` and
/// `x ≪= [0, 1]; y ≪= x` are well scoped.
///
/// A single feed is the channel itself; multiple feeds union via
/// [`TypedExprNode::Copair`]; a `Define` value is used directly; a top-level
/// scalar feed is lifted to `Fun(Unit, T)` by the `λ __unused → V` wrap
/// inside `extract_for_defer`.
fn channelize_cluster(
    defer_names: Vec<(Name, Occurrence)>,
    chan_names: &HashMap<Name, Name>,
    elements: &HashMap<Name, Type>,
    body: Expr,
    ctx: &mut ChannelizeCtx,
) -> Result<Expr, Located<DeferError>> {
    // Extract feeds/defines for each defer.  `rewritten` accumulates the
    // body's Feed/Define replacements as we process each defer in turn.
    let mut channels: HashMap<Name, Expr> = HashMap::new();
    let recursive = recursive_values(&body);
    let spine = spine_binders(&body);
    let mut rewritten = body;
    let mut extracted = Vec::with_capacity(defer_names.len());
    for (name, _) in defer_names.iter().rev() {
        // Process innermost defer first so its feeds are picked up before
        // the outer defer's walk; the outer walk wouldn't see them anyway
        // since extract_for_defer matches by name.  Processing order is
        // not load-bearing here because each defer extracts only its own
        // feeds.
        let mut feeds = Vec::new();
        let mut define: Option<(NodeId, Expr)> = None;
        rewritten = extract_for_defer(
            rewritten,
            &Extract {
                defer_name: name,
                recursive_values: &recursive,
                spine: &spine,
            },
            &mut feeds,
            &mut define,
            false,
        )?;
        extracted.push((name, feeds, define));
    }
    let escaped = spine_after_cluster(&rewritten, defer_names.iter().map(|(name, _)| name));
    let reads: Vec<HashSet<Name>> = extracted
        .iter()
        .map(|(_, feeds, _)| {
            let mut reads = HashSet::new();
            for contribution in feeds {
                reads.extend(crate::ccl::ccl_utils::free_names(&contribution.value.value));
                reads.extend(crate::ccl::subst::type_free_vars(&contribution.value.row));
            }
            reads
        })
        .collect();
    // A channel placed at a recurrence group reads every binding it needs in place. A channel
    // of the cluster that reads it, directly or through another, is placed before it, at its
    // own first reader ([`readers_first`]), so the channel is first read where any of them is.
    // A channel reads another through the spine bindings it reads, which are copied into it
    // where it is placed above them ([`under_spine`]).
    let through_spine: Vec<HashSet<Name>> = reads
        .iter()
        .map(|reads| {
            let mut reads = reads.clone();
            for binding in escaped.iter().rev() {
                let (binders, definitions): (Vec<&Name>, Vec<&Expr>) = match binding {
                    SpineBinding::Let(b, d) => (vec![&b.name], vec![*d]),
                    SpineBinding::Group(bs) => bs.iter().map(|(b, d)| (&b.name, d)).unzip(),
                };
                if binders.iter().any(|n| reads.contains(*n)) {
                    for definition in definitions {
                        reads.extend(crate::ccl::ccl_utils::free_names(definition));
                    }
                }
            }
            reads
        })
        .collect();
    let mut at_recurrence: HashSet<Name> = HashSet::new();
    for ((name, _, _), channel_reads) in extracted.iter().zip(&reads) {
        let mut readers: HashSet<&Name> = HashSet::from([*name]);
        loop {
            let more: Vec<&Name> = extracted
                .iter()
                .zip(&through_spine)
                .filter(|((reader, _, _), r)| {
                    !readers.contains(reader) && readers.iter().any(|n| r.contains(*n))
                })
                .map(|((reader, _, _), _)| *reader)
                .collect();
            if more.is_empty() {
                break;
            }
            readers.extend(more);
        }
        if recurrence_placement(name, &readers, channel_reads.clone(), &rewritten)
            .map_err(|e| ctx.at_declaration(e))?
            .is_some()
        {
            at_recurrence.insert((*name).clone());
        }
    }
    for (name, feeds, define) in extracted {
        let feeds = if at_recurrence.contains(name) {
            feeds
        } else {
            feeds
                .into_iter()
                .map(|contribution| under_spine(contribution, &escaped))
                .collect()
        };
        let (shared, feeds) = share_out(feeds);
        let (sites, feeds): (Vec<_>, Vec<Expr>) = feeds
            .into_iter()
            .map(
                |Contribution {
                     value,
                     levels,
                     feed,
                     role,
                 }| {
                    let Role::Fed(site) = role else {
                        unreachable!("`share_out` leaves the contributions of feeds alone")
                    };
                    // Keying the contribution by the tuple of its positions is still building
                    // what its `Feed` became.
                    let _g =
                        provenance::enter(feed, "channelize.feed", provenance::Nature::Expansion);
                    (site, key_by_positions(value.value, levels))
                },
            )
            .unzip();
        let channel = match (feeds.is_empty(), define) {
            (true, None) if ctx.required.contains(name) => {
                return Err(ctx.at_declaration(DeferError::NoFeedOrDefine(name.clone())));
            }
            (true, None) => empty_channel(name, elements.get(name), ctx)?,
            (true, Some((_, d))) => d,
            // Each step's shared value is bound once, around the contributions that read it.
            (false, None) => shared.into_iter().rev().fold(
                combine_feed_values(feeds, &sites, elements.get(name)),
                |channel, shared| shared.around(channel),
            ),
            (false, Some((define_id, _))) => {
                return Err(Located::new(
                    DeferError::FeedsAndDefinesMixed(name.clone()),
                    define_id,
                ));
            }
        };
        channels.insert(name.clone(), channel);
    }
    // Record each channel's concrete domain under its nominal name — the
    // *channel-domain name off the defer's place type* (`chan_names`), not
    // the term binder name: a specialization clone's binder is uid-shared
    // across specializations while its place type carries the per-instantiation
    // freshened name consumer types reference. The domain comes off the
    // assembled channel's constructed type (`Fun`), or — for an alias channel
    // that is itself a defer read (`x <<= y` leaves `Var(y) : feed(…)`) — off
    // the read's place type, whose domain is the referenced channel's own
    // `ChanDom` (closed later).
    for (name, _) in &defer_names {
        if let Some(ch) = channels.get(name) {
            let key = chan_names
                .get(name)
                .cloned()
                .unwrap_or_else(|| name.clone());
            // A non-function channel type records no domain; any consumer
            // still holding its `ChanDom` surfaces at the debug residue
            // assert / strict wall.
            if let Some(dom) = ch.ty.read_view().domain() {
                if let Some(k) = ch.ty.fun_kind() {
                    ctx.channel_kinds.push((key.clone(), k.clone()));
                }
                ctx.resolved_domains.push((key, dom));
            }
        }
    }
    // Uniquification runs before channelization, so a channel's captured free
    // variable is never shadowed by a `Let` on the wrap-to-feed spine (a body
    // binder and a captured outer variable never share a `uid`). Enforce that
    // invariant in debug.
    #[cfg(debug_assertions)]
    assert_no_shadowed_captures(&rewritten, &channels);
    // The letrec causality rule rejects a reference cycle among the cluster's channels:
    // channels carry no guard, so a cycle (`x <<= y; y <<= x`) has no well-founded solution,
    // the same law that governs overwrite recursion, applied by the same checker.
    let mut group: Vec<(TypedBinding, Expr)> = Vec::with_capacity(defer_names.len());
    for (name, occurrence) in defer_names {
        if let Some(channel) = channels.remove(&name) {
            group.push((
                TypedBinding {
                    parameter_mode: Default::default(),
                    name,
                    occurrence,
                    ty: channel.ty.clone(),
                    user_annotation: None,
                    transparency: BindingTransparency::Transparent,
                    site: None,
                },
                channel,
            ));
        }
    }
    if let Err(errs) = check_letrec_causal(&group) {
        let name = errs[0]
            .cycle
            .first()
            .expect("cycle names a binding")
            .clone();
        return Err(ctx.at_declaration(DeferError::MutuallyRecursiveCycle(name)));
    }
    // Each channel binds as a `Feed`-kind letrec group of its own, at its first reader
    // ([`bind_cluster_at_scope`]): the declarations a cluster shares give its channels no
    // common binding point, since one channel may read a binding the spine introduces below
    // another channel's first reader. A channel placed before every channel it reads binds
    // above it, because placement stops above a group that reads the channel being placed.
    // A channel computed from a recurrence group below its first reader is bound below the
    // group instead ([`recurrence_placement`]).
    // Where it moves is decided on the tree with the channels placed before it, which can read
    // it.
    let mut placed = rewritten;
    for channel in readers_first(group) {
        placed = if at_recurrence.contains(&channel.0.name) {
            let reads = crate::ccl::ccl_utils::free_names(&channel.1)
                .into_iter()
                .collect();
            let placement = recurrence_placement(
                &channel.0.name,
                &HashSet::from([&channel.0.name]),
                reads,
                &placed,
            )
            .map_err(|e| ctx.at_declaration(e))?
            .expect("placing other channels leaves a channel's recurrence on its spine");
            place_at_recurrence(placed, channel, &placement)
        } else {
            bind_cluster_at_scope(placed, vec![channel])
        };
    }
    Ok(placed)
}

/// Where a channel computed from a recurrence group on its spine is bound
/// ([`recurrence_placement`]).
struct Placement {
    /// A binder of the last recurrence group the channel reads, which names the group.
    group: Name,
    /// The binders of the other spine bindings that move with the channel.
    moved: HashSet<Name>,
    /// Whether the group reads the channel, so the channel joins it. Otherwise the channel is
    /// bound in a group of its own at the head of the group's body.
    joins: bool,
}

/// Where the channel `name`, which reads `reads`, is bound when it reads a recurrence group at
/// or below its first reader on `body`'s spine. Its first reader is the first spine binding that
/// reads one of `readers`: the channel and the channels that read it, which are placed before
/// it.
///
/// The channel is bound at the last such group, below it, together with the spine bindings
/// that make that possible:
///
/// - each binding below the group that the channel reads, directly or through another;
/// - each binding above the group that reads the channel, directly or through another that
///   moves. A recurrence group among them moves whole: a transaction's store that a block's
///   request reaches from a loop's step value below it, say
///   (`src/ccl/design/mutability.md`, "A loop step cut at its completions").
///
/// A binding above the group that is not among them is in scope below the group and stays
/// where it is. So does a binding below it that the channel does not read.
///
/// Where the group reads the channel, directly or through a binding that moves, the channel
/// carries values the group computes from its own history back into it: a block's request
/// computed from the value of an earlier block on the same store
/// (`src/ccl/design/mutability.md`, "A block reading another block's value"), or a loop's request
/// computed from a variable the loop writes from the block's value. The channel and the bindings
/// that move then join the group, a recurrence group that moves with each of its bindings, so
/// that each value on the cycle is computed once, in one recursion. Otherwise they are bound at
/// the head of the group's body: the channel and the bindings it reads form a group of their own,
/// and each recurrence group that moves is bound after it, with the bindings above the group that
/// follow it on the spine.
///
/// `None` where the channel reads no recurrence group at or below its first reader, which
/// leaves it to [`bind_cluster_at_scope`].
///
/// # Errors
///
/// A gap where the cycle the channel closes does not pass through exactly one transaction store:
/// [`DeferError::CycleThroughTwoRecurrences`] where it passes through two, and
/// [`DeferError::CycleThroughAnInductionLoop`] where it passes through loops' recurrences only.
fn recurrence_placement(
    name: &Name,
    readers: &HashSet<&Name>,
    reads: HashSet<Name>,
    body: &Expr,
) -> Result<Option<Placement>, DeferError> {
    let spine = spine_after_cluster(body, readers.iter().copied());
    let parts: Vec<(Vec<&Name>, Vec<&Expr>)> = spine
        .iter()
        .map(|binding| match binding {
            SpineBinding::Let(binding, definition) => (vec![&binding.name], vec![*definition]),
            SpineBinding::Group(bindings) => bindings.iter().map(|(b, d)| (&b.name, d)).unzip(),
        })
        .collect();
    let recurrence = |i: usize| match spine[i] {
        SpineBinding::Group(bindings) if crate::ccl::letrec::group_has_causal(bindings) => {
            Some(bindings)
        }
        _ => None,
    };
    // Each spine binding the channel reads, directly or through a later binding it reads.
    let mut reads = reads;
    let mut needed = vec![false; spine.len()];
    for (i, (binders, definitions)) in parts.iter().enumerate().rev() {
        if binders.iter().any(|n| reads.contains(*n)) {
            needed[i] = true;
            for definition in definitions {
                reads.extend(crate::ccl::ccl_utils::free_names(definition));
            }
        }
    }
    let Some(group) = (0..spine.len())
        .rev()
        .find(|&i| needed[i] && recurrence(i).is_some())
    else {
        return Ok(None);
    };
    let reads_moving = |definitions: &[&Expr], moving: &HashSet<&Name>| {
        definitions.iter().any(|definition| {
            !crate::ccl::free_names::among(
                moving.iter().copied(),
                definition,
                crate::ccl::free_names::EVERY_READ,
            )
            .is_empty()
        })
    };
    // The bindings above the group that read the channel, directly or through one of them.
    let mut moving: HashSet<&Name> = readers.clone();
    let mut above = Vec::new();
    for (i, (binders, definitions)) in parts.iter().enumerate().take(group) {
        if reads_moving(definitions, &moving) {
            moving.extend(binders.iter().copied());
            above.push(i);
        }
    }
    let joins = reads_moving(&parts[group].1, &moving);
    // The transaction stores on the cycle the channel closes: the group's and those of the
    // recurrence groups that move.
    let stores = above
        .iter()
        .chain([&group])
        .filter(|&&i| recurrence(i).is_some_and(crate::ccl::letrec::is_txn_group))
        .count();
    if joins && stores > 1 {
        return Err(DeferError::CycleThroughTwoRecurrences(name.clone()));
    }
    if joins && stores == 0 {
        return Err(DeferError::CycleThroughAnInductionLoop(name.clone()));
    }
    let below = (group + 1..spine.len()).filter(|&i| needed[i]);
    let moved = above
        .into_iter()
        .chain(below)
        .flat_map(|i| parts[i].0.iter().map(|n| (*n).clone()))
        .collect();
    Ok(Some(Placement {
        group: parts[group].0[0].clone(),
        moved,
        joins,
    }))
}

/// `body` with the channel `channel` bound where `placement` says, together with the spine
/// bindings `placement` moves, which leave their places on the spine.
fn place_at_recurrence(body: Expr, channel: (TypedBinding, Expr), placement: &Placement) -> Expr {
    let mut taken = Vec::new();
    place_at_recurrence_in(body, &mut Some(channel), placement, &mut taken)
}

/// A spine binding above the group that moves with a channel ([`place_at_recurrence`]).
enum Moved {
    Let(Box<(TypedBinding, Expr)>),
    Group(Vec<(TypedBinding, Expr)>),
}

impl Moved {
    fn into_bindings(self) -> Vec<(TypedBinding, Expr)> {
        match self {
            Moved::Let(binding) => vec![*binding],
            Moved::Group(bindings) => bindings,
        }
    }
}

/// [`place_at_recurrence`] at one node of the spine, with the channel still to bind in
/// `channel` and the moved bindings met above the group in `taken`.
fn place_at_recurrence_in(
    expr: Expr,
    channel: &mut Option<(TypedBinding, Expr)>,
    placement: &Placement,
    taken: &mut Vec<Moved>,
) -> Expr {
    let moved = &placement.moved;
    let mut expr = expr;
    match expr.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } if moved.contains(&binding.name) => {
            taken.push(Moved::Let(Box::new((binding, *bound_expr))));
            place_at_recurrence_in(*body, channel, placement, taken)
        }
        TypedExprNode::LetRec { mut bindings, body }
            if bindings.iter().any(|(b, _)| b.name == placement.group) =>
        {
            let mut above = std::mem::take(taken);
            let mut below = Vec::new();
            let body = take_moved(*body, moved, &mut below);
            let channel = channel.take().expect("one group places the channel");
            let body = if placement.joins {
                bindings.extend(above.into_iter().flat_map(Moved::into_bindings));
                bindings.extend(below);
                bindings.push(channel);
                body
            } else {
                // The bindings from the first recurrence group that moves on read the channel
                // through it, so they follow the channel's group, each where it stood.
                let first_group = above
                    .iter()
                    .position(|m| matches!(m, Moved::Group(_)))
                    .unwrap_or(above.len());
                let after = above.split_off(first_group);
                let body = after.into_iter().rev().fold(body, |body, m| match m {
                    Moved::Let(binding) => {
                        let (b, e) = *binding;
                        Expr::let_in(b, e, body)
                    }
                    Moved::Group(group) => {
                        let ty = body.ty.clone();
                        Expr::letrec(group, body)
                            .with_ty(ty)
                            .absorbing_children_capabilities()
                    }
                });
                let mut placed: Vec<_> = above.into_iter().flat_map(Moved::into_bindings).collect();
                placed.extend(below);
                placed.push(channel);
                emit_cluster_letrec(body, placed).absorbing_children_capabilities()
            };
            expr.node = TypedExprNode::LetRec {
                bindings,
                body: Box::new(body),
            };
            expr.absorbing_children_capabilities()
        }
        TypedExprNode::LetRec { bindings, body }
            if bindings.iter().any(|(b, _)| moved.contains(&b.name)) =>
        {
            assert!(
                bindings.iter().all(|(b, _)| moved.contains(&b.name)),
                "a group moves whole or not at all"
            );
            taken.push(Moved::Group(bindings));
            place_at_recurrence_in(*body, channel, placement, taken)
        }
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            expr.node = TypedExprNode::Let {
                binding,
                bound_expr,
                body: Box::new(place_at_recurrence_in(*body, channel, placement, taken)),
            };
            expr.absorbing_children_capabilities()
        }
        TypedExprNode::LetRec { bindings, body } => {
            expr.node = TypedExprNode::LetRec {
                bindings,
                body: Box::new(place_at_recurrence_in(*body, channel, placement, taken)),
            };
            expr.absorbing_children_capabilities()
        }
        TypedExprNode::ExprStmt { expr: e, body } => {
            expr.node = TypedExprNode::ExprStmt {
                expr: e,
                body: Box::new(place_at_recurrence_in(*body, channel, placement, taken)),
            };
            expr.absorbing_children_capabilities()
        }
        _ => unreachable!("`recurrence_placement` found the group on the spine"),
    }
}

/// `expr` less the spine bindings whose binders are among `moved`, which are appended to
/// `taken` in spine order.
fn take_moved(expr: Expr, moved: &HashSet<Name>, taken: &mut Vec<(TypedBinding, Expr)>) -> Expr {
    let mut expr = expr;
    match expr.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } if moved.contains(&binding.name) => {
            taken.push((binding, *bound_expr));
            take_moved(*body, moved, taken)
        }
        TypedExprNode::LetRec { bindings, body }
            if bindings.iter().any(|(b, _)| moved.contains(&b.name)) =>
        {
            assert!(
                bindings.iter().all(|(b, _)| moved.contains(&b.name)),
                "a group joins a recurrence whole or not at all"
            );
            taken.extend(bindings);
            take_moved(*body, moved, taken)
        }
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            expr.node = TypedExprNode::Let {
                binding,
                bound_expr,
                body: Box::new(take_moved(*body, moved, taken)),
            };
            expr.absorbing_children_capabilities()
        }
        TypedExprNode::LetRec { bindings, body } => {
            expr.node = TypedExprNode::LetRec {
                bindings,
                body: Box::new(take_moved(*body, moved, taken)),
            };
            expr.absorbing_children_capabilities()
        }
        TypedExprNode::ExprStmt { expr: e, body } => {
            expr.node = TypedExprNode::ExprStmt {
                expr: e,
                body: Box::new(take_moved(*body, moved, taken)),
            };
            expr.absorbing_children_capabilities()
        }
        node => {
            expr.node = node;
            expr
        }
    }
}

/// `channels` ordered so that each comes after every channel that reads it. The causality check
/// leaves the references among them acyclic ([`check_letrec_causal`]).
fn readers_first(mut channels: Vec<(TypedBinding, Expr)>) -> Vec<(TypedBinding, Expr)> {
    let mut ordered = Vec::with_capacity(channels.len());
    while !channels.is_empty() {
        let unread = (0..channels.len())
            .find(|&i| {
                let name = &channels[i].0.name;
                !channels.iter().enumerate().any(|(j, (_, channel))| {
                    j != i && reads_cluster(channel, std::iter::once(name))
                })
            })
            .expect("the causality check leaves the channels' references acyclic");
        ordered.push(channels.remove(unread));
    }
    ordered
}

/// Debug invariant: channelization relies on **Barendregt uniqueness**
/// (`uniquify` runs before it), so a channel's captured free variable is never
/// rebound by a `Let` on the wrap-to-feed spine — a body binder and a captured
/// outer variable never share a `uid`, so a channel bound in the emitted
/// letrec group can't be shadow-captured. (A channel legitimately referencing a body-*internal*
/// binding — e.g. an accumulator — is excluded: such a name is bound in
/// `body`, hence not free in it, so it never lands in the checked set.) A
/// violation would mean a duplicate binder `uid` reached channelization (e.g. an
/// un-freshened `inline` duplication); catch it loudly here rather than silently
/// mis-scoping a channel.
#[cfg(debug_assertions)]
fn assert_no_shadowed_captures(body: &Expr, channels: &HashMap<Name, Expr>) {
    // Scope-aware in types too: a node's type stands where the node does, so a dependent
    // type under a `let` names the `let`'s binder without capturing it.
    let channel_fvs: std::collections::BTreeSet<Name> = channels
        .values()
        .flat_map(crate::ccl::ccl_utils::free_names)
        .collect();
    let body_fvs = crate::ccl::ccl_utils::free_names(body);
    let protected: HashSet<Name> = channel_fvs.intersection(&body_fvs).cloned().collect();
    // An opaque binder, a mutable variable's read, is named by the types lifted past it
    // rather than discharged (`crate::ccl::BindingTransparency`), so a channel's type naming
    // one is the reference the design admits outside its scope, not a capture. Only a read
    // of it in a channel's term is.
    let read: HashSet<Name> = channels
        .values()
        .flat_map(crate::ccl::ccl_utils::free_names_in_value)
        .collect();
    fn walk(e: &Expr, protected: &HashSet<Name>, read: &HashSet<Name>) {
        if let TypedExprNode::Let { binding, .. } = &e.node {
            let captured = match binding.transparency {
                BindingTransparency::Opaque => read.contains(&binding.name),
                BindingTransparency::Transparent => protected.contains(&binding.name),
            };
            debug_assert!(
                !captured,
                "channelize: body binding `{}` shadows a channel-captured free \
                 variable — uniquification invariant violated (see module docs)",
                binding.name
            );
        }
        e.walk_children(|c| walk(c, protected, read));
    }
    walk(body, &protected, &read);
}

/// The names bound on the spine of `body`, the scope a cluster's declarations open: each
/// `let` and `letrec` group reached from it through `let`, `letrec` and statement bodies. The
/// cluster's channels are bound on this spine ([`bind_cluster_at_scope`]).
fn spine_binders(body: &Expr) -> HashSet<Name> {
    let mut names = HashSet::new();
    let mut at = body;
    loop {
        match &at.node {
            TypedExprNode::Let { binding, body, .. } => {
                names.insert(binding.name.clone());
                at = body;
            }
            TypedExprNode::LetRec { bindings, body } => {
                names.extend(bindings.iter().map(|(b, _)| b.name.clone()));
                at = body;
            }
            TypedExprNode::ExprStmt { body, .. } => at = body,
            _ => return names,
        }
    }
}

/// A binding on a cluster's spine ([`spine_binders`]).
enum SpineBinding<'a> {
    Let(&'a TypedBinding, &'a Expr),
    Group(&'a [(TypedBinding, Expr)]),
}

/// The bindings on `body`'s spine that the cluster's channels are bound above
/// ([`bind_cluster_at_scope`]): the first whose definition reads a channel of `cluster`, and
/// each one after it. A channel escapes their scopes.
fn spine_after_cluster<'a, 'n>(
    body: &'a Expr,
    cluster: impl Iterator<Item = &'n Name> + Clone,
) -> Vec<SpineBinding<'a>> {
    let mut after = Vec::new();
    let mut at = body;
    loop {
        match &at.node {
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                if !after.is_empty() || reads_cluster(bound_expr, cluster.clone()) {
                    after.push(SpineBinding::Let(binding, bound_expr));
                }
                at = body;
            }
            TypedExprNode::LetRec { bindings, body } => {
                if !after.is_empty()
                    || bindings
                        .iter()
                        .any(|(_, def)| reads_cluster(def, cluster.clone()))
                {
                    after.push(SpineBinding::Group(bindings));
                }
                at = body;
            }
            TypedExprNode::ExprStmt { body, .. } => at = body,
            _ => return after,
        }
    }
}

/// Whether `definition`, of a binding on a cluster's spine, reads a channel of `cluster`, so
/// the cluster is bound above the binding.
fn reads_cluster<'n>(definition: &Expr, cluster: impl Iterator<Item = &'n Name>) -> bool {
    !crate::ccl::free_names::among(cluster, definition, crate::ccl::free_names::EVERY_READ)
        .is_empty()
}

/// `contribution` under copies of the spine bindings its channel escapes
/// ([`spine_after_cluster`]) that it reads, the innermost first, so that a binding it reads
/// through another is copied too. A binding the channel is bound under is not copied: the
/// channel reads it where it stands, and a copy would rebind the name for every type in the
/// contribution, a read's of a variable bound outside it among them.
fn under_spine(mut contribution: Contribution, escaped: &[SpineBinding]) -> Contribution {
    for binding in escaped.iter().rev() {
        match binding {
            SpineBinding::Let(binding, definition) => contribution.bind_let(binding, definition),
            SpineBinding::Group(bindings) => contribution.bind_group(bindings),
        }
    }
    contribution
}

/// A loop step's shared value, bound where its feeds' contributions are assembled
/// ([`share_out`]).
struct SharedBinding {
    /// The feed of the step's first slot, whose product the binding is.
    feed: NodeId,
    binding: TypedBinding,
    value: Expr,
}

impl SharedBinding {
    /// `body` under the binding.
    fn around(self, body: Expr) -> Expr {
        let _g = provenance::enter(self.feed, "channelize.feed", provenance::Nature::Expansion);
        Expr::let_in(self.binding, self.value, body)
    }
}

/// `contributions` less each loop step's shared value ([`Role::Shared`]), returned as the
/// binding its feeds' contributions read it by, at the type its value has where it is bound.
fn share_out(contributions: Vec<Contribution>) -> (Vec<SharedBinding>, Vec<Contribution>) {
    let mut bindings = Vec::new();
    let mut fed = Vec::with_capacity(contributions.len());
    for contribution in contributions {
        match contribution.role {
            Role::Shared(mut binding) => {
                binding.ty = contribution.value.value.ty.clone();
                bindings.push(SharedBinding {
                    feed: contribution.feed,
                    binding: *binding,
                    value: contribution.value.value,
                });
            }
            Role::Fed(_) => fed.push(contribution),
        }
    }
    (bindings, fed)
}

/// The contribution of the feed that reads slot `index` of `shared`, a read of a loop step's
/// shared value ([`crate::ccl::mut_elim::SharedFeeds`]), over the loop `source ≫ (λ param → …)`:
/// `shared ≫ (λ 𝑡 → 𝑡.𝑖)` for a slot holding the fed value. A slot holding the feed's tap is read
/// where the feed fires, `` shared ≫ (λ 𝑡 → 𝑡.𝑖 ▷ variant_project(`fired)) ``, over `shared`
/// restricted to the positions where the feed's condition holds, as a feed restricts its source
/// ([`restricted_contribution`]). Where the channel's type cannot state the condition, the
/// projection alone keeps those positions, as a gated contribution does ([`gated_contribution`]).
///
/// A slot under loops of the step holds a collection per level, which the contribution reads
/// as a generator per level ([`crate::ccl::feed_nest::as_generators`]): every level of a
/// contribution is a loop.
#[allow(clippy::too_many_arguments)]
fn slot_contribution(
    shared: &FeedValue,
    index: usize,
    slot: &crate::ccl::mut_elim::StepSlot,
    source: &Expr,
    param: &TypedBinding,
    position: Option<&Name>,
    cx: &Extract<'_>,
    feed: NodeId,
) -> Result<FeedValue, Located<DeferError>> {
    let reads_iteration = crate::ccl::subst::type_free_vars(&slot.row).contains(&param.name);
    let slots_read_position = matches!(
        shared.value.ty.peel_refinements(),
        Type::Fun { binder: crate::ccl::FunBinder::Whole(position), codomain, .. }
            if crate::ccl::subst::codomain_depends_on(position, codomain)
    );
    let refinement = match &slot.condition {
        None => None,
        Some(condition) => {
            let restriction =
                domain_restriction(source, param, position, condition, reads_iteration, cx);
            if restriction.is_none() && (reads_iteration || slots_read_position) {
                return Err(Located::new(
                    DeferError::GatedValueReadsItsIteration(cx.defer_name.clone()),
                    feed,
                ));
            }
            restriction
        }
    };
    // `𝑡.𝑖`, or the value its tap holds, at `tuple`, whose row is `rows`.
    let project = |tuple: Expr, rows: &Type| -> FeedValue {
        let component = |t: &Type| match t.peel_refinements() {
            Type::Tuple(components) => components[index].clone(),
            other => unreachable!("a step's shared value holds a tuple of slots, not `{other}`"),
        };
        let slot_ty = component(&tuple.ty);
        let proj = Expr::proj_index(index).with_ty(Type::fun(tuple.ty.clone(), slot_ty.clone()));
        let read = Expr::apply(tuple, proj).with_ty(slot_ty);
        let read = if slot.condition.is_some() {
            FeedValue::new(
                Expr::apply(read, crate::ccl::ccl_utils::fired_project(slot.row.clone()))
                    .with_ty(slot.row.clone()),
                slot.row.clone(),
            )
        } else {
            FeedValue::new(read, component(rows))
        };
        crate::ccl::feed_nest::as_generators(read, slot.levels)
    };
    let mut collection = shared.value.duplicate();
    if slots_read_position {
        // The projection binds the position, which the slots' type reads.
        let domain = collection
            .ty
            .read_view()
            .domain()
            .expect("a step's shared value is a collection");
        let domain = match &refinement {
            Some(refinement) => {
                crate::ccl::ccl_utils::refine_with_bare(domain, &refinement.predicate)
            }
            None => domain,
        };
        let at = crate::ccl::mut_elim::binding(Name::fresh("__at"), domain);
        let exemplar = collection.ty.clone();
        let tuple = FeedValue::new(collection, shared.row.clone())
            .apply_to(Expr::var(&at.name).with_ty(at.ty.clone()));
        let t = crate::ccl::mut_elim::binding(Name::fresh("__slots"), tuple.value.ty.clone());
        let body = project(Expr::var(&t.name).with_ty(t.ty.clone()), &tuple.row);
        return Ok(body
            .lambda(&t, None)
            .apply_to(tuple.value)
            .lambda(&at, Some(&exemplar)));
    }
    if let Some(refinement) = refinement {
        refine_source_domain(&mut collection, refinement);
    }
    let items = shared
        .value
        .ty
        .read_view()
        .codomain()
        .expect("a step's shared value is a collection");
    let t = crate::ccl::mut_elim::binding(Name::fresh("__slots"), items.clone());
    let rows = shared
        .row
        .read_view()
        .codomain()
        .expect("a step's shared value's row is a collection");
    Ok(project(Expr::var(&t.name).with_ty(items), &rows)
        .lambda(&t, None)
        .after(vec![collection]))
}

/// Walk `expr` through `Let` / `ExprStmt` bodies to the scope where the
/// letrec group of `group`'s channels belongs, then emit it there
/// ([`emit_cluster_letrec`]). The bindings land at the body's
/// terminal, *or* earlier — just above the first `Let` or `LetRec` whose bound
/// expression references one of the channels — so a cross-referencing defer is
/// always bound before its use (the cross-cluster case in the module docs).
///
/// There is no shadow α-renaming: uniquification guarantees a channel's captured
/// free variable is never rebound on this spine
/// ([`assert_no_shadowed_captures`] checks it in debug).
fn bind_cluster_at_scope(expr: Expr, group: Vec<(TypedBinding, Expr)>) -> Expr {
    // Each node the group is placed under does what its channels do.
    bind_cluster_at_scope_in(expr, group).absorbing_children_capabilities()
}

/// [`bind_cluster_at_scope`] at one node.
fn bind_cluster_at_scope_in(expr: Expr, group: Vec<(TypedBinding, Expr)>) -> Expr {
    let TypedExpr {
        node,
        ty,
        user_annotation,
        capabilities,
        own_capabilities,
        node_id,
        site,
    } = expr;
    match node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            // If this Let's `bound_expr` references any of the cluster's binding
            // names, emit the cluster's bindings *here* (before this Let) rather
            // than continuing to the body's terminal — otherwise the cluster
            // binding would be lexically after the reference and unbound at its
            // use site.
            //
            // Triggered most commonly when an *inner* cluster's processing left a
            // `let y = Var(x)` in the chain (`y`'s channel was `Var(x)` of an
            // outer defer) and the outer cluster's wrap now needs to put
            // `let x = …` before that `let y`. See `test_feed_and_define_operators`
            // cases 10–11 for the cross-cluster-references-through-intervening-let
            // pattern this targets.
            if reads_cluster(&bound_expr, group.iter().map(|(b, _)| &b.name)) {
                let original_let = TypedExpr {
                    node: TypedExprNode::Let {
                        binding,
                        bound_expr,
                        body,
                    },
                    ty,
                    user_annotation,
                    capabilities,
                    own_capabilities,
                    node_id,
                    site,
                };
                return emit_cluster_letrec(original_let, group);
            }
            TypedExpr {
                node: TypedExprNode::Let {
                    binding,
                    bound_expr,
                    body: Box::new(bind_cluster_at_scope(*body, group)),
                },
                ty,
                user_annotation,
                capabilities,
                own_capabilities,
                node_id,
                site,
            }
        }
        TypedExprNode::ExprStmt { expr: e, body } => TypedExpr {
            node: TypedExprNode::ExprStmt {
                expr: e,
                body: Box::new(bind_cluster_at_scope(*body, group)),
            },
            ty,
            user_annotation,
            capabilities,
            own_capabilities,
            node_id,
            site,
        },
        // A letrec's continuation is the scope its trailing reads live in, and
        // a channel assembled from the group's taps (`__hist ≫ .__to_<feed>`)
        // *captures a group binder* — so the cluster must bind BELOW the
        // group, inside its body, or the capture dangles. (Emitting above is
        // required only in the inverse case — a group binding referencing a
        // channel name — mirroring the `Let` bound-expression guard.)
        TypedExprNode::LetRec { bindings, body } => {
            let group_references_cluster = bindings
                .iter()
                .any(|(_, def)| reads_cluster(def, group.iter().map(|(b, _)| &b.name)));
            if group_references_cluster {
                let original = TypedExpr {
                    node: TypedExprNode::LetRec { bindings, body },
                    ty,
                    user_annotation,
                    capabilities,
                    own_capabilities,
                    node_id,
                    site,
                };
                return emit_cluster_letrec(original, group);
            }
            TypedExpr {
                node: TypedExprNode::LetRec {
                    bindings,
                    body: Box::new(bind_cluster_at_scope(*body, group)),
                },
                ty,
                user_annotation,
                capabilities,
                own_capabilities,
                node_id,
                site,
            }
        }
        other => {
            let terminal = TypedExpr {
                node: other,
                ty,
                user_annotation,
                capabilities,
                own_capabilities,
                node_id,
                site,
            };
            emit_cluster_letrec(terminal, group)
        }
    }
}

/// Wrap `inner` in the **`Feed`-kind letrec group** `group`. Recognition
/// flattens the (causality-checked, therefore acyclic) group to plain `let`s
/// for planning. An alias channel (`x <<= y`) leaves its binding typed by the
/// read's place type, whose rigid `ChanDom` the final [`erase_chan_domains`]
/// substitution closes.
fn emit_cluster_letrec(inner: Expr, group: Vec<(TypedBinding, Expr)>) -> Expr {
    if group.is_empty() {
        return inner;
    }
    let ty = inner.ty.clone();
    // A freshly-minted cluster `LetRec` — not a rebuild of an input node, so it
    // draws a fresh `NodeId` through the canonical `Expr::new` constructor.
    let mut cluster = Expr::new(TypedExprNode::LetRec {
        bindings: group,
        body: Box::new(inner),
    });
    cluster.ty = ty;
    cluster
}

/// Collect every defer-target name referenced by a `Feed`/`Define`
/// node in `expr`, respecting `Let`/`Lambda` shadowing on the term
/// spine, returned in deterministic (sorted) order.
///
/// [`loop_contributions`] takes the contributions of a loop with no accumulator one deferred collection
/// at a time, in this order.
fn collect_feed_target_names(expr: &Expr) -> Vec<Name> {
    fn rec(expr: &Expr, bound: &mut Vec<Name>, out: &mut HashSet<Name>) {
        match &expr.node {
            TypedExprNode::Member { .. } => {
                unreachable!(
                    "a Member reached channelize; it stands only in a refinement predicate"
                )
            }
            TypedExprNode::Raise { .. } | TypedExprNode::Try { .. } => unreachable!(
                "a Raise or Try reached channelize; exception elimination removes every one"
            ),
            TypedExprNode::Borrow(_) => unreachable!("a borrow reached channelization"),
            TypedExprNode::Comprehension { .. } => unreachable!(
                "a Comprehension reached channelize; the comprehension phase eliminates it"
            ),
            TypedExprNode::DefGroup { .. } => {
                unreachable!("a DefGroup reached channelize; inference rewrites it into `Let`s")
            }
            TypedExprNode::MutDecl { .. } => {
                unreachable!("a MutDecl reached channelize; mut_elim must have eliminated it")
            }
            TypedExprNode::Method { .. } | TypedExprNode::TraitFn { .. } => {
                unreachable!("a Method or TraitFn reached channelize; inference resolves every one")
            }
            TypedExprNode::LetType { .. } => unreachable!("uniquify removes every `LetType`"),
            TypedExprNode::Run { .. } => unreachable!("linking expands every `Run`"),
            TypedExprNode::Abstract => unreachable!(
                "the linked program holds no `Abstract`: each run binds its module's parameters"
            ),
            TypedExprNode::Feed {
                name_occurrence: _,
                name,
                value,
                row: _,
                site: _,
            }
            | TypedExprNode::Define {
                name_occurrence: _,
                name,
                value,
            } => {
                if !bound.iter().any(|b| b == name) {
                    out.insert(name.clone());
                }
                rec(value, bound, out);
            }
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                rec(bound_expr, bound, out);
                bound.push(binding.name.clone());
                rec(body, bound, out);
                bound.pop();
            }
            TypedExprNode::Lambda { params, body } => {
                let base = bound.len();
                bound.extend(params.iter().map(|p| p.name.clone()));
                rec(body, bound, out);
                bound.truncate(base);
            }
            TypedExprNode::Apply { function, argument } => {
                rec(function, bound, out);
                rec(argument, bound, out);
            }
            TypedExprNode::Cast { value, .. } => rec(value, bound, out),
            TypedExprNode::Begin { body, .. } => rec(body, bound, out),
            TypedExprNode::BinOp { left, right, .. } => {
                rec(left, bound, out);
                rec(right, bound, out);
            }
            TypedExprNode::UnaryOp(_, inner, _) | TypedExprNode::Aggregate { input: inner, .. } => {
                rec(inner, bound, out);
            }
            TypedExprNode::Tuple(elts)
            | TypedExprNode::Arguments(elts)
            | TypedExprNode::List(elts)
            | TypedExprNode::Compose(elts)
            | TypedExprNode::Copair(elts)
            | TypedExprNode::DisjointJoin(elts)
            | TypedExprNode::Realized { legs: elts, .. } => {
                for e in elts {
                    rec(e, bound, out);
                }
            }
            TypedExprNode::Record(fields) => {
                for entry in fields {
                    rec(&entry.value, bound, out);
                }
            }
            TypedExprNode::Case {
                scrutinee,
                branches,
                ..
            } => {
                if let Some(s) = scrutinee {
                    rec(s, bound, out);
                }
                for b in branches {
                    // A structural pattern binds its payload name over the
                    // branch's guard and body.
                    let pushed = if let Some(p) = &b.pattern {
                        bound.push(p.binding.name.clone());
                        true
                    } else {
                        false
                    };
                    rec(&b.guard, bound, out);
                    rec(&b.body, bound, out);
                    if pushed {
                        bound.pop();
                    }
                }
            }
            TypedExprNode::Transact { .. } => {
                unreachable!("channelize: Transact is born by recognition, after this pass")
            }
            TypedExprNode::ExprStmt { expr: e, body } => {
                rec(e, bound, out);
                rec(body, bound, out);
            }
            // Every group binder shadows across all binding bodies and the
            // letrec body (mutual recursion).
            TypedExprNode::LetRec { bindings, body } => {
                for (b, _) in bindings {
                    bound.push(b.name.clone());
                }
                for (_, def) in bindings {
                    rec(def, bound, out);
                }
                rec(body, bound, out);
                for _ in bindings {
                    bound.pop();
                }
            }
            // Pre-phase markers: the target binder scopes the loop body; a
            // `MutWrite` names a mutable variable, not a feed target.
            TypedExprNode::For {
                position,
                target,
                iter,
                body,
            } => {
                rec(iter, bound, out);
                bound.push((**position).clone());
                bound.push(target.name.clone());
                rec(body, bound, out);
                bound.pop();
                bound.pop();
            }
            TypedExprNode::MutWrite { place, value } => {
                for key in place.operands() {
                    rec(key, bound, out);
                }
                rec(value, bound, out);
            }
            TypedExprNode::Lit(_)
            | TypedExprNode::Var(_)
            | TypedExprNode::Builtin(_)
            | TypedExprNode::Proj(_)
            | TypedExprNode::Source(..)
            | TypedExprNode::LoadFrom(_)
            | TypedExprNode::Reading(_)
            | TypedExprNode::Defer => {}
            TypedExprNode::Error => crate::unexpected_error_node!(),
            TypedExprNode::VariantCtor { payload, .. }
            | TypedExprNode::NominalCtor { payload, .. } => rec(payload, bound, out),
        }
    }
    let mut targets: HashSet<Name> = HashSet::new();
    rec(expr, &mut Vec::new(), &mut targets);
    let mut sorted: Vec<Name> = targets.into_iter().collect();
    // Deterministic order so generated field names compare reliably.
    sorted.sort();
    sorted
}

/// The tag of each contribution of a channel fed from several places: its feed's site
/// ([`crate::ccl::site`]), which an edit elsewhere in the program leaves alone
/// (`src/ccl/design/sites.md`, "Stability").
///
/// # Panics
///
/// Where a feed has lost its site on the way here, or two contributions share one: each is a
/// pass that rebuilt a feed without carrying its site, or copied one where a feed is one place.
fn site_tags(sites: &[Option<Rc<crate::ccl::site::Site>>]) -> Vec<FieldKey> {
    let tags: Vec<FieldKey> = sites
        .iter()
        .map(|site| {
            let site = site.as_ref().unwrap_or_else(|| {
                panic!("a feed of a channel fed from several places reached channelize without its site")
            });
            FieldKey::Name(crate::ccl::Label::new(site.tag()))
        })
        .collect();
    let mut sorted = tags.clone();
    sorted.sort();
    assert!(
        sorted.windows(2).all(|w| w[0] != w[1]),
        "two contributions of one channel share a site: {tags:?}"
    );
    tags
}

/// A single feed value passes through unchanged.  Multiple feed values
/// are merged via [`TypedExprNode::Copair`] — the dedicated
/// N-ary collection-union node — which compiles to a `UnionOperator`
/// downstream.
///
/// The union is stamped with its type at construction (mirroring
/// `emit_copair`): one `FieldKey::Index(i)` domain tag per operand
/// `i`, over the shared element codomain, `element` where the place states it. A
/// defer-read operand contributes its place's rigid `ChanDom` domain, closed by the final
/// [`erase_chan_domains`] substitution.
fn combine_feed_values(
    mut feeds: Vec<Expr>,
    sites: &[Option<Rc<crate::ccl::site::Site>>],
    element: Option<&Type>,
) -> Expr {
    debug_assert!(!feeds.is_empty());
    if feeds.len() == 1 {
        return feeds.pop().unwrap();
    }
    // `copair_type` stamps one tag per operand, while `Expr::copair`
    // *splices* an operand that is itself a copairing — so a `Copair` feed value would
    // leave the node with more operands than its type has tags. It cannot arise here: a
    // feed value is a lambda, a compose or an apply, because a feed outside any iteration
    // is lifted into a lambda however its value is built. The splice is silent, so state
    // the precondition rather than leaving a future feed path to discover it.
    debug_assert!(
        !feeds
            .iter()
            .any(|f| matches!(f.node, TypedExprNode::Copair(_))),
        "combine_feed_values: a feed value is itself a copairing, so `Expr::copair` \
         splices it and the stamped type's {} tags no longer describe the node's operands",
        feeds.len()
    );
    // Operands in the order of their tags, which is the order a variant type keeps its arms
    // in, so every reader pairs the `i`th operand with the `i`th arm.
    let mut tagged: Vec<(FieldKey, Expr)> = site_tags(sites).into_iter().zip(feeds).collect();
    tagged.sort_by(|(a, _), (b, _)| a.cmp(b));
    let (tags, feeds): (Vec<_>, Vec<_>) = tagged.into_iter().unzip();
    let ty = copair_type(&feeds, &tags, element);
    Expr::copair(feeds).with_ty(ty)
}

/// The type of an N-ary channel union: `Variant[tagᵢ ↦ domainᵢ] ⤇ element`, where each
/// operand contributes its domain under its site's tag, `sites[i]`. Returns [`Type::Hole`] when an operand is not a
/// function-shaped type at all (the untyped-mode pipeline); a defer-read operand is
/// function-shaped via its place type's read view, so typed-mode unions are
/// concrete-modulo-`ChanDom` at construction.
///
/// The element type is the channel's, off its place: inference constrains every contribution
/// into it, so it is their join. The operands' own codomains say more or less than that. `c <<
/// 1` and `c << 2` contribute `{Int | __elem == 1}` and `{Int | __elem == 2}` where the channel
/// holds `Int`, and two jagged rows `box([1])` and `box([2, 3])` differ in their witness
/// kinds. So no operand's codomain stands in for the channel's, and the place is the one
/// source of it.
fn copair_type(feeds: &[Expr], sites: &[FieldKey], element: Option<&Type>) -> Type {
    let mut tags: Vec<(FieldKey, Type)> = Vec::with_capacity(feeds.len());
    for (site, f) in sites.iter().zip(feeds) {
        match f.ty.peel_refinements() {
            Type::Fun { domain, .. } => {
                tags.push((site.clone(), (**domain).clone()));
            }
            _ => return Type::Hole,
        }
    }
    let element = element.unwrap_or_else(|| {
        panic!(
            "a channel whose contributions are typed has a place typed by inference, which \
             states the channel's element type"
        )
    });
    Type::data_fun(Type::variant(tags), element.clone())
}

/// The channel of the deferred binding `name`, which has no feed and no define: the empty
/// collection (`docs/chl-spec.md`, "8.4 Deferred collections"), the empty list
/// `[] : 0..0 ⤇ 𝑇` at the place's element type `𝑇`. Inference determines `𝑇` only from what
/// the program does with the feed, so a `𝑇` it left undetermined is
/// [`DeferError::UndeterminedElement`].
fn empty_channel(
    name: &Name,
    element: Option<&Type>,
    ctx: &ChannelizeCtx,
) -> Result<Expr, Located<DeferError>> {
    let element = element.unwrap_or_else(|| {
        panic!(
            "a channel is assembled on an inferred tree, whose feed places state the element \
             type"
        )
    });
    if element.holds_type(&|t| matches!(t, Type::Undetermined(_))) {
        return Err(ctx.at_declaration(DeferError::UndeterminedElement(name.clone())));
    }
    Ok(Expr::list(Vec::new()).with_ty(Type::data_fun(Type::UIntRange(0), element.clone())))
}

/// Walk `expr` collecting `Feed`/`Define` nodes for `defer_name`.
///
/// - Every `Feed(defer_name, V)` is replaced with `Lit::Unit`, and `V` is
///   pushed into `feeds`.
/// - The (single) `Define(defer_name, V)` (if any) is recorded in `define`,
///   replaced with `Lit::Unit`.
/// - Other defers' Feed/Define nodes are left untouched (an outer pass will
///   handle them).
///
/// The walk respects shadowing: a nested `let defer_name = …` (binding the
/// same name) stops the search inside that binding's body.
///
/// `in_inner_scope` is `true` when the walk has crossed a [`TypedExprNode::Lambda`]
/// or [`TypedExprNode::Case`] branch boundary — `Define` is disallowed in those
/// contexts since the channelized binding would need to escape the inner scope.
///
/// Each contribution retains its fed value and row through extraction. Loop and
/// scope constructors lift both types; consumers select a view after extraction.
fn extract_for_defer(
    expr: Expr,
    cx: &Extract<'_>,
    feeds: &mut Vec<Contribution>,
    define: &mut Option<(NodeId, Expr)>,
    in_inner_scope: bool,
) -> Result<Expr, Located<DeferError>> {
    // Grow the stack on demand, as `lambda_elim`'s two recursion entries do. This
    // walk descends the whole tree in one stack frame per node, and the frame is large
    // (one `match` over every node kind, so it is sized for the union of all arms)
    // — deep enough trees overflow a test thread's default stack. Every level goes
    // through this wrapper, so each one checks the remaining headroom.
    crate::util::ensure_sufficient_stack(|| {
        extract_for_defer_impl(expr, cx, feeds, define, in_inner_scope, None)
    })
    // A node rebuilt over what extraction left of its children does what they do.
    .map(Expr::absorbing_children_capabilities)
}

/// Check that a walk with `in_inner_scope` set collected no define.
///
/// Such a walk raises [`DeferError::NestedDefinition`] at the `Define` itself,
/// where its node is in hand, so it never fills the slot it is passed.
fn no_inner_define(define: Option<(NodeId, Expr)>) {
    assert!(
        define.is_none(),
        "an inner-scope walk raises NestedDefinition at the Define rather than collecting it"
    );
}

fn extract_for_defer_impl(
    expr: Expr,
    cx: &Extract<'_>,
    feeds: &mut Vec<Contribution>,
    define: &mut Option<(NodeId, Expr)>,
    in_inner_scope: bool,
    position: Option<&Name>,
) -> Result<Expr, Located<DeferError>> {
    let defer_name = cx.defer_name;
    // A loop indexed by its position is the chain `source ≫ step` it denotes, whose arm below
    // extracts the feeds a loop's step makes; each loop that arm hands back, the residual and
    // every contribution, is indexed again.
    let (id, loop_ty, annotation) = (
        expr.node_id(),
        expr.ty.clone(),
        expr.user_annotation.clone(),
    );
    let expr = match crate::ccl::ccl_utils::into_loop(expr) {
        Ok((position, source, step)) => {
            let mut chain = Expr::preserve(id, TypedExprNode::Compose(vec![source, step]));
            chain.ty = loop_ty;
            chain.user_annotation = annotation.clone();
            let start = feeds.len();
            let out = extract_for_defer_impl(
                chain,
                cx,
                feeds,
                define,
                in_inner_scope,
                Some(&position.name),
            )?;
            // A contribution is a loop of its own over the source, so it binds a position of
            // its own, which the step's reads of the loop's position become.
            for contribution in &mut feeds[start..] {
                contribution.value.index_chain(&position.name);
            }
            let mut out = out;
            let _ = index_chain(&mut out, &position.name, true);
            out.user_annotation = annotation;
            return Ok(out);
        }
        Err(expr) => *expr,
    };
    let TypedExpr {
        node,
        ty,
        user_annotation,
        capabilities,
        own_capabilities,
        node_id,
        site,
    } = expr;
    let node = match node {
        TypedExprNode::Member { .. } => {
            unreachable!("a Member reached channelize; it stands only in a refinement predicate")
        }
        TypedExprNode::Raise { .. } | TypedExprNode::Try { .. } => unreachable!(
            "a Raise or Try reached channelize; exception elimination removes every one"
        ),
        TypedExprNode::Borrow(_) => unreachable!("a borrow reached channelization"),
        TypedExprNode::Comprehension { .. } => {
            unreachable!(
                "a Comprehension reached channelize; the comprehension phase eliminates it"
            )
        }
        TypedExprNode::DefGroup { .. } => {
            unreachable!("a DefGroup reached channelize; inference rewrites it into `Let`s")
        }
        TypedExprNode::Method { .. } | TypedExprNode::TraitFn { .. } => {
            unreachable!("a Method or TraitFn reached channelize; inference resolves every one")
        }
        TypedExprNode::LetType { .. } => {
            unreachable!("uniquify removes every `LetType`")
        }
        TypedExprNode::Run { .. } => unreachable!("linking expands every `Run`"),
        TypedExprNode::Abstract => unreachable!(
            "the linked program holds no `Abstract`: each run binds its module's parameters"
        ),
        // `mut_elim::run` (before channelize) eliminates every mutable variable
        // introduction, so this arm is unreachable in the production pipeline.
        TypedExprNode::MutDecl { .. } => {
            unreachable!("a MutDecl reached channelize; mut_elim must have eliminated it")
        }
        TypedExprNode::Feed {
            name_occurrence: _,
            name,
            value,
            row,
            site: fed_at,
        } if &name == defer_name => {
            // A feed outside any iteration contributes one element, keyed by the unit: its
            // value is lifted to `Unit ⤇ 𝑉`, whatever 𝑉 is, a collection included
            // (`docs/chl-spec.md`, "3.7 Feed operator `<<`": the stream's element type is the
            // type of the value). Inside an iteration scope (a lambda or loop body) the
            // surrounding generator supplies the keys, so the value stays an element: the
            // Compose-with-Lambda case above wraps it with its own `λ x → V` companion.
            let value = FeedValue::new(*value, row);
            let feed = node_id;
            let _g = provenance::enter(feed, "channelize.feed", provenance::Nature::Expansion);
            let contribution = if in_inner_scope {
                Contribution {
                    value,
                    levels: 0,
                    feed,
                    role: Role::Fed(fed_at.clone()),
                }
            } else {
                // The channel is a collection — inference says so on the place, and every
                // read of it is `⤇`. `Expr::lambda` declares `Compute`, so the wrap has to
                // restate what the thing being wrapped is.
                Contribution {
                    value: value.one_row(Type::Base(BaseType::Unit)),
                    levels: 1,
                    feed,
                    role: Role::Fed(fed_at.clone()),
                }
            };
            feeds.push(contribution);
            // The `Feed` wrapper's id is reused onto this `Lit(Unit)` replacement
            // (the enclosing rebuild carries `node_id`) — a preserve, not a
            // discard.
            TypedExprNode::Lit(Lit::Unit)
        }
        TypedExprNode::Define {
            name_occurrence: _,
            name,
            value,
        } if &name == defer_name => {
            if in_inner_scope {
                return Err(Located::new(
                    DeferError::NestedDefinition(defer_name.clone()),
                    node_id,
                ));
            }
            if define.is_some() {
                return Err(Located::new(
                    DeferError::MultipleDefinitions(defer_name.clone()),
                    node_id,
                ));
            }
            *define = Some((node_id, *value));
            TypedExprNode::Lit(Lit::Unit)
        }
        // Pass through Feed/Define for *other* defers — they'll be processed
        // by a different `extract_for_defer` call.
        node @ (TypedExprNode::Feed { .. } | TypedExprNode::Define { .. }) => node,
        // Channelization runs *before* lambda elimination (see
        // `design/lowering.md`, "The `channelize` step (feed channelization)"), and
        // a disjoint join is born there — by the `Case` fan-outs — so one cannot
        // reach this walk. Spelled out rather than folded into a child-walk arm
        // because this match *rebuilds* nodes, and quietly rebuilding a disjoint
        // join as something else is the failure worth preventing.
        TypedExprNode::DisjointJoin(_) => {
            unreachable!("DisjointJoin is born by lambda_elim, which runs after channelize")
        }
        TypedExprNode::Realized { .. } => {
            unreachable!("Realized is born by planning, which runs after channelize")
        }
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            let bound_expr = extract_for_defer(*bound_expr, cx, feeds, define, in_inner_scope)?;
            let body = if &binding.name == defer_name {
                // Inner let shadows the defer name; do not descend.
                *body
            } else {
                // Track which feeds get added during the body walk so we can
                // wrap them with this let's binding if their free vars
                // reference it. Without this, an extracted channel like
                // `Apply(src, λx → V_with_n)` (from a generator function body
                // with `let n = … in for-loop`) would float out to the
                // cluster's bind site with `n` unbound.
                let prev_len = feeds.len();
                let new_body = extract_for_defer(*body, cx, feeds, define, in_inner_scope)?;
                // Wrap each feed extracted during the body walk with this
                // let-binding — but only when the feed actually references the
                // binding. A channel that escapes the scope where the binding
                // is bound (a generator body inlined out) needs it carried
                // along; a channel that doesn't mention it must *not* be
                // wrapped, or every channel drags in an unused binding — a whole
                // history record, in the worst case (each HTTP reply re-emitting
                // a mutable variable it never reads). The reference test is
                // [`free_reads`](crate::ccl::ccl_utils::free_reads): the binding may be
                // referenced only through a `user_annotation` / refinement predicate (a
                // filter-feed guard), which it traverses, so guard-referenced bindings are
                // kept while dead ones are dropped, and a feed place another feed in the
                // channel writes is not a binding to copy. Inner lets wrap first as the walk
                // unwinds, so a transitively-referenced binding is exposed as
                // free here by the time this (outer) let checks. A binding on the scope's
                // spine is copied later, and only where the channel escapes it
                // ([`under_spine`]).
                if !cx.spine.contains(&binding.name) {
                    for contribution in feeds.iter_mut().skip(prev_len) {
                        contribution.bind_let(&binding, &bound_expr);
                    }
                }
                new_body
            };
            TypedExprNode::Let {
                binding,
                bound_expr: Box::new(bound_expr),
                body: Box::new(body),
            }
        }
        TypedExprNode::ExprStmt { expr: e, body } => TypedExprNode::ExprStmt {
            expr: Box::new(extract_for_defer(*e, cx, feeds, define, in_inner_scope)?),
            body: Box::new(extract_for_defer(*body, cx, feeds, define, in_inner_scope)?),
        },
        TypedExprNode::Apply { function, argument } => {
            // A comprehension's per-element step is `(𝑖 ▷ xs) ▷ (λ x → body)`:
            // the inner apply looks the element up, the outer one runs the
            // per-element lambda on it. So the argument here is an **element**,
            // not the iteration source. When the body feeds, the per-iteration
            // channel is exposed as a companion `argument ▷ (λ x → V)` — the same
            // shape, yielding the feed value instead of `Unit`.
            //
            // Without this special case the inner Lambda would be handled by the
            // generic Lambda arm, which wraps each feed in `λ x → V` — losing the
            // surrounding apply that binds the lambda to its element.
            if matches!(
                &function.node,
                TypedExprNode::Lambda { params, .. }
                    if &crate::ccl::one_param(params).name != defer_name
            ) {
                // Peeked above by reference; take ownership without cloning the
                // whole function subtree (this runs on every `Apply` walked).
                let TypedExpr {
                    node:
                        TypedExprNode::Lambda {
                            params,
                            body: lambda_body,
                        },
                    ty: function_ty,
                    user_annotation: function_user_annotation,
                    capabilities: _,
                    own_capabilities: _,
                    // TODO(preserve): hand-rolled preserve — fold into `Expr::preserve`.
                    node_id: function_node_id,
                    site,
                } = *function
                else {
                    unreachable!("peeked above as a lambda whose param is not the defer binder")
                };
                let param = crate::ccl::into_one_param(params);
                let mut lambda_feeds: Vec<Contribution> = Vec::new();
                let mut lambda_define: Option<(NodeId, Expr)> = None;
                let new_lambda_body = extract_for_defer(
                    *lambda_body,
                    cx,
                    &mut lambda_feeds,
                    &mut lambda_define,
                    true,
                )?;
                no_inner_define(lambda_define);
                let new_argument =
                    extract_for_defer(*argument.duplicate(), cx, feeds, define, in_inner_scope)?;
                for Contribution {
                    value: v,
                    levels,
                    feed,
                    role,
                } in lambda_feeds
                {
                    let _g =
                        provenance::enter(feed, "channelize.feed", provenance::Nature::Expansion);
                    // `Apply { argument: source-element, function: λ p → v }`
                    // applies the value lambda to the per-element source, so the
                    // companion channel's type is the lambda's codomain `v.ty`
                    // (the argument matches `param.ty`). Typed at construction.
                    // It binds one element, so it adds no position.
                    // A value reading the element reads the argument.
                    let channel = v.lambda(&param, None).apply_to(new_argument.duplicate());
                    feeds.push(Contribution {
                        value: channel,
                        levels,
                        feed,
                        role,
                    });
                }
                let new_function = TypedExpr {
                    node: TypedExprNode::Lambda {
                        params: vec![param],
                        body: Box::new(new_lambda_body),
                    },
                    ty: function_ty,
                    user_annotation: function_user_annotation,
                    capabilities: crate::ccl::capabilities::Capabilities::none(),
                    own_capabilities: crate::ccl::capabilities::Capabilities::none(),
                    // TODO(preserve): hand-rolled preserve — fold into `Expr::preserve`.
                    node_id: function_node_id,
                    site,
                };
                TypedExprNode::Apply {
                    function: Box::new(new_function),
                    argument: Box::new(new_argument),
                }
            } else {
                let new_function = extract_for_defer(*function, cx, feeds, define, in_inner_scope)?;
                let new_argument = extract_for_defer(*argument, cx, feeds, define, in_inner_scope)?;
                TypedExprNode::Apply {
                    function: Box::new(new_function),
                    argument: Box::new(new_argument),
                }
            }
        }
        // `cast` wraps a pure value; recurse into it and keep `target`.
        TypedExprNode::Cast { value, target } => TypedExprNode::Cast {
            value: Box::new(extract_for_defer(
                *value,
                cx,
                feeds,
                define,
                in_inner_scope,
            )?),
            target,
        },
        TypedExprNode::BinOp {
            left,
            op,
            right,
            obligation,
        } => TypedExprNode::BinOp {
            obligation,
            left: Box::new(extract_for_defer(*left, cx, feeds, define, in_inner_scope)?),
            op,
            right: Box::new(extract_for_defer(
                *right,
                cx,
                feeds,
                define,
                in_inner_scope,
            )?),
        },
        TypedExprNode::UnaryOp(op, inner, obligation) => TypedExprNode::UnaryOp(
            op,
            Box::new(extract_for_defer(
                *inner,
                cx,
                feeds,
                define,
                in_inner_scope,
            )?),
            obligation,
        ),
        TypedExprNode::Aggregate { input, kind } => TypedExprNode::Aggregate {
            input: Box::new(extract_for_defer(
                *input,
                cx,
                feeds,
                define,
                in_inner_scope,
            )?),
            kind,
        },
        TypedExprNode::Tuple(elts) => TypedExprNode::Tuple(
            elts.into_iter()
                .map(|e| extract_for_defer(e, cx, feeds, define, in_inner_scope))
                .collect::<Result<_, _>>()?,
        ),
        TypedExprNode::Arguments(_) => {
            unreachable!("a call's argument list is a tuple once inference has typed it")
        }
        TypedExprNode::List(elts) => TypedExprNode::List(
            elts.into_iter()
                .map(|e| extract_for_defer(e, cx, feeds, define, in_inner_scope))
                .collect::<Result<_, _>>()?,
        ),
        TypedExprNode::Compose(elts) => {
            // A lambda in a chain is a loop's step over the elements before it, its source:
            // `src ≫ (λ x → d << x * 𝑁)` from `for x in src: d << x * 𝑁`. A feed in the step
            // reads the step's binder, which is in scope only inside it, so the step's feeds
            // leave it as contributions over the source ([`step_contributions`]) and the step
            // keeps `unit` in their place. Any other element is walked as it is anywhere.
            let mut new_elts: Vec<Expr> = Vec::with_capacity(elts.len());
            for elt in elts.into_iter() {
                let elt_ty = elt.ty.clone();
                let elt_user_ann = elt.user_annotation.clone();
                let elt_node_id = elt.node_id;
                let elt_site = elt.site.clone();
                match elt.node {
                    TypedExprNode::Lambda { params, body }
                        if &crate::ccl::one_param(&params).name != defer_name =>
                    {
                        let param = crate::ccl::into_one_param(params);
                        // A step that feeds this deferred collection contributes a channel per
                        // feed over the loop's source ([`step_contributions`]), and keeps its
                        // other statements.
                        let body = if feeds_defer(&body, defer_name) {
                            let step = Step {
                                body: *body,
                                param: &param,
                                prefix: &new_elts,
                                position,
                                loop_id: Some(node_id),
                            };
                            step_contributions(step, cx, feeds)?
                        } else {
                            *body
                        };
                        new_elts.push(TypedExpr {
                            node: TypedExprNode::Lambda {
                                params: vec![param],
                                body: Box::new(body),
                            },
                            ty: elt_ty,
                            user_annotation: elt_user_ann,
                            capabilities: crate::ccl::capabilities::Capabilities::none(),
                            own_capabilities: crate::ccl::capabilities::Capabilities::none(),
                            // TODO(preserve): hand-rolled preserve — fold into `Expr::preserve`.
                            node_id: elt_node_id,
                            site: elt_site,
                        });
                    }
                    _ => new_elts.push(extract_for_defer(elt, cx, feeds, define, in_inner_scope)?),
                }
            }
            TypedExprNode::Compose(new_elts)
        }
        TypedExprNode::Copair(elts) => TypedExprNode::Copair(
            elts.into_iter()
                .map(|e| extract_for_defer(e, cx, feeds, define, in_inner_scope))
                .collect::<Result<_, _>>()?,
        ),
        TypedExprNode::Record(fields) => {
            let mut new_fields = Vec::with_capacity(fields.len());
            for RecordEntry {
                label,
                label_occurrence,
                value,
            } in fields
            {
                new_fields.push(RecordEntry {
                    label,
                    label_occurrence,
                    value: extract_for_defer(value, cx, feeds, define, in_inner_scope)?,
                });
            }
            TypedExprNode::Record(new_fields)
        }
        TypedExprNode::Lambda { params, body } => {
            let param = crate::ccl::into_one_param(params);
            // Lambda body is an inner scope.  Feeds extracted from inside
            // may reference the param, so each channel contribution must
            // be re-wrapped with the same Lambda before bubbling up to
            // the caller — otherwise param references would be unbound
            // in the outer scope.
            //
            // (The Compose-with-Lambda case above handles the more
            // specific pattern `prefix ≫ (λx → Feed(d, V))` directly,
            // producing a `prefix ≫ (λx → V)` Compose channel.  This
            // generic Lambda arm covers Lambdas that aren't the tail
            // element of a Compose — e.g. a top-level Lambda body that
            // contains an ExprStmt-wrapped Compose-with-feed.)
            let mut local_feeds: Vec<Contribution> = Vec::new();
            let mut local_define: Option<(NodeId, Expr)> = None;
            let body = if &param.name == defer_name {
                *body
            } else {
                extract_for_defer(*body, cx, &mut local_feeds, &mut local_define, true)?
            };
            no_inner_define(local_define);
            // A step's shared value is one level deeper too, so the contributions reading it read
            // it at the lambda's parameter.
            let mut at_param = Vec::new();
            let local_feeds: Vec<Contribution> = local_feeds
                .into_iter()
                .map(|mut contribution| {
                    let Role::Shared(binding) = &contribution.role else {
                        return contribution;
                    };
                    let name = binding.name.clone();
                    let _g = provenance::enter(
                        contribution.feed,
                        "channelize.feed",
                        provenance::Nature::Expansion,
                    );
                    contribution.value = contribution.value.lambda(&param, Some(&ty));
                    let shared_ty = contribution.value.value.ty.clone();
                    let read = Expr::var(&name).with_ty(shared_ty.clone());
                    let at = Expr::var(&param.name).with_ty(param.ty.clone());
                    let read_ty = crate::ccl::ccl_utils::applied_type(&shared_ty, &at);
                    at_param.push(Subst::discharge(
                        name,
                        Expr::apply(at, read).with_ty(read_ty),
                    ));
                    contribution
                })
                .collect();
            for Contribution {
                value: mut v,
                levels,
                feed,
                role,
            } in local_feeds
            {
                if let Role::Shared(_) = role {
                    // Wrapped above.
                    feeds.push(Contribution {
                        value: v,
                        levels: levels + 1,
                        feed,
                        role,
                    });
                    continue;
                }
                for subst in &at_param {
                    v.substitute(subst);
                }
                let _g = provenance::enter(feed, "channelize.feed", provenance::Nature::Expansion);
                // The channel contribution is this lambda with the fed value for its body, so
                // it is a collection or a compute function as the lambda was — `Expr::lambda`
                // stamps `Compute`, so the incoming kind is carried back on. Its binder is
                // one more position the contribution is keyed by.
                let wrapped = v.lambda(&param, Some(&ty));
                feeds.push(Contribution {
                    value: wrapped,
                    levels: levels + 1,
                    feed,
                    role,
                });
            }
            TypedExprNode::Lambda {
                params: vec![param],
                body: Box::new(body),
            }
        }
        TypedExprNode::Case {
            scrutinee,
            branches,
            refuted,
        } => {
            // A `Case` the walk reaches stands outside every loop of the defer's scope: a loop's
            // step takes its feeds whole ([`step_contributions`]). It stands at the scope's one
            // position, `()`, as a `Case` in a loop body stands at the loop's positions
            // ([`top_position_contributions`]).
            let case = TypedExpr {
                node: TypedExprNode::Case {
                    scrutinee,
                    branches,
                    refuted,
                },
                ty: ty.clone(),
                user_annotation: user_annotation.clone(),
                capabilities: capabilities.clone(),
                own_capabilities: own_capabilities.clone(),
                node_id,
                site: site.clone(),
            };
            let case = if feeds_defer(&case, defer_name) {
                top_position_contributions(case, cx, feeds)?
            } else {
                case
            };
            let TypedExprNode::Case {
                scrutinee,
                branches,
                refuted,
            } = case.node
            else {
                unreachable!("erasing a `Case`'s feeds leaves a `Case`")
            };
            // Each arm is an inner scope: a definition in one is refused there.
            let mut branch_feeds = Vec::new();
            let branches = branches
                .into_iter()
                .map(
                    |Branch {
                         pattern,
                         guard,
                         body,
                     }| {
                        let mut branch_define = None;
                        let body = extract_for_defer(
                            body,
                            cx,
                            &mut branch_feeds,
                            &mut branch_define,
                            true,
                        )?;
                        no_inner_define(branch_define);
                        Ok(Branch {
                            pattern,
                            guard,
                            body,
                        })
                    },
                )
                .collect::<Result<Vec<_>, Located<DeferError>>>()?;
            assert!(
                branch_feeds.is_empty(),
                "the top position's step takes every feed of the defer in a `Case`'s arms"
            );
            TypedExprNode::Case {
                scrutinee,
                branches,
                refuted,
            }
        }
        // `Transact` is born by recognition, which runs *after* channelize
        // (post-`lambda_elim`) — none can reach feed extraction.
        TypedExprNode::Transact { .. } => {
            unreachable!("channelize: Transact is born by recognition, after this pass")
        }
        // Leaf nodes — no feeds possible.
        node @ (TypedExprNode::Lit(_)
        | TypedExprNode::Var(_)
        | TypedExprNode::Builtin(_)
        | TypedExprNode::Proj(_)
        | TypedExprNode::Source(..)
        | TypedExprNode::LoadFrom(_)
        | TypedExprNode::Reading(_)
        | TypedExprNode::Defer) => node,
        TypedExprNode::Error => crate::unexpected_error_node!(),
        TypedExprNode::VariantCtor {
            tag_occurrence,
            tag,
            payload,
        } => TypedExprNode::VariantCtor {
            tag_occurrence,
            tag,
            payload: Box::new(extract_for_defer(
                *payload,
                cx,
                feeds,
                define,
                in_inner_scope,
            )?),
        },
        TypedExprNode::NominalCtor {
            decl,
            ctor,
            payload,
        } => TypedExprNode::NominalCtor {
            decl,
            ctor,
            payload: Box::new(extract_for_defer(
                *payload,
                cx,
                feeds,
                define,
                in_inner_scope,
            )?),
        },
        // Recognition runs after lambda_elim, so a
        // causal `LetRec` reaches feed extraction. Walk its binding bodies
        // and continuation generically — the phase hoists every feed inside a loop
        // or a transaction to the letrec *body* (`for x in tap: defer << x` ExprStmts),
        // so extraction finds them there; binding bodies carry no feeds but
        // are walked for totality. Binder shadowing of `defer_name` is
        // impossible post-uniquify.
        //
        // A channel group, which this pass has already made of a channel declared under
        // the one being extracted (in a loop body, say), binds a value as a `Let` does. So a
        // feed extracted from the continuation that reads it takes a copy of it, as the `Let`
        // arm above re-binds a binding around the feeds that read it. A recurrence group is
        // not copied: a copy would be a second recurrence.
        TypedExprNode::LetRec { mut bindings, body } => {
            for (_, def) in bindings.iter_mut() {
                let taken = std::mem::take(def);
                *def = extract_for_defer(taken, cx, feeds, define, in_inner_scope)?;
            }
            let prev_len = feeds.len();
            let body = extract_for_defer(*body, cx, feeds, define, in_inner_scope)?;
            // A group on the scope's spine is copied later, as a spine `let` is.
            if !bindings.iter().any(|(b, _)| cx.spine.contains(&b.name)) {
                for contribution in feeds.iter_mut().skip(prev_len) {
                    contribution.bind_group(&bindings);
                }
            }
            TypedExprNode::LetRec {
                bindings,
                body: Box::new(body),
            }
        }
        // `mut_elim::run` eliminates every `For`/`MutWrite` marker and
        // `transact_phase::run` every `Begin`, both before channelize.
        TypedExprNode::For { .. }
        | TypedExprNode::MutWrite { .. }
        | TypedExprNode::Begin { .. } => {
            unreachable!(
                "a For/MutWrite/Begin reached channelize; mut_elim and transact_phase must have \
                 eliminated it"
            )
        }
    };
    Ok(TypedExpr {
        node,
        ty,
        user_annotation,
        capabilities,
        own_capabilities,
        node_id,
        site,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::{Lit, symbolic::symbolic};

    fn lit(n: i64) -> Expr {
        Expr::lit(Lit::int(n))
    }
    fn var(s: &str) -> Expr {
        Expr::var(s)
    }

    /// Type a hand-built fixture, so the test drives this pass at the position
    /// the pipeline runs it: after inference.
    ///
    /// The pass reads types it cannot re-derive — a feed place's rigid
    /// `ChanDom`, a channel's concrete domain — so an untyped fixture would
    /// exercise fallback paths that no real program reaches.
    fn typed(expr: Expr) -> Expr {
        let mut expr = crate::ccl::uniquify::run(expr);
        crate::ccl::infer::infer(
            &mut expr,
            &mut crate::ccl::infer::TypeInferenceContext::with_instances(
                crate::ccl::lower::std_instances(),
            ),
        )
        .expect("fixture should type-check");
        expr
    }

    #[test]
    fn extraction_keeps_the_fed_value_type_apart_from_the_row() {
        let int = Type::Base(BaseType::Int);
        for depth in 0..=3 {
            let fed_value = if depth == 0 {
                lit(9)
            } else {
                Expr::binop(
                    var("item"),
                    crate::ccl::BinOpKind::Arithmetic(crate::ccl::ArithmeticKind::AddRefined),
                    lit(1),
                )
            };
            let mut body = Expr::feed("out", Occurrence::mint(), fed_value);
            for _ in 0..depth {
                body = Expr::compose(vec![
                    Expr::list(vec![lit(1), lit(2)]),
                    Expr::lambda("item", Occurrence::mint(), int.clone(), body),
                ])
                .with_ty(Type::data_fun(Type::Hole, Type::Hole));
            }
            let expr = typed(Expr::lambda(
                "out",
                Occurrence::mint(),
                Type::feed(Type::Base(BaseType::Unit), int.clone()),
                body,
            ));
            let TypedExprNode::Lambda { params, body } = expr.node else {
                panic!("the fixture is a feed parameter's lambda")
            };
            let param = crate::ccl::into_one_param(params);
            let mut feeds = Vec::new();
            extract_for_defer(
                *body,
                &Extract {
                    defer_name: &param.name,
                    recursive_values: &HashSet::new(),
                    spine: &HashSet::new(),
                },
                &mut feeds,
                &mut None,
                false,
            )
            .expect("extract the parameter's contribution");
            let [contribution]: [Contribution; 1] = feeds
                .try_into()
                .unwrap_or_else(|_| panic!("one contribution"));
            let value = if depth == 0 {
                contribution.value
            } else {
                contribution.value.indexed(contribution.levels)
            }
            .flatten(contribution.levels);
            let fed_value = value.value.ty.codomain().expect("one flattened fed value");
            let row = value.row.codomain().expect("one flattened row");
            assert_eq!(row, int);
            assert!(
                !fed_value.refinements().is_empty(),
                "the fed value retains its singleton type"
            );
            assert_ne!(fed_value, row);
            assert!(crate::ccl::subst::type_free_vars(&value.value.ty).is_empty());
            assert!(crate::ccl::subst::type_free_vars(&value.row).is_empty());
        }
    }

    /// The lifted-prefix spine is typed, not `Hole`.
    ///
    /// [`lift_defer`] rebuilds the prefix onto the lifted body with
    /// `Expr::expr_stmt`, which carries the body's type — an `ExprStmt`'s type
    /// *is* its body's. That constructor used to leave `Type::Hole` here, and
    /// `Hole` is [`has_type_residue`], so an escaping one is exactly what
    /// [`assert_no_type_residue`] exists to catch. Pinned because the spine is
    /// built by a shared constructor: a future change there would otherwise
    /// reintroduce the residue silently on a path no other test types.
    ///
    /// Asserts on `Type::Hole` directly rather than calling `has_type_residue`,
    /// which is `#[cfg(debug_assertions)]` — reaching for it here would make the
    /// test exist only in debug, and `Hole` is the residue this path can produce.
    #[test]
    fn lifted_prefix_spine_carries_the_body_type() {
        let int = Type::Base(BaseType::Int);
        // `bound_expr` = `feed(x, 1); let x = Defer in (feed(x, 2); x)`, i.e. a
        // one-statement prefix ahead of the inner defer. Typed throughout, as a
        // post-inference tree is — the retype only matters in typed mode, and an
        // under-typed fixture would report its own `Hole`s as the failure.
        let inner_body = Expr::expr_stmt(
            Expr::feed("x", Occurrence::mint(), lit(2)),
            var("x").with_ty(int.clone()),
        );
        let inner = Expr::let_bind(
            "x",
            Occurrence::mint(),
            Expr::new(TypedExprNode::Defer),
            inner_body,
        )
        .with_ty(int.clone());
        let bound_expr = Expr::expr_stmt(Expr::feed("x", Occurrence::mint(), lit(1)), inner);
        let body = var("y").with_ty(int.clone());

        assert!(is_lift_shape(&bound_expr), "the fixture has the lift shape");
        let lift = lift_defer(&Name::raw("y"), Occurrence::mint(), bound_expr, &body);
        assert_eq!(lift.inner_name, Name::raw("x"));

        // Every `ExprStmt` on the spine carries a type. Checking for the absence
        // of `Hole` rather than for equality with `int` keeps this honest if the
        // lift ever wraps the body in something typed differently.
        fn assert_spine_typed(e: &Expr) {
            if matches!(e.node, TypedExprNode::ExprStmt { .. }) {
                assert!(
                    !matches!(e.ty, Type::Hole),
                    "lifted spine ExprStmt left a `Hole`: {}",
                    symbolic(e)
                );
            }
            e.walk_children(assert_spine_typed);
        }
        assert_spine_typed(&lift.expr);
    }

    #[test]
    fn run_single_feed() {
        let body = Expr::expr_stmt(Expr::feed("d", Occurrence::mint(), lit(1)), var("d"));
        let expr = Expr::let_bind(
            "d",
            Occurrence::mint(),
            Expr::new(TypedExprNode::Defer),
            body,
        );
        let result = run(typed(expr)).unwrap();
        // After channelize: let __scope_out_d_0 = (Unit; Record({result: d, to_d: 1})) in
        //                let d = __scope_out_d_0.to_d in
        //                __scope_out_d_0.result
        let s = symbolic(&result);
        // After channelize: `unit; let d = (λ __unused → 1) in d` — the
        // scalar feed value is lifted to `Fun(Unit, T)` via the
        // `λ __unused → V` wrap, then bound to the defer name.
        assert!(s.contains("__unused"), "expected const-wrap in output: {s}");
        assert!(!s.contains("defer"), "no Defer should remain: {s}");
        assert!(!s.contains("feed"), "no Feed should remain: {s}");
    }

    /// `let d = Defer in define(d, 42); d` — Define path: bind d to V directly.
    #[test]
    fn run_define_replaces_directly() {
        let body = Expr::expr_stmt(
            Expr::define("d", Occurrence::mint(), Expr::list(vec![lit(42)])),
            var("d"),
        );
        let expr = Expr::let_bind(
            "d",
            Occurrence::mint(),
            Expr::new(TypedExprNode::Defer),
            body,
        );
        let result = run(typed(expr)).unwrap();
        let s = symbolic(&result);
        assert!(
            s.contains("42"),
            "expected 42 to appear in result, got: {s}"
        );
        assert!(!s.contains("defer"), "no Defer should remain: {s}");
        assert!(!s.contains("define"), "no Define should remain: {s}");
    }

    /// A marker in an `ExprStmt`'s effect is rejected, not dropped with the effect.
    ///
    /// `mut_elim::run` asserts no `MutWrite` survives it, so the pipeline cannot
    /// build this tree; the fixture stands in for that assert being removed or
    /// for a caller that skips the phase.
    #[test]
    #[should_panic(expected = "a For/MutWrite/Begin reached channelize")]
    fn marker_in_statement_effect_panics() {
        let write = Expr::new(TypedExprNode::MutWrite {
            place: crate::ccl::place::Place::whole(Name::raw("x"), Occurrence::mint()),
            value: Box::new(lit(1)),
        });
        let _ = run(Expr::expr_stmt(write, lit(0)));
    }

    /// `let d = Defer in <body without feeds>` — `d` is the empty list, at the element type its
    /// sum determines.
    #[test]
    fn run_no_feed_is_the_empty_collection() {
        let expr = typed(Expr::let_bind(
            "d",
            Occurrence::mint(),
            Expr::new(TypedExprNode::Defer),
            Expr::aggregate(var("d"), crate::ccl::AggregateKind::Sum),
        ));
        let result = run(expr).unwrap();
        let TypedExprNode::LetRec { bindings, .. } = &result.node else {
            panic!("expected the cluster's group, got {}", symbolic(&result));
        };
        let [(_, channel)] = bindings.as_slice() else {
            panic!("expected one channel, got {}", symbolic(&result));
        };
        assert!(
            matches!(&channel.node, TypedExprNode::List(elements) if elements.is_empty()),
            "expected `d` bound to `[]`, got {}",
            symbolic(channel)
        );
    }

    /// `let d = Defer in <body without feeds>`, where `d` must be defined — error, raised at
    /// the `let`.
    #[test]
    fn run_requiring_no_feed_is_error() {
        let body = var("d");
        let expr = typed(Expr::let_bind(
            "d",
            Occurrence::mint(),
            Expr::new(TypedExprNode::Defer),
            body,
        ));
        let decl = expr.node_id();
        let TypedExprNode::Let { binding, .. } = &expr.node else {
            unreachable!("built as a `let`")
        };
        let required = HashSet::from([binding.name.clone()]);
        let err = run_requiring(expr, &required).unwrap_err();
        assert!(
            matches!(&err.error, DeferError::NoFeedOrDefine(d) if d.base() == "d"),
            "expected NoFeedOrDefine(d), got {err:?}"
        );
        assert_eq!(err.node_id, decl);
    }

    /// Multiple feeds: copaired (distinct index sets, tagged apart).
    #[test]
    fn run_multiple_feeds_use_copair() {
        use crate::ccl::site::{Place, PlaceKind, Site};
        let fed = |index, value| {
            let place = Place {
                module: std::sync::Arc::from([]),
                bindings: std::sync::Arc::from([]),
                kind: PlaceKind::Feed,
                spelling: "d".into(),
                index,
            };
            Expr::feed_at("d", Occurrence::mint(), value, Some(Site::written(place)))
        };
        let body = Expr::expr_stmt(fed(0, lit(1)), Expr::expr_stmt(fed(1, lit(2)), var("d")));
        let expr = Expr::let_bind(
            "d",
            Occurrence::mint(),
            Expr::new(TypedExprNode::Defer),
            body,
        );
        let result = run(typed(expr)).unwrap();
        let s = symbolic(&result);
        assert!(
            s.contains("⊎") || s.contains("Union"),
            "should use union: {s}"
        );
    }

    // -----------------------------------------------------------------
    // `run`-boundary tests for the cluster algorithm and filter-feed Case
    // shapes.  These exercise the bulk of `extract_for_defer` /
    // `channelize_cluster` / `bind_cluster_at_scope` without going
    // through the full pipeline.
    // -----------------------------------------------------------------

    /// Cluster of three defers where channels reference each other in a
    /// chain (`a` depends on `b` depends on `c`). Each channel binds as a
    /// `Feed`-kind letrec group of its own, above every channel that reads it.
    #[test]
    fn run_three_defer_cluster_binds_in_dependency_order() {
        // ```
        // a: Feed(_)
        // b: Feed(_)
        // c: Feed(_)
        // a <<= b
        // b <<= c
        // c <<= [0, 1]
        // a
        // ```
        let inner = Expr::expr_stmt(
            Expr::define("a", Occurrence::mint(), var("b")),
            Expr::expr_stmt(
                Expr::define("b", Occurrence::mint(), var("c")),
                Expr::expr_stmt(
                    Expr::define("c", Occurrence::mint(), Expr::list(vec![lit(0), lit(1)])),
                    var("a"),
                ),
            ),
        );
        let with_c = Expr::let_bind(
            "c",
            Occurrence::mint(),
            Expr::new(TypedExprNode::Defer),
            inner,
        );
        let with_b = Expr::let_bind(
            "b",
            Occurrence::mint(),
            Expr::new(TypedExprNode::Defer),
            with_c,
        );
        let with_a = Expr::let_bind(
            "a",
            Occurrence::mint(),
            Expr::new(TypedExprNode::Defer),
            with_b,
        );
        let result = run(typed(with_a)).expect("cluster resolution should succeed");
        let s = symbolic(&result);
        let mut names = Vec::new();
        let mut at = &result;
        while let TypedExprNode::LetRec { bindings, body } = &at.node {
            names.push(
                bindings
                    .iter()
                    .map(|(b, _)| b.name.base())
                    .collect::<Vec<_>>(),
            );
            at = body;
        }
        assert_eq!(
            names,
            [["c"], ["b"], ["a"]],
            "each channel bound on its own, above its readers: {s}"
        );
        assert!(!s.contains("defer"), "no Defer should remain: {s}");
    }

    /// Mutually recursive defer cluster: `a <<= b; b <<= a` — an
    /// unsupported letrec.  Surfaces as `MutuallyRecursiveCycle`.
    #[test]
    fn run_mutual_cycle_is_error() {
        let inner = Expr::expr_stmt(
            Expr::define("a", Occurrence::mint(), var("b")),
            Expr::expr_stmt(Expr::define("b", Occurrence::mint(), var("a")), var("a")),
        );
        let with_b = Expr::let_bind(
            "b",
            Occurrence::mint(),
            Expr::new(TypedExprNode::Defer),
            inner,
        );
        let with_a = Expr::let_bind(
            "a",
            Occurrence::mint(),
            Expr::new(TypedExprNode::Defer),
            with_b,
        );
        let err = run(typed(with_a)).unwrap_err();
        assert!(
            matches!(err.error, DeferError::MutuallyRecursiveCycle(_)),
            "expected MutuallyRecursiveCycle, got {err:?}"
        );
    }

    // -----------------------------------------------------------------
    // `free_reads` — type-position refinement traversal
    // -----------------------------------------------------------------

    /// `free_reads` must descend into `user_annotation`
    /// refinement predicates.  Otherwise filter-feed channels (which
    /// stash a `Refinement(_, pred)` in `user_annotation`) hide their
    /// outer-let references from [`assert_no_shadowed_captures`], and a
    /// downstream shadow goes undetected.
    #[test]
    fn free_reads_descends_into_user_annotation_predicates() {
        // Build a trivial channel whose `user_annotation` carries a
        // predicate referencing `outer_n`:
        //   `Var("__chan")` with user_annotation = Fun(Refinement(Hole, pred(outer_n)), Hole)
        let pred = var("outer_n");
        let refinement = Refinement::born(Rc::new(pred));
        let annotated = Expr::var(Name::raw("__chan")).with_user_annotation(Type::fun(
            Type::refined_one(Type::Hole, refinement),
            Type::Hole,
        ));

        let free = crate::ccl::ccl_utils::free_reads(&annotated);
        assert!(
            free.contains(&Name::raw("outer_n")),
            "user_annotation predicate reference should be collected: got {free:?}"
        );
        // The expression node itself names `__chan` — also collected.
        assert!(
            free.contains(&Name::raw("__chan")),
            "expr node Var was missed: {free:?}"
        );
    }

    /// `free_reads` must descend into `expr.ty` refinement
    /// predicates (the type slot, not just `user_annotation`).
    #[test]
    fn free_reads_descends_into_ty_refinement_predicates() {
        let pred = var("inner_k");
        let refinement = Refinement::born(Rc::new(pred));
        let typed = Expr::lit(Lit::Unit).with_ty(Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(Type::refined_one(Type::Hole, refinement)),
            codomain: Box::new(Type::Hole),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        });
        let free = crate::ccl::ccl_utils::free_reads(&typed);
        assert!(
            free.contains(&Name::raw("inner_k")),
            "expr.ty predicate reference should be collected: got {free:?}"
        );
    }
}
