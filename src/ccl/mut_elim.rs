//! The unified letrec phase (v1) and its recognition-to-`Transact` step.
//!
//! Rewrites every direct-mirror mutation loop — `ExprStmt(For {…}, cont)`
//! with [`TypedExprNode::MutWrite`]s in the body — into a **causal
//! `LetRec`**: the accumulators' history over the loop's induction domain,
//! recursion causal by [`Builtin::GetPrevSeq`], trailing reads rewritten to a
//! [`Builtin::FinalRead`] of the completed history. This is the induction slice
//! of the phase in `src/ccl/design/mutability.md` ("mut_elim: eliminating
//! overwrite mutability"); transactions join it in a later step.
//!
//! The phase runs **after inlining** on a fully-typed tree and is
//! type-preserving: every constructed node is stamped with its concrete
//! type, and `compile_program` re-runs the strict `typecheck` behind it.
//!
//! A binding the loop body introduces stays a binding in the writer body, read
//! where it stands ([`sink_prefix`]). The rule and the kinds of binding that are
//! inlined instead are in `src/ccl/design/mutability.md`, "Loop-body bindings".
//!
//! The phase emits each binding **decision-factored** — the writer body is an
//! opaque tuple-param lambda applied to a `(guard, source)` snapshot, exactly
//! the shape `transact_phase` emits for a commit decision — so after
//! `lambda_elim` both domains share one normal form and recognition never has
//! to rebuild a body. See [`transform_loop`] for the emitted shape.
//!
//! [`crate::ccl::planning::plan_loops`] runs **after `lambda_elim`**, on the group's point-free
//! normal form, and lowers each group onto the domain-parameterized
//! [`TypedExprNode::Transact`] node (`let __hist = Transact{…} in …`),
//! whose induction domain op-conversion compiles to the changelog induction
//! store (the `Txn` domain, to the commit operator).
//!
//! **Why one `LetRec` travels post-elim, and why `Transact` still exists.**
//! Recognition anchors on the guard builtins (`get_prev_seq` / `get_prev_txn`
//! / `begin_<site>`), which are opaque like aggregates — `channelize`,
//! `lambda_elim`, `simplify` normalize *around* them without destroying the
//! scaffold. So one `LetRec` (bodies point-freed, group intact) travels from
//! the phase through `channelize` and `lambda_elim`, and recognition splits
//! each binding into its guard scaffold and its already-point-free writer body
//! (lifted verbatim) — retiring the former pointful/point-free double
//! representation and the encode⇄decode lockstep it required. Causality is
//! re-checked at recognition's wall by the point-free matcher
//! ([`crate::ccl::letrec::check_letrec_causal`]).
//!
//! `Transact` is recognition's **output** node, born post-elim and spanning
//! recognition → planning → op-conversion: it separates the mutable variable's *keys*
//! (each with its `init`) from the *writer body*, which is what lets `planning`
//! iterate-wrap the writer source and op-conversion build the engine. (Retiring
//! the node entirely would mean teaching planning's iteration staging to find
//! writer sources inside letrec bindings — deferred until something needs it.)

use crate::ccl::Label;
use crate::ccl::Occurrence;
use crate::ccl::RecordEntry;
use crate::ccl::feed_nest::FeedValue;
use crate::ccl::infer::solver::Closed;
use crate::ccl::place::{Place, PlaceRoot, WriteKind};
use crate::ccl::transact_phase::entry_accesses::{self, EntryPlan, Observer};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::ccl::Duplicate;
use crate::ccl::feed_nest::LoopFeed;
use crate::ccl::opaque_output;
use crate::ccl::{
    BaseType, BindingTransparency, Branch, Builtin, Expr, HistoryKind, Lit, Name, ProjKey, Type,
    TypedBinding, TypedExprNode,
    ccl_utils::{refresh_let_binder, synthesize_arm_predicate, unit_expr},
    letrec::check_letrec_causal,
    provenance::{self, NodeId, RecordingGuard, RewriteLabel},
    subst::Subst,
    symbolic::symbolic,
};

// ---------------------------------------------------------------------------
// Phase: For/MutWrite → LetRec
// ---------------------------------------------------------------------------

/// A `for` statement's whole expansion, minus what a nested recording claims:
/// the history binder and its guard, the decision variant, the writer lambda.
const LOOP_LABEL: RewriteLabel = "letrec.loop";

/// One accumulator's recurrence slot: its snapshot projection, its seed in the
/// guard, and its trailing final read.
const ACCUMULATOR_LABEL: RewriteLabel = "letrec.accumulator";

/// One feed's tap: the projected view of its field on the decision in an
/// induction loop, and the whole mapped source in an accumulator-free one.
const FEED_LABEL: RewriteLabel = "letrec.feed";

/// The shadowing `let` a mutable write outside any loop normalizes to.
const BARE_WRITE_LABEL: RewriteLabel = "letrec.bare_write";

/// The two nodes one statement occupies: the marker that *is* the statement
/// (`For`, `MutWrite`, `Feed`) and the `ExprStmt` holding it and the statements
/// after it.
///
/// A recording names a single node, and a statement's expansion is about both
/// of these. [`StmtSite::enter`] names the `ExprStmt` — the outermost node the
/// expansion replaces — and blames the marker, so the attribution carries the
/// construct's own span as well as the statement's and either node reaches the
/// products.
#[derive(Clone, Copy)]
pub(crate) struct StmtSite {
    /// The `For`/`MutWrite`/`Feed` marker: the statement itself.
    effect: NodeId,
    /// The `ExprStmt` holding `effect` and the statements after it. Equal to
    /// `effect` for a marker reached off any statement chain, where the marker
    /// stands as the whole site (see [`collect_writes_in`]).
    expr_stmt: NodeId,
}

impl StmtSite {
    /// Both ids are read before the destructure that moves the statement.
    fn new(expr_stmt: NodeId, effect: NodeId) -> Self {
        StmtSite { effect, expr_stmt }
    }

    /// Open a recording over what this statement became.
    ///
    /// The marker is blamed only when it is a node beside the named one. A site
    /// that fell back to the marker for both (see [`collect_writes_in`]) would
    /// otherwise put one pair in both the ancestry and the blame relation,
    /// which says nothing the ancestry edge does not already say.
    fn enter(self, label: RewriteLabel, nature: provenance::Nature) -> RecordingGuard {
        let g = provenance::enter(self.expr_stmt, label, nature);
        if self.effect != self.expr_stmt {
            g.blame(&[self.effect]);
        }
        g
    }

    /// Relate this statement to a recording another site opened: both of its
    /// nodes ride the blame column, so either answers with the products without
    /// claiming to have produced them.
    ///
    /// The enclosing construct uses this where it mints nothing of its own —
    /// [`transform_feed_only_loop`], where every product belongs to a feed and
    /// the `for` around them would otherwise reach nothing at all.
    fn blamed_in(self, g: &RecordingGuard) {
        g.blame(&[self.expr_stmt, self.effect]);
    }
}

/// Rewrite every direct-mirror loop in `expr` into a causal `LetRec`.
/// Trees without `For` nodes pass through untouched. Panics on malformed
/// marker shapes — lowering guarantees them, so a violation is a compiler
/// bug, not a user error.
///
/// `option` is `std`'s `Option` declaration ([`Declared`]).
pub fn run(expr: Expr, option: Option<&Rc<crate::ccl::nominal::NominalDecl>>) -> Expr {
    let expr = put_writes_on_spines(expr);
    assert_writes_on_spines(&expr, Spine::OutsideLoops);
    let mut declared = Declared::of(&expr, option);
    let mut out = rewrite(expr, &mut declared);
    // The rewrite turns every mutable read/write into an ordinary recurrence
    // read/commit at the mutable variable's *value* type, but the transient history
    // `Type::History { history_kind: Overwrite }` wrappers that rode the accumulator's
    // binding and any surviving reference (e.g. a trailing read the recurrence
    // re-points to the extracted final value) are stale afterward. Erase them
    // so no history reaches the strict `typecheck` (mirroring how
    // `channelize` erases a feed history). On this branch every mutable variable is an
    // induction accumulator consumed here; the transactional `Mut(V, Txn)` erasure
    // lands with `transact_phase`.
    erase_mut(&mut out);
    // Every value a mutable variable holds has a binder now, so a read binder's is nameable.
    crate::ccl::mut_read::reveal(&mut out);
    // Release-mode post-conditions (not `debug_assert!`): these are the phase's
    // contract with every downstream pass — a leaked `For`/`MutWrite` marker or
    // a surviving history is a miscompile, not a debug-only sanity check,
    // and `lambda_elim`'s catch-all would otherwise pass a leaked marker through
    // silently in a release build. Both are single O(n) tree walks. A reachable
    // program tripped the marker-residue invariant during review, so the
    // contract is enforced in all builds.
    assert!(
        !contains_marker(&out),
        "letrec phase post-condition violated: a For/MutWrite marker survived the phase"
    );
    assert!(
        !contains_mut_type(&out),
        "letrec phase post-condition violated: a history survived the phase"
    );
    // Every induction variable is a recurrence now, so nothing reads or writes one.
    crate::ccl::capabilities::discharge(&mut out, &|item| {
        use crate::ccl::capabilities::{Capability, Effect, Family};
        match item {
            Capability::Causes(e) => matches!(e, Effect::Write(_)),
            Capability::Requires(r) => {
                *r.trait_() == crate::ccl::infer::solver::traits::Trait::read()
            }
            Capability::Every(top) => matches!(top.family, Some(Family::Write | Family::Read)),
            Capability::Param(_) => false,
        }
    });
    out
}

/// Put every write of a mutable variable, and every feed in a for-loop body, on a statement
/// spine ([`Spine`]).
///
/// Inlining a call to a function that writes its argument leaves the write off the spine: under
/// the function's output binding, under another statement, or in the value of the binding that
/// holds the call's result.
///
/// ```text
/// def bump(p: Mut(Int)):
///     p := p + 1
///     p * 10
///
/// y = bump(&c)     is inlined as     y = (c := c + 1; c * 10)
///
///                  and becomes       c := c + 1
///                                    y = c * 10
/// ```
///
/// `rewrite`, [`WriterWalk`] and `crate::ccl::transact_phase` read a loop's writes off its spine.
/// A write left in a value is scoped to that value: the statements after the call read the
/// variable as if the call never wrote it.
///
/// A write in one branch of a `Case` cannot move ahead of the `Case`. Its binding moves into the
/// branches instead ([`push_bindings_into_writing_cases`]), except where a later walk merges the
/// `Case` where it stands. That depends on whether the `Case` is inside a writer body, so it is a
/// walk of its own, and [`flatten_spine`] carries the same distinction.
///
/// The transaction phase runs this before it compiles `with begin():` blocks, and the letrec
/// phase runs it first in [`run`].
pub(crate) fn put_writes_on_spines(expr: Expr) -> Expr {
    flatten_spine(
        push_bindings_into_writing_cases(peel_effectful_outputs(expr)),
        Spine::OutsideLoops,
    )
}

/// Replace each `let __output : 𝑇 = body in __output` by `body` where `body`
/// writes or feeds a variable, or holds a loop ([`opaque_output::output_body`]).
///
/// Inlining a writer leaves its body under that binding at the call site, so
/// the body's statements sit in the definiens of `__output` and not on the
/// spine. [`flatten_spine`] and [`WriterWalk`] read effects off the spine
/// only: a write left in the definiens is scoped to it and never reaches the
/// statements after the call. A binding over a `body` with none of the three
/// stays, since nothing in this phase reads into it.
fn peel_effectful_outputs(mut expr: Expr) -> Expr {
    expr.map_children(peel_effectful_outputs);
    match opaque_output::output_body(&expr) {
        Some(body) if holds_loop(body) || writes(body) || feeds(body) => opaque_output::peel(expr),
        _ => expr,
    }
}

/// Whether evaluating `e` writes a mutable variable ([`Expr::capabilities`]).
fn writes(e: &Expr) -> bool {
    writes_an_induction_variable(e) || writes_a_root_cell(e)
}

/// Whether evaluating `e` writes an induction variable ([`Expr::capabilities`]).
fn writes_an_induction_variable(e: &Expr) -> bool {
    use crate::ccl::capabilities::Effect;
    e.capabilities
        .set()
        .causes
        .iter()
        .any(|c| matches!(c, Effect::Write(_)))
}

/// Whether evaluating `e` writes a root cell ([`Expr::capabilities`]).
fn writes_a_root_cell(e: &Expr) -> bool {
    use crate::ccl::capabilities::Effect;
    e.capabilities
        .set()
        .causes
        .iter()
        .any(|c| matches!(c, Effect::WriteCell(_)))
}

/// Whether evaluating `e` causes an effect `target` picks out on a variable `e` does not bind
/// itself ([`Expr::capabilities`]). A write to a mutable variable `e` declares, or a feed to a
/// feed it binds, is `e`'s own and reaches nothing past it.
pub(crate) fn causes_past(
    e: &Expr,
    target: impl Fn(&crate::ccl::capabilities::Effect) -> Option<&Name>,
) -> bool {
    let set = e.capabilities.set();
    let targets: Vec<Name> = set
        .causes
        .iter()
        .filter_map(|c| target(c).cloned())
        .collect();
    if targets.is_empty() {
        return false;
    }
    let own = e.all_bound_names();
    targets.iter().any(|x| !own.contains(x))
}

/// Whether evaluating `e` feeds a feed ([`Expr::capabilities`]): one of the program's, or one
/// bound to a sink, whose contributions cause `AffectWorld`
/// ([`Effect::contributes_to_a_feed`](crate::ccl::capabilities::Effect::contributes_to_a_feed)
/// states the invariant this reads `AffectWorld` by).
fn feeds(e: &Expr) -> bool {
    e.capabilities
        .set()
        .causes
        .iter()
        .any(crate::ccl::capabilities::Effect::contributes_to_a_feed)
}

/// Whether evaluating `e` feeds a feed bound to a sink, which no scope binds: its contributions
/// cause `AffectWorld` (`docs/chl-spec.md`, "Output outside the program";
/// [`Effect::contributes_to_a_sink`](crate::ccl::capabilities::Effect::contributes_to_a_sink)).
fn feeds_a_sink(e: &Expr) -> bool {
    e.capabilities
        .set()
        .causes
        .iter()
        .any(crate::ccl::capabilities::Effect::contributes_to_a_sink)
}

/// Whether `e` holds a loop, which this phase compiles whatever the loop does.
fn holds_loop(e: &Expr) -> bool {
    matches!(e.node, TypedExprNode::For { .. }) || e.any_child(holds_loop)
}

/// Whether the subtree still contains a pre-phase marker node.
fn contains_marker(expr: &Expr) -> bool {
    matches!(
        expr.node,
        TypedExprNode::For { .. } | TypedExprNode::MutWrite { .. }
    ) || expr.any_child(contains_marker)
}

/// Whether `ty` holds an overwrite-law history, the type of a mutable variable.
fn ty_has_mut(ty: &Type) -> bool {
    ty.holds_type(&|ty| {
        matches!(
            ty,
            Type::History {
                history_kind: HistoryKind::Overwrite,
                ..
            }
        )
    })
}

/// Whether any type slot still carries a mutable `Type::History` — the
/// post-condition [`erase_mut`] establishes, checked over the *same*
/// [`Expr::walk_type_slots`] set the erasure uses so the two cannot disagree about
/// which slots exist. A `Feed` history is *not* the phase's concern (it is erased
/// later by `channelize`), so only [`HistoryKind::Overwrite`] counts here.
fn contains_mut_type(expr: &Expr) -> bool {
    let mut here = false;
    expr.walk_type_slots(|t| here |= ty_has_mut(t));
    here || expr.any_child(contains_mut_type)
}

/// Replace every transient mutable `Type::History { value, .. }` in
/// `ty` with its value type (recursively), leaving all other structure intact.
/// A `Feed` history is left untouched — `channelize` erases it later — but
/// its children are still walked (a mutable variable nested in a feed payload, though not
/// expected, is erased for totality).
fn erase_mut_in_type(ty: &mut Type) {
    if let Type::History {
        function,
        history_kind: HistoryKind::Overwrite,
    } = ty
    {
        let Type::Fun {
            codomain: value, ..
        } = std::mem::replace(function.as_mut(), Type::Hole)
        else {
            unreachable!("a history's function is an unrefined function")
        };
        *ty = *value;
        // The unwrapped value may itself be `Mut` (nested place types are not
        // expected, but erasure is total either way) — re-check this slot.
        return erase_mut_in_type(ty);
    }
    ty.walk_children_mut(erase_mut_in_type);
}

/// Erase every `Type::History` throughout `expr`, over **every** type slot each
/// node carries ([`Expr::walk_type_slots_mut`]) rather than an enumeration written
/// out here.
///
/// The enumeration matters because [`contains_mut_type`] — the release-mode
/// post-condition asserting this pass left no history behind — has to cover the
/// same set. Writing the set twice is how an eraser and its own checker come to
/// share a blind spot, at which point the check cannot observe what the erasure
/// missed. Sharing one walk makes that impossible: a slot either both erase and
/// check, or neither.
fn erase_mut(expr: &mut Expr) {
    expr.walk_type_slots_mut(erase_mut_in_type);
    expr.walk_children_mut(erase_mut);
}

/// Whether `e` is a bare mutable write.
fn is_mut_write(e: &Expr) -> bool {
    matches!(e.node, TypedExprNode::MutWrite { .. })
}

/// The statement spine [`flatten_spine`] normalizes, which fixes what it carries as direct
/// `ExprStmt` effects: every mutable write, and in a for-loop body every feed too.
///
/// A for-loop body is a writer body. [`WriterWalk`] reads its writes and feeds off its chain,
/// a feed becoming a tap on the path it sits on, so a feed inside a binding's value is one it
/// never meets. Outside a loop `channelize` collects a feed wherever it sits, and a feed chain
/// keeps its nesting, which channelize's contribution order follows.
///
/// A lambda's body is not a loop body's spine even inside one: a feed-only loop nested in a
/// loop body is a lambda whose feeds `channelize` takes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Spine {
    OutsideLoops,
    LoopBody,
}

impl Spine {
    /// Whether `e` is one of this spine's statements.
    fn statement(self, e: &Expr) -> bool {
        is_mut_write(e) || (self == Spine::LoopBody && matches!(e.node, TypedExprNode::Feed { .. }))
    }

    /// Whether evaluating `e` performs one of this spine's statements: writes an induction
    /// variable, or on a loop body's spine feeds a feed. Read off `e`'s capabilities
    /// ([`Expr::capabilities`]), so a write counts wherever inlining left it: past a leading
    /// binding, in a nested binding's definiens, under a mutable variable the writer body
    /// declares, in a statement `if` or `for`. Gates `flatten_spine`'s `Let`-hoist, so a pure
    /// `Let` (a join subplan) is left undisturbed. A feed a sink binds is bound outside every loop,
    /// so a contribution to it, `AffectWorld` ([`feeds_a_sink`]) or `Append` of it, always counts.
    fn performs(self, e: &Expr) -> bool {
        use crate::ccl::capabilities::Effect;
        self.statement(e)
            || (self == Spine::LoopBody && feeds_a_sink(e))
            || causes_past(e, |c| match c {
                Effect::Write(x) => x.binding(),
                Effect::Append(f) if self == Spine::LoopBody => Some(f),
                _ => None,
            })
    }
}

/// Whether some branch of a `Case` writes a mutable variable: the test for the rewrites that
/// take what follows a `Case` into its branches ([`push_binding_into_case`],
/// [`push_continuation_into_case`], [`splice_branch_value`]).
///
/// [`Spine::OutsideLoops`] on purpose: a branch that only feeds does not count. These rewrites
/// run only outside writer bodies (`push_writing_cases` stops at a loop body or a
/// `with begin():` block, and `hoist_writer_body` leaves a `Case` bound on [`Spine::LoopBody`]),
/// where `channelize` takes a feed wherever it sits. Inside one, [`WriterWalk`] merges a
/// feeding `Case` whole ([`is_writing_case`]).
fn some_branch_writes(branches: &[Branch]) -> bool {
    branches
        .iter()
        .any(|b| Spine::OutsideLoops.performs(&b.body))
}

/// Lift a `Case` branch's writes onto its own spine and put `cont` after them,
/// with the branch's terminal value substituted for `name`.
///
/// The dual of [`hoist_writer_body`], which lifts an *unconditional* writer body
/// out of a binding. A branch's writes cannot be lifted out — they are
/// conditional — so the binding and the continuation come in instead.
///
/// The terminal is **substituted**, not bound. What is substituted is pure: a
/// terminal `Case` that still writes is descended into instead, so every write
/// ends up ahead of the continuation on its own path.
fn splice_branch_value(name: &Name, branch: Expr, cont: Expr) -> Expr {
    match branch.node {
        // 1:1 reparents: the statement survives at a new spine position, so it
        // carries its id as a self-edge rather than a fresh mint.
        TypedExprNode::ExprStmt { expr, body } => Expr::expr_stmt_preserving(
            branch.node_id,
            *expr,
            splice_branch_value(name, *body, cont),
        ),
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => Expr::let_in_preserving(
            branch.node_id,
            binding,
            *bound_expr,
            splice_branch_value(name, *body, cont),
        ),
        // A terminal `Case` that writes: the paths continue into its branches, so
        // the continuation goes to each of them. Substituting the `Case` whole
        // would put a write inside the continuation's own expression.
        TypedExprNode::Case {
            scrutinee,
            mut branches,
            refuted,
        } if some_branch_writes(&branches) => {
            for br in branches.iter_mut() {
                let body = std::mem::take(&mut br.body);
                br.body = splice_branch_value(name, body, cont.duplicate());
            }
            let ty = branches
                .first()
                .map_or_else(|| branch.ty.clone(), |b| b.body.ty.clone());
            Expr {
                node: TypedExprNode::Case {
                    scrutinee,
                    branches,
                    refuted,
                },
                ty,
                ..branch
            }
        }
        other => {
            let terminal = Expr {
                node: other,
                ..branch
            };
            Subst::discharge_env_in_place(
                cont,
                &HashMap::from([(name.clone(), terminal)]),
                crate::ccl::Ids::Fresh,
            )
        }
    }
}

/// Splice `let binding = ⟨terminal⟩ in body` into the *terminal* position of a
/// spliced borrowing writer body, lifting every leading statement
/// (`ExprStmt` effect) and intermediate binding (`Let`) onto the outer
/// statement spine in order. The writer body's terminal value becomes
/// `binding`'s bound value; a body ending in a bare `MutWrite` has value `unit`
/// (its mutable variable's final state is unobserved through the binding).
///
/// This is the general form of the flat-spine hoist. Widening an intermediate
/// binding's scope over `body` is sound post-uniquify: the intermediate is a
/// fresh callee-local, and `body` (the caller's continuation) never references
/// it. The writes are sequenced *before* binding — a mutable write reads the
/// *previous* value, so it never observes the binder — preserving evaluation
/// order and scope.
fn hoist_writer_body(binding: TypedBinding, writer_body: Expr, body: Expr, spine: Spine) -> Expr {
    // A mutable variable the writer body declares scopes over the continuation too: its
    // binder is unique, so nothing there names it.
    if matches!(writer_body.node, TypedExprNode::MutDecl { .. }) {
        let mut decl = writer_body;
        let TypedExprNode::MutDecl { body: cont, .. } = &mut decl.node else {
            unreachable!("matched as a `MutDecl`")
        };
        let taken = std::mem::take(&mut **cont);
        **cont = hoist_writer_body(binding, taken, body, spine);
        decl.ty = cont.ty.clone();
        return decl;
    }
    match writer_body.node {
        // 1:1 reparents — carry the input node's id (a preserve, not a mint): the
        // statement/binding survives at a new spine position, so its source span
        // and provenance carry over as a self-edge rather than a fresh untracked node.
        TypedExprNode::ExprStmt {
            expr: effect,
            body: cont,
        } => Expr::expr_stmt_preserving(
            writer_body.node_id,
            *effect,
            hoist_writer_body(binding, *cont, body, spine),
        ),
        TypedExprNode::Let {
            binding: inner,
            bound_expr: def,
            body: cont,
        } => Expr::let_in_preserving(
            writer_body.node_id,
            inner,
            *def,
            hoist_writer_body(binding, *cont, body, spine),
        ),
        // A bare writer terminal: its value is `unit`. The write itself moves to
        // a new spine position, keeping its id, source span and provenance.
        _ if spine.statement(&writer_body)
            || matches!(writer_body.node, TypedExprNode::For { .. }) =>
        {
            Expr::expr_stmt(writer_body, Expr::let_in(binding, unit_expr(), body))
        }
        // A writing `Case` in terminal position. Its writes are conditional, so
        // the arms above cannot lift them out. In a writer body the `Case` stays
        // bound, and the writer walk merges it. Elsewhere the binding and the
        // continuation go in instead, which is [`push_binding_into_case`]'s
        // rewrite. That pattern-match reads a `Let`'s bound expression directly and
        // so misses the shape where a binding sits between the `Let` and the `Case`
        // — a `match` whose scrutinee A-normalization named, for one.
        TypedExprNode::Case { .. } if spine == Spine::LoopBody || merges_in_place(&writer_body) => {
            Expr::let_in(binding, writer_body, body)
        }
        TypedExprNode::Case { .. } => push_binding_into_branches(&binding.name, writer_body, body),
        // A pure terminal value: bind it directly.
        _ => {
            // A writing terminal no arm above sequences, a writer inside an operand,
            // would come back unchanged, and `flatten_spine` re-running on it would
            // never converge. Inlining keeps a writer bound ahead of what reads past it
            // (`crate::ccl::inline`'s read-once guards), so none reaches here.
            assert!(
                !spine.performs(&writer_body),
                "a write off the statement spine: inlining left a writer in value position, \
                 in {}",
                symbolic(&writer_body)
            );
            Expr::let_in(binding, writer_body, body)
        }
    }
}

/// Push the binding and the continuation of a `Let`-bound `Case` whose branches
/// write into those branches, so each write's advance scopes over them.
///
/// A write is a shadowing advance over the rest of the scope it sits in, and a
/// branch's scope ends at the value the binding takes, so the update would reach
/// nothing after the `Let`. [`splice_branch_value`] does the per-branch splice:
/// the branch's writes lift onto its own spine and its terminal is substituted
/// into the continuation.
///
/// **Not applied inside a writer body**, as [`push_continuation_into_case`] is not:
/// [`WriterWalk`] merges the bound value there (`walk_value_case`). Outside one it is
/// applied only to a `Case` that does not merge in place ([`merges_in_place`]).
///
/// The `Case` then takes the continuation's type. A continuation yielding
/// nothing leaves it in effect position, which is where `WriterWalk` reads
/// a guard-`Case`; one yielding a value leaves it where the `Let` stood.
fn push_binding_into_case(e: &mut Expr) -> Option<Expr> {
    let applies = matches!(&e.node, TypedExprNode::Let { bound_expr, .. }
        if matches!(&bound_expr.node, TypedExprNode::Case { branches, .. }
            if some_branch_writes(branches))
            && !merges_in_place(bound_expr));
    if applies {
        let let_id = e.node_id();
        let e = std::mem::take(e);
        let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = e.node
        else {
            unreachable!()
        };
        // The rewrite duplicates the continuation once per branch, so only the
        // `Case` itself survives 1:1 — it is mutated in place, keeping its id,
        // type and annotation. Every copy of the binding and the continuation is
        // a mint standing in for the `Let` being pushed down, which is what the
        // recording names. `Machinery`, because the copies are plumbing that
        // restores the flat-spine invariant rather than anything the user wrote.
        let pushed = {
            let _g = provenance::enter(
                let_id,
                "letrec.push_binding_into_case",
                provenance::Nature::Machinery,
            );
            push_binding_into_branches(&binding.name, *bound_expr, *body)
        };
        return Some(pushed);
    }
    None
}

/// Splice `cont` into every branch of a writing `case`, with the branch's
/// terminal substituted for `name`, and give the `Case` `cont`'s type.
///
/// The rewrite behind [`push_binding_into_case`], shared with
/// [`hoist_writer_body`]'s `Case` arm so the two spell one rewrite: both reach a
/// `Let` whose value is a writing `Case`, and which of them sees it first depends
/// only on whether another binding sits in between.
///
/// A continuation yielding nothing leaves the `Case` in effect position, which is
/// where `WriterWalk` reads a guard-`Case`; one yielding a value leaves it
/// where the `Let` stood.
///
/// The caller opens the provenance recording, because the two name different
/// rewrites: only the `Case` survives 1:1 here, and every copy of the binding and
/// the continuation is a mint standing in for the node being dissolved.
fn push_binding_into_branches(name: &Name, mut case: Expr, cont: Expr) -> Expr {
    let TypedExprNode::Case { branches, .. } = &mut case.node else {
        unreachable!("callers match a `Case` before calling")
    };
    for br in branches.iter_mut() {
        let branch_body = std::mem::take(&mut br.body);
        br.body = splice_branch_value(name, branch_body, cont.duplicate());
    }
    case.ty = cont.ty.clone();
    if matches!(case.ty, Type::Base(BaseType::Unit)) {
        Expr::expr_stmt(case, unit_expr())
    } else {
        case
    }
}

/// Put the continuation of a statement-position `Case` whose branches write
/// inside those branches, so each write's advance scopes over it.
///
/// The statement-position sibling of [`push_binding_into_case`]. `if p: acc +=
/// e else: acc += f` lowers to `Case[…]; rest`, and a write in a branch advances
/// the variable only to the end of that branch, so `rest` reads the entering
/// value. Splicing `rest` onto each branch's terminal — the branches are
/// statement chains, so [`splice_after_unit`] does it — makes the `Case` yield
/// what `rest` yields and puts every write ahead of it.
///
/// **Not applied inside a writer body** — a for-loop body or a `with begin():` block —
/// where this exact shape is what `WriterWalk` merges into one writer decision. The
/// rewrite is for the positions no writer walks, the top level and a function body, and
/// there only for a `Case` that does not merge in place ([`merges_in_place`]).
fn push_continuation_into_case(e: &mut Expr) -> Option<Expr> {
    let applies = matches!(&e.node, TypedExprNode::ExprStmt { expr: effect, .. }
        if matches!(&effect.node, TypedExprNode::Case { branches, .. }
            if some_branch_writes(branches))
            && !merges_in_place(effect));
    if !applies {
        return None;
    }
    let stmt_id = e.node_id();
    let taken = std::mem::take(e);
    let TypedExprNode::ExprStmt { expr: effect, body } = taken.node else {
        unreachable!("guarded by the match above")
    };
    // Recorded as `push_binding_into_case` does, the `ExprStmt` standing in for
    // the `Let` as the node being dissolved.
    let pushed = {
        let _g = provenance::enter(
            stmt_id,
            "letrec.push_continuation_into_case",
            provenance::Nature::Machinery,
        );
        let mut case = *effect;
        let TypedExprNode::Case { branches, .. } = &mut case.node else {
            unreachable!("guarded by the match above")
        };
        for br in branches.iter_mut() {
            let branch_body = std::mem::take(&mut br.body);
            br.body = splice_after_unit(branch_body, body.as_ref().duplicate());
        }
        case.ty = body.ty.clone();
        case
    };
    Some(pushed)
}

/// Lift a statement's leading bindings out of **effect** position:
/// `ExprStmt(Let(𝑥, 𝑒, rest), 𝑐)` becomes `Let(𝑥, 𝑒, ExprStmt(rest, 𝑐))`,
/// everywhere in `expr`.
///
/// Inlining a multi-statement function body at a bare call statement
/// (`transfer(a, b, 30)`) splices the whole body into the effect slot, and
/// A-normalization makes that body start with a binding whenever any operand
/// is compound (`let __anf = [unit] in for … do …`). The binding's scope then
/// ends at the statement, so anything later in the spine that reads it — a
/// store's `Transact`, which `transact_phase` places at the tail, a write the letrec phase
/// moves — names a binder it sits outside of.
///
/// [`flatten_spine`] performs the same reassociation gated on the statement
/// performing a mutable write, which is the letrec phase's own need. This is
/// the ungated form, for a caller that walks the spine for something other
/// than writes.
pub(crate) fn lift_bindings_out_of_effect_position(mut expr: Expr) -> Expr {
    expr.map_children(lift_bindings_out_of_effect_position);
    let TypedExprNode::ExprStmt { expr: effect, .. } = &expr.node else {
        return expr;
    };
    if !matches!(effect.node, TypedExprNode::Let { .. }) {
        return expr;
    }
    // A 1:1 reparent, as in `flatten_spine`: the `Let` and the `ExprStmt` both
    // survive at new spine positions, so both carry their ids.
    let stmt_id = expr.node_id();
    let TypedExprNode::ExprStmt {
        expr: effect,
        body: cont,
    } = expr.node
    else {
        unreachable!("guarded above")
    };
    let let_id = effect.node_id();
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body: rest,
    } = effect.node
    else {
        unreachable!("guarded above")
    };
    let inner = Expr::expr_stmt_preserving(stmt_id, *rest, *cont);
    lift_bindings_out_of_effect_position(Expr::let_in_preserving(
        let_id,
        binding,
        *bound_expr,
        inner,
    ))
}

/// Turn each `let x = write in body` whose `x` `body` does not read into the statement
/// `write; body`.
///
/// A `def` whose last statement is a write has that write as its value, which inlining binds to
/// the function's output binder: `let __output : Unit = stock := e in unit`. The write is then a
/// binding's value rather than a statement of the block it was inlined into. Its value is `Unit`,
/// so where nothing reads the binder the statement says the same, and puts the write on the spine
/// where `transact_phase` orders a block's writes. A 1:1 reparent: the `ExprStmt` takes the
/// `Let`'s id.
pub(crate) fn sequence_bound_writes(mut expr: Expr) -> Expr {
    expr.map_children(sequence_bound_writes);
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &expr.node
    else {
        return expr;
    };
    if !matches!(
        bound_expr.node,
        TypedExprNode::MutWrite { .. } | TypedExprNode::Feed { .. }
    ) || crate::ccl::ccl_utils::is_free(&binding.name, body)
    {
        return expr;
    }
    let id = expr.node_id();
    let TypedExprNode::Let {
        bound_expr, body, ..
    } = expr.node
    else {
        unreachable!("matched a `Let` above")
    };
    Expr::expr_stmt_preserving(id, *bound_expr, *body)
}

/// Apply [`push_binding_into_case`] and [`push_continuation_into_case`]
/// everywhere in `expr`.
///
/// `transact_phase` runs before the letrec phase and walks a `with begin():`
/// block itself, so a write inside a `Case` bound there has to be on a spine
/// before that walk reaches it. The letrec phase normalizes again through
/// [`flatten_spine`], because inlining between the two can bury a fresh one.
fn push_bindings_into_writing_cases(expr: Expr) -> Expr {
    push_writing_cases(expr, false)
}

/// `in_writer_body` gates both rewrites: in a for-loop body or a `with begin():` block, a
/// writing `Case` is the writer's, and [`WriterWalk`] merges it there, a `Let`-bound one as a
/// statement one. Pushing the continuation into its branches instead copies it once per
/// branch, so a chain of them is exponential in its length.
fn push_writing_cases(mut expr: Expr, in_writer_body: bool) -> Expr {
    // A loop's source is evaluated outside its body, so only the body crosses
    // into the recurrence's scope. Neither rewrite matches a `For`, so this
    // arm is done once its two children are.
    if let TypedExprNode::For { iter, body, .. } = &mut expr.node {
        let taken_iter = std::mem::take(&mut **iter);
        **iter = push_writing_cases(taken_iter, in_writer_body);
        let taken_body = std::mem::take(&mut **body);
        **body = push_writing_cases(taken_body, true);
        return expr;
    }
    if let TypedExprNode::Begin { body, .. } = &mut expr.node {
        let taken_body = std::mem::take(&mut **body);
        **body = push_writing_cases(taken_body, true);
        return expr;
    }
    // Children before this node: pushing a nested `Case` lifts its writes onto
    // the branch spine of the `Case` enclosing it.
    expr.map_children(|c| push_writing_cases(c, in_writer_body));
    if in_writer_body {
        return expr;
    }
    if let Some(pushed) = push_binding_into_case(&mut expr) {
        return push_writing_cases(pushed, in_writer_body);
    }
    if let Some(pushed) = push_continuation_into_case(&mut expr) {
        return push_writing_cases(pushed, in_writer_body);
    }
    expr
}

/// **Flat-spine invariant (load-bearing).** On every statement spine, each
/// mutable write (`MutWrite`) must appear as the *direct* `expr` child of an
/// `ExprStmt` — never buried under another `ExprStmt`, nor as a `Let`/terminal
/// bound-expression.
///
/// Lowering emits a *bare* `MutWrite` (no continuation) for a borrowing
/// writer's final statement so inlining can splice the writer's body into its
/// call site (see `lower_final_stmt`). Post-inline, that splice can land the
/// write off the spine in several shapes; `flatten_spine` commutes each back on
/// via conversions applied to a fixpoint:
///
/// - `ExprStmt(ExprStmt(𝑤, 𝑏), 𝑐)  →  ExprStmt(𝑤, ExprStmt(𝑏, 𝑐))` — a
///   multi-statement writer body (`def f(c): c += 1; c += 2`) spliced as one
///   effect.
/// - A `Let` bound to a *value-position* writer body (`y = f(c)`) that performs a
///   mutable write ([`Spine::performs`]): `hoist_writer_body` splices `let y =
///   ⟨terminal⟩ in k` into the body's terminal position, lifting its leading
///   statements, intermediate bindings and mutable variable declarations onto the
///   outer spine. A lifted binding whose own definiens writes is hoisted in turn
///   (two writer calls in one function's body), and a statement `if` or `for` lands
///   on the spine as a statement. A write left in the definiens would be scoped to it
///   and never reach the statements after the call.
///
/// and terminalizes a value-position write (a trailing `cnt += 1` with no
/// read, whose final state is unobserved):
///
/// - `MutWrite(..)                  →  ExprStmt(MutWrite(..), unit)`.
///
/// The `Let`-hoist is gated on [`Spine::performs`]: only a genuine writer body
/// is reassociated. Outside a loop, `Feed`/`Define`-headed `ExprStmt` chains keep their
/// nesting — channelize collects feeds outermost-first, so reassociating them would
/// reorder channel contributions — and a pure `Let` (e.g. a join subplan) holds
/// no statement on its spine, so it is left undisturbed. Inside a for-loop body a feed is
/// moved as a write is ([`Spine`]). After this pass the only `MutWrite`s in the tree, and
/// the only `Feed`s in a loop body, are `ExprStmt` effects, so `rewrite` and `WriterWalk`
/// never meet one in value position. The one exception is a `Let`-bound writing `Case`,
/// which stays bound inside a writer body ([`Spine::LoopBody`]) for `WriterWalk` to merge,
/// and outside one where it merges in place for `rewrite` ([`merges_in_place`]).
fn flatten_spine(mut e: Expr, spine: Spine) -> Expr {
    // As in `push_writing_cases`: a loop body is a writer body, whose `Let`-bound writing
    // `Case` the writer walk merges where it stands.
    if let TypedExprNode::For { iter, body, .. } = &mut e.node {
        let taken_iter = std::mem::take(&mut **iter);
        **iter = flatten_spine(taken_iter, spine);
        let taken_body = std::mem::take(&mut **body);
        **body = flatten_spine(taken_body, Spine::LoopBody);
        return e;
    }
    if let TypedExprNode::Lambda { body, .. } = &mut e.node {
        let taken_body = std::mem::take(&mut **body);
        **body = flatten_spine(taken_body, Spine::OutsideLoops);
        return e;
    }
    // A nested sequence that performs an outer write must join the enclosing spine,
    // even when its first effect is itself a computation or a nested writer call.
    // Reassociate the sequence before descending so its writes reach the continuation.
    if let TypedExprNode::ExprStmt { expr: effect, .. } = &e.node
        && let TypedExprNode::ExprStmt { expr: first, .. } = &effect.node
        && (spine.statement(first) || spine.performs(effect))
    {
        // Re-association is a 1:1 reparent (two `ExprStmt` wrappers in, two out):
        // carry both ids so the statements survive as self-edges, not fresh mints.
        let outer_id = e.node_id();
        let TypedExprNode::ExprStmt { expr: effect, body } = e.node else {
            unreachable!()
        };
        let inner_id = effect.node_id();
        let TypedExprNode::ExprStmt { expr: a, body: b } = effect.node else {
            unreachable!()
        };
        let inner = Expr::expr_stmt_preserving(inner_id, *b, *body);
        return flatten_spine(Expr::expr_stmt_preserving(outer_id, *a, inner), spine);
    }
    // Lift a writer body's leading binding out of *effect* position. A
    // borrowing writer called as a bare statement (`f(&cnt)`) whose body
    // computes an intermediate first splices as `ExprStmt(Let(tmp, e, …write…),
    // cont)` — a `Let`-chain in effect position. Re-associate the binding onto
    // the spine (`Let(tmp, e, ExprStmt(…write…, cont))`) so the write lands as a
    // direct `ExprStmt` effect; recursion handles further nesting. Gated on the
    // effect performing a mutable write, so an ordinary `ExprStmt(let-subplan, …)`
    // (which holds no `MutWrite`) is untouched.
    if let TypedExprNode::ExprStmt { expr: effect, .. } = &e.node
        && matches!(effect.node, TypedExprNode::Let { .. })
        && spine.performs(effect)
    {
        // A 1:1 reparent: the `Let` and the outer `ExprStmt` both survive at new
        // spine positions — carry their ids (preserve, not mint).
        let outer_id = e.node_id();
        let TypedExprNode::ExprStmt {
            expr: effect,
            body: cont,
        } = e.node
        else {
            unreachable!()
        };
        let let_id = effect.node_id();
        let TypedExprNode::Let {
            binding,
            bound_expr,
            body: rest,
        } = effect.node
        else {
            unreachable!()
        };
        let inner = Expr::expr_stmt_preserving(outer_id, *rest, *cont);
        return flatten_spine(
            Expr::let_in_preserving(let_id, binding, *bound_expr, inner),
            spine,
        );
    }
    // Bind a writing slot evaluated before its node ahead of the node, where the `Let`-hoist
    // below lifts its writes onto the spine.
    if let Some(bound) = bind_writing_first_slot(&mut e, spine) {
        return flatten_spine(bound, spine);
    }
    // Hoist mutable writes out of a value-position writer body bound by a `Let`
    // (`y = f(c)`). `Spine::performs` fires for a genuine writer body only —
    // one that heads the write, sequences it after siblings, or computes an
    // intermediate first — never for a pure `Let`. A `with begin():` block in value position
    // stays bound: its writes commit together with its value, and `crate::ccl::transact_phase`
    // compiles it where it stands.
    if let TypedExprNode::Let { bound_expr, .. } = &e.node
        && spine.performs(bound_expr)
        && !matches!(bound_expr.node, TypedExprNode::Begin { .. })
        && !(matches!(bound_expr.node, TypedExprNode::Case { .. })
            && (spine == Spine::LoopBody || merges_in_place(bound_expr)))
    {
        let let_id = e.node_id();
        let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = e.node
        else {
            unreachable!()
        };
        // Unlike the two reassociations above, this one is not 1:1: the hoist
        // splices `let y = ⟨terminal⟩` into the body's terminal position and
        // wraps the lifted write in a statement, so it *mints* — the `ExprStmt`,
        // the spliced `let`, and its `unit` value. They stand in for the `Let`
        // being hoisted, so the recording names it. `Machinery`, because the spliced
        // binding is plumbing that restores the flat-spine invariant rather than
        // anything the user wrote.
        //
        // The recursion is outside the recording, so a nested hoist attributes to its
        // own `Let`.
        let hoisted = {
            let _g = provenance::enter(
                let_id,
                "letrec.hoist_writer_body",
                provenance::Nature::Machinery,
            );
            hoist_writer_body(binding, *bound_expr, *body, spine)
        };
        return flatten_spine(hoisted, spine);
    }
    // A bare write reached in value/terminal position: it is a `Unit`-valued
    // statement, not a value to bind.
    if spine.statement(&e) {
        // The write keeps its own id and becomes the effect; the `ExprStmt` and
        // the `unit` body are new, and they exist to put this write in statement
        // position. So the recording names the write.
        let write_id = e.node_id();
        let terminalized = {
            let _g = provenance::enter(
                write_id,
                "letrec.terminalize_write",
                provenance::Nature::Machinery,
            );
            Expr::expr_stmt(e, unit_expr())
        };
        return flatten_spine(terminalized, spine);
    }
    // Pass-through — recurse in place so this node's own `ty`/annotation are
    // preserved (rebuilding would drop them, corrupting e.g. join subplans).
    // An `ExprStmt` needs its effect handled specially: a `MutWrite` effect is
    // already on-spine, so we flatten *within* it rather than passing the write
    // itself to `flatten_spine` (which would wrongly terminalize it).
    if let TypedExprNode::ExprStmt { expr: effect, body } = &mut e.node {
        // A loop statement goes through the `For` arm above, which marks its body a
        // writer body.
        if matches!(effect.node, TypedExprNode::For { .. }) {
            let taken = std::mem::take(&mut **effect);
            **effect = flatten_spine(taken, spine);
        } else {
            effect.map_children(|c| flatten_spine(c, spine));
        }
        let taken = std::mem::take(&mut **body);
        **body = flatten_spine(taken, spine);
        return e;
    }
    e.map_children(|c| flatten_spine(c, spine));
    e
}

/// `let 𝑣 = 𝑠 in 𝑒[𝑠 := 𝑣]`, for the slot `𝑠` of `e` evaluated before the rest of its node, where
/// `𝑠` performs a write: a mutable variable's initial value, a loop's source, a write's or a
/// feed's value, a `Case`'s scrutinee or its first guard. A-normalization names an operand
/// but leaves these slots, which bind or test a value of their own, as written, so a writer
/// call there inlines into the slot, off the spine. The node is `e` itself, a statement `e`
/// sequences, or a `Case` `e` binds. `None` where no such slot writes.
fn bind_writing_first_slot(e: &mut Expr, spine: Spine) -> Option<Expr> {
    fn first_slot(node: &mut Expr) -> Option<&mut Expr> {
        match &mut node.node {
            TypedExprNode::MutDecl { init, .. } => Some(&mut **init),
            TypedExprNode::For { iter, .. } => Some(&mut **iter),
            TypedExprNode::MutWrite { value, .. } | TypedExprNode::Feed { value, .. } => {
                Some(&mut **value)
            }
            TypedExprNode::Case {
                scrutinee: Some(scrutinee),
                ..
            } => Some(&mut **scrutinee),
            TypedExprNode::Case {
                scrutinee: None,
                branches,
                ..
            } => branches.first_mut().map(|b| &mut b.guard),
            _ => None,
        }
    }
    let node_id = e.node_id();
    let slot = match &mut e.node {
        TypedExprNode::MutDecl { .. } => first_slot(e)?,
        TypedExprNode::ExprStmt { expr, .. } => first_slot(expr)?,
        TypedExprNode::Let { bound_expr, .. }
            if matches!(bound_expr.node, TypedExprNode::Case { .. }) =>
        {
            first_slot(bound_expr)?
        }
        _ => return None,
    };
    if !spine.performs(slot) {
        return None;
    }
    let _g = provenance::enter(
        node_id,
        "letrec.bind_first_slot",
        provenance::Nature::Machinery,
    );
    let name = Name::fresh("__slot");
    let ty = slot.ty.clone();
    let value = std::mem::replace(slot, tvar(&name, ty.clone()));
    let rest = std::mem::take(e);
    Some(Expr::let_in(binding(name, ty), value, rest))
}

/// Panic on a write `flatten_spine` left off a spine, which the phase would scope to the
/// expression holding it and drop. `e` stands on a spine of kind `spine`: each statement there is
/// a write, a feed, a loop, a `Case` or a block, whose own bodies are spines, and every other
/// expression is a value, which performs no write of a variable bound outside it
/// ([`Spine::performs`]); what such a value declares itself stands on its own spines.
fn assert_writes_on_spines(e: &Expr, spine: Spine) {
    fn value(v: &Expr, spine: Spine) {
        assert!(
            !spine.performs(v),
            "a write off the statement spine, which `flatten_spine` puts every write on: {}",
            symbolic(v)
        );
        assert_writes_on_spines(v, spine);
    }
    fn statement(s: &Expr, spine: Spine) {
        match &s.node {
            TypedExprNode::MutWrite { value: v, .. } | TypedExprNode::Feed { value: v, .. } => {
                value(v, spine)
            }
            TypedExprNode::For { iter, body, .. } => {
                value(iter, spine);
                assert_writes_on_spines(body, Spine::LoopBody);
            }
            TypedExprNode::Case {
                scrutinee,
                branches,
                ..
            } => {
                if let Some(scrutinee) = scrutinee {
                    value(scrutinee, spine);
                }
                for b in branches {
                    value(&b.guard, spine);
                    assert_writes_on_spines(&b.body, spine);
                }
            }
            TypedExprNode::Begin { body, .. } => assert_writes_on_spines(body, spine),
            _ => assert_writes_on_spines(s, spine),
        }
    }
    match &e.node {
        TypedExprNode::ExprStmt { expr, body } => {
            statement(expr, spine);
            assert_writes_on_spines(body, spine);
        }
        TypedExprNode::Let {
            bound_expr, body, ..
        } => {
            if is_writing_case(bound_expr) {
                statement(bound_expr, spine);
            } else {
                value(bound_expr, spine);
            }
            assert_writes_on_spines(body, spine);
        }
        TypedExprNode::MutDecl { init, body, .. } => {
            value(init, spine);
            assert_writes_on_spines(body, spine);
        }
        TypedExprNode::Lambda { body, .. } => assert_writes_on_spines(body, Spine::OutsideLoops),
        TypedExprNode::For { .. }
        | TypedExprNode::Case { .. }
        | TypedExprNode::Begin { .. }
        | TypedExprNode::MutWrite { .. }
        | TypedExprNode::Feed { .. } => statement(e, spine),
        TypedExprNode::LetRec { bindings, body } => {
            for (_, definition) in bindings {
                value(definition, spine);
            }
            assert_writes_on_spines(body, spine);
        }
        _ => e.walk_children(|c| value(c, spine)),
    }
}

fn rewrite(mut expr: Expr, declared: &mut Declared) -> Expr {
    let stmt_id = expr.node_id();
    // A writing `if` or `match` no writer walks, bound by a `let` or in statement
    // position, merges where it stands ([`merge_writing_case`]).
    if let TypedExprNode::Let { bound_expr, .. } = &expr.node
        && is_writing_case(bound_expr)
        && merges_in_place(bound_expr)
    {
        let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = expr.node
        else {
            unreachable!("matched as a `Let`")
        };
        let _g = provenance::enter(
            stmt_id,
            "letrec.merge_writing_case",
            provenance::Nature::Machinery,
        );
        return merge_writing_case(Some(binding), *bound_expr, *body, declared);
    }
    if let TypedExprNode::ExprStmt { expr: effect, .. } = &expr.node
        && is_writing_case(effect)
        && merges_in_place(effect)
    {
        let TypedExprNode::ExprStmt { expr: effect, body } = expr.node else {
            unreachable!("matched as an `ExprStmt`")
        };
        let _g = provenance::enter(
            stmt_id,
            "letrec.merge_writing_case",
            provenance::Nature::Machinery,
        );
        return merge_writing_case(None, *effect, *body, declared);
    }
    if let TypedExprNode::ExprStmt { expr: effect, body } = expr.node {
        let site = StmtSite::new(stmt_id, effect.node_id());
        if let TypedExprNode::For {
            position,
            target,
            iter,
            body: loop_body,
        } = effect.node
        {
            // The recording names the statement: the causal `LetRec` replaces it.
            // `blame` names the `For` so the products resolve to the loop
            // keyword's span, not the statement's — [`StmtSite::enter`].
            //
            // What this recording adopts is the loop's own scaffolding: the
            // history binder and its guard, the decision variant, the writer
            // lambda. A product belonging to one body construct is recorded
            // against that construct instead, under a nested recording opened
            // inside this one ([`fold_induction_loop`]).
            //
            // There is deliberately no drop-path test. Whether the whole loop
            // vanishes — no accumulator, no feed, e.g. a transaction-emptied
            // `For` — is read off the live-set difference, so this site does not
            // predict it. Predicting it meant re-running `collect_writes` and
            // the loop body's capabilities here to guess what `transform_loop` would decide
            // ~140 lines away.
            let _g = site.enter(LOOP_LABEL, provenance::Nature::Expansion);
            return transform_loop(site, *position, target, *iter, *loop_body, *body, declared);
        }
        // A `MutWrite` outside any `For` is a *sequential* mutation — a
        // top-level `cnt += 1`, or an inlined borrowing writer
        // (`bump(&cnt)`) spliced between statements. There is no recurrence to
        // build; normalize it to a shadowing `let` (see `normalize_bare_write`).
        if let TypedExprNode::MutWrite { place, value, kind } = effect.node {
            // The shadowing `let` this mints is captured against the statement
            // node it replaces, with the `MutWrite` blamed. Neither is claimed
            // dead: both are absent from the output tree, so the boundary
            // difference reports them.
            let _g = site.enter(BARE_WRITE_LABEL, provenance::Nature::Machinery);
            return normalize_bare_write(place, *value, kind, *body, declared);
        }
        // Not a loop/write statement: rebuild and recurse.
        expr.node = TypedExprNode::ExprStmt {
            expr: Box::new(rewrite(*effect, declared)),
            body: Box::new(rewrite(*body, declared)),
        };
        return expr;
    }
    // A mutable variable introduction becomes an ordinary value binding. After
    // elimination the mutable variable *is* its seed: every read and write in the body
    // has been rewritten into the recurrence (inside a loop) or a shadowing
    // advance (sequentially), so nothing is left that needs the mutable variable to be
    // distinguishable from a `let`. `erase_mut` then strips the history off the
    // binder slot.
    //
    // This is where the surface marker dies, and it is the whole reason the
    // introduction is a node: recognizing it used to mean asking whether a `Let`
    // carried a `Mut` annotation.
    if let TypedExprNode::MutDecl {
        binding,
        init,
        body,
        ..
    } = expr.node
    {
        expr.node = TypedExprNode::Let {
            binding,
            bound_expr: Box::new(rewrite(*init, declared)),
            body: Box::new(rewrite(*body, declared)),
        };
        return expr;
    }
    // A bare `MutWrite` never reaches value position here: `flatten_spine`
    // (run first in `run`) commutes every mutable write onto the spine as a
    // direct `ExprStmt` effect, terminalizing a value-position write to
    // `ExprStmt(MutWrite, unit)`. Meeting one now means the flat-spine
    // invariant was violated upstream.
    debug_assert!(
        !matches!(expr.node, TypedExprNode::MutWrite { .. }),
        "letrec phase: bare MutWrite in value position — flat-spine invariant violated"
    );
    expr.map_children(|c| rewrite(c, declared));
    expr
}

/// Whether a writing `Case` outside a writer body merges where it stands
/// ([`merge_writing_case`]) rather than taking the statements after it into each branch
/// ([`push_binding_into_case`], [`push_continuation_into_case`]). A branch that feeds,
/// defines, runs a loop or a transaction, or writes a key keeps the push: the merge
/// puts the branch in value position, where those statements have no reading. So does a
/// `Case` whose value or a written value holds a sum ([`holds_a_sum`]): the merge's tuple
/// would carry the sum in a slot, and the `Case`'s value does not tile as one there.
fn merges_in_place(case: &Expr) -> bool {
    fn writes_a_sum(e: &Expr) -> bool {
        matches!(&e.node, TypedExprNode::MutWrite { value, .. } if holds_a_sum(&value.ty))
            || e.any_child(writes_a_sum)
    }
    if holds_a_sum(&case.ty) || writes_a_sum(case) {
        return false;
    }
    fn holds_a_statement_of_its_own(e: &Expr) -> bool {
        matches!(
            e.node,
            TypedExprNode::Feed { .. }
                | TypedExprNode::Define { .. }
                | TypedExprNode::For { .. }
                | TypedExprNode::Begin { .. }
        ) || matches!(&e.node, TypedExprNode::MutWrite { place, .. } if !place.is_whole())
            || e.any_child(holds_a_statement_of_its_own)
    }
    !holds_a_statement_of_its_own(case)
}

/// `𝑡 = Case[𝑔ᵢ → 𝐵ᵢ] in rest`, or with `bound` `None` the statement `Case[𝑔ᵢ → 𝐵ᵢ];
/// rest`, whose branches write the variables `𝑥₁ … 𝑥ₙ`, as one value: the `Case` whose
/// branch `𝑖` is `𝐵ᵢ` rewritten to end in `(𝑣ᵢ, 𝑥₁, …, 𝑥ₙ)`, the value `𝐵ᵢ` ends in and
/// what each variable holds there. `𝑡` and a fresh binder of each `𝑥ⱼ` read it back, and
/// `rest` reads those, so it appears once however many branches the `Case` has.
///
/// The writer walk merges a writing `Case` the same way inside a writer body
/// ([`WriterWalk`]); outside one, a write is a shadowing `let` ([`normalize_bare_write`]),
/// and the branch is rewritten into those before its end is read.
fn merge_writing_case(
    bound: Option<TypedBinding>,
    case: Expr,
    rest: Expr,
    declared: &mut Declared,
) -> Expr {
    let mut written = Vec::new();
    collect_writes(&case, declared, &mut written);
    let mut slot_tys: Vec<Type> = bound.iter().map(|b| b.ty.clone()).collect();
    slot_tys.extend(written.iter().map(|a| a.ty.clone()));
    let tuple_ty = Type::Tuple(slot_tys);
    let end = |value: Expr| {
        let mut slots: Vec<Expr> = Vec::with_capacity(written.len() + 1);
        if bound.is_some() {
            slots.push(value);
        }
        slots.extend(written.iter().map(|a| tvar(&a.name, a.ty.clone())));
        Expr::tuple(slots).with_ty(tuple_ty.clone())
    };
    let merged = rewrite(end_with(case, &end, &tuple_ty), declared);
    let merge = binding(Name::fresh("__merge"), tuple_ty.clone());
    let mut rest = rest;
    let mut reads: Vec<(TypedBinding, Expr)> = Vec::new();
    if let Some(b) = bound {
        let read = proj_of(&merge.name, &tuple_ty, 0, &b.ty);
        reads.push((b, read));
    }
    let offset = reads.len();
    for (j, a) in written.iter().enumerate() {
        let fresh = Name::fresh_like(&a.name);
        rename_uses(&mut rest, &a.name, &fresh);
        declared.advance(&a.name, &fresh);
        let read = proj_of(&merge.name, &tuple_ty, offset + j, &a.ty);
        // The variable's value after the `Case` is a copy of its first write's binder.
        let mut after = binding(fresh, a.ty.clone());
        after.occurrence = Occurrence::copied_from(a.occurrence);
        reads.push((after, read));
    }
    let mut out = rewrite(rest, declared);
    for (b, read) in reads.into_iter().rev() {
        out = Expr::let_in(b, read, out);
    }
    Expr::let_in(merge, merged, out)
}

/// `body` with the value it ends in, `𝑣`, replaced by `end(𝑣)` of type `ty`: past its
/// statements and bindings, and into each branch of a writing `Case` it ends in (an `elif`).
/// A branch of a statement `Case` ends in `unit`.
fn end_with(body: Expr, end: &dyn Fn(Expr) -> Expr, ty: &Type) -> Expr {
    let id = body.node_id;
    match body.node {
        TypedExprNode::ExprStmt { expr, body: rest } => {
            Expr::expr_stmt_preserving(id, *expr, end_with(*rest, end, ty))
        }
        TypedExprNode::Let {
            binding,
            bound_expr,
            body: rest,
        } => Expr::let_in_preserving(id, binding, *bound_expr, end_with(*rest, end, ty)),
        TypedExprNode::MutDecl {
            storage,
            binding,
            init,
            body: rest,
        } => Expr {
            node: TypedExprNode::MutDecl {
                storage,
                binding,
                init,
                body: Box::new(end_with(*rest, end, ty)),
            },
            ty: ty.clone(),
            ..body
        },
        TypedExprNode::Case {
            scrutinee,
            mut branches,
            refuted,
        } if branches
            .iter()
            .any(|b| holds_loop(&b.body) || writes(&b.body)) =>
        {
            for br in branches.iter_mut() {
                let taken = std::mem::take(&mut br.body);
                br.body = end_with(taken, end, ty);
            }
            Expr {
                node: TypedExprNode::Case {
                    scrutinee,
                    branches,
                    refuted,
                },
                ty: ty.clone(),
                ..body
            }
        }
        node => end(Expr { node, ..body }),
    }
}

/// Normalize a mutable write outside any loop — `ExprStmt(MutWrite(name, value),
/// cont)` — to sequential mutation: `let name' = value in rewrite(cont)`, with
/// every read of `name` in `cont` (and any later `MutWrite` target) advanced to
/// the fresh binder `name'`. `value` reads the *previous* value, so it is
/// left un-renamed. `name` is globally unique post-uniquify, so the fresh
/// shadow cannot capture an unrelated binding. The shadow is bound at the variable's
/// declared value type, which the value written is one contribution to.
///
/// The write's applied occurrence becomes the shadowing binder's: the `let` stands where
/// the write named the variable, and the write is gone.
fn normalize_bare_write(
    place: Place,
    value: Expr,
    kind: WriteKind,
    cont: Expr,
    declared: &mut Declared,
) -> Expr {
    let option = declared.option().cloned();
    let (name, name_occurrence, value) = resolve_write(
        place,
        value,
        option.as_ref(),
        kind,
        |name| tvar(name, declared.value_ty(name).clone()),
        std::convert::identity,
    );
    let value = rewrite(value, declared);
    let vty = declared.value_ty(&name).clone();
    let fresh = Name::fresh_like(&name);
    let mut cont = cont;
    rename_uses(&mut cont, &name, &fresh);
    declared.advance(&name, &fresh);
    let cont = rewrite(cont, declared);
    let mut shadow = binding(fresh, vty);
    shadow.occurrence = name_occurrence;
    Expr::let_in(shadow, value, cont)
}

/// View each value a mutable variable takes — its seed and every whole-variable write — at
/// the value type its binder declares. Projected writes keep their paths until
/// the statement that consumes them can supply the current root.
///
/// A concrete collection is a value of an abstract collection type only through an
/// introduction: entering a sum is a term and not a subtyping edge
/// (`src/ccl/design/type-inference.md`, "Only a term builds a sum"). A mutable variable annotated
/// `Mut(Map(𝐾, 𝑉), _)` holds the abstract map, whose key domain grows with every write,
/// while its seed names one key domain — so the seed reaches the mutable variable's type through
/// [`Builtin::Box`]. A write `m := box(…)` names one key domain the same way. A keyed write
/// needs no whole-value restatement because [`resolve_write`] builds its `insert` at
/// the variable's type.
///
/// A seed built by a conditional still realizes — the fan-out acts on the inner,
/// multi-candidate sum — while the introduction that states the mutable variable's type stands
/// over the realized conditional and carries the value into it.
///
/// Runs after inference, so it stamps the types it builds and the CHECK-mode `typecheck`
/// behind it validates them: the reconcile there is `derived <: recorded`, and the derived
/// `Σ (σ : [𝑋]). σ ⤇ 𝑉` sits below the stated `Σ (𝐷 : LosslessSubtypesOf(𝐾)). 𝐷 ⤇ 𝑉` by kind
/// containment.
///
/// A sum inside a product is restated where it sits. A record or tuple value type holding a
/// sum takes its seed field by field, so `(a=5, b=box(m))` against `{a: Int, b: Map(𝐾, 𝑉)}`
/// restates `b`'s introduction at the field's sum. A value that is not a product literal is
/// bound once and rebuilt from its projections.
pub fn prepare_mutable_writes(expr: &mut Expr) {
    let mut value_tys: HashMap<Name, Type> = HashMap::new();
    collect_mut_value_types(expr, &mut value_tys);
    view_values_at(expr, &value_tys);
}

fn view_values_at(expr: &mut Expr, value_tys: &HashMap<Name, Type>) {
    let (value, value_ty) = match &mut expr.node {
        TypedExprNode::MutDecl { binding, init, .. } => {
            let value_ty = value_tys
                .get(&binding.name)
                .expect("a mutable declaration has a value type");
            (Some(&mut **init), Some(value_ty.clone()))
        }
        TypedExprNode::MutWrite {
            place:
                Place {
                    root: PlaceRoot::Binding(name),
                    path,
                    ..
                },
            value,
            ..
        } if path.is_empty() => (Some(&mut **value), value_tys.get(name).cloned()),
        _ => (None, None),
    };
    if let (Some(value), Some(value_ty)) = (value, value_ty)
        && holds_a_sum(&value_ty)
    {
        // What this mints stands in for the value it restates, so the recording names that
        // value. Opened around `view_at_value_type` alone: the recursion below must attach
        // its own products to their own nodes.
        let _g = provenance::enter(
            value.node_id(),
            "transact.view_value_at_value_type",
            provenance::Nature::Machinery,
        );
        view_at_value_type(value, &value_ty);
    }
    expr.walk_children_mut(&mut |c| view_values_at(c, value_tys));
}

/// Whether `ty` is a sum or a product with one among its components.
fn holds_a_sum(ty: &Type) -> bool {
    let ty = ty.peel_refinements();
    ty.sum().is_some()
        || match ty {
            Type::Record(fields) => fields.iter().any(|(_, t)| holds_a_sum(t)),
            Type::Tuple(elems) => elems.iter().any(holds_a_sum),
            _ => false,
        }
}

/// Restate `e` at `target`: through [`view_at`] where `target` is a sum, and component by
/// component where it is a product holding one.
fn view_at_value_type(e: &mut Expr, target: &Type) {
    if target.peel_refinements().sum().is_some() {
        if e.ty != *target {
            view_at(e, target.clone());
        }
        return;
    }
    if !holds_a_sum(target) {
        return;
    }
    if !matches!(e.node, TypedExprNode::Record(_) | TypedExprNode::Tuple(_)) {
        spell_out_product(e, target);
        let TypedExprNode::Let { body, .. } = &mut e.node else {
            unreachable!("spell_out_product binds the seed")
        };
        view_at_value_type(body, target);
        e.ty = body.ty.clone();
        return;
    }
    match (&mut e.node, target.peel_refinements()) {
        (TypedExprNode::Record(fields), Type::Record(targets)) => {
            for entry in fields.iter_mut() {
                let name = &entry.label;
                let (_, field_target) = targets
                    .iter()
                    .find(|(n, _)| n == name)
                    .unwrap_or_else(|| panic!("a record seed's field `{name}` is in its type"));
                view_at_value_type(&mut entry.value, field_target);
            }
            e.ty = Type::Record(
                fields
                    .iter()
                    .map(|entry| (entry.label.clone(), entry.value.ty.clone()))
                    .collect(),
            );
        }
        (TypedExprNode::Tuple(elems), Type::Tuple(targets)) => {
            assert_eq!(
                elems.len(),
                targets.len(),
                "a tuple seed has its type's arity"
            );
            for (elem, elem_target) in elems.iter_mut().zip(targets) {
                view_at_value_type(elem, elem_target);
            }
            e.ty = Type::Tuple(elems.iter().map(|x| x.ty.clone()).collect());
        }
        (node, _) => panic!(
            "a seed of product type {target} is a product literal once spelled out, got {node:?}"
        ),
    }
}

/// Rewrite a product-typed `e` that is not a literal to `let 𝑡 = e in (𝑓: 𝑡.𝑓, …)`, so each
/// component can be restated on its own.
pub(crate) fn spell_out_product(e: &mut Expr, target: &Type) {
    let value = std::mem::replace(e, Expr::lit(Lit::Unit));
    let ty = value.ty.clone();
    let seed = Name::fresh("__seed");
    let project = |key: Expr, component: &Type| {
        Expr::apply(
            Expr::var(&seed).with_ty(ty.clone()),
            key.with_ty(Type::fun(ty.clone(), component.clone())),
        )
        .with_ty(component.clone())
    };
    let spelled = match ty.peel_refinements() {
        Type::Record(fields) => Expr::new(TypedExprNode::Record(RecordEntry::minted(
            fields
                .iter()
                .map(|(name, t)| (name.clone(), project(Expr::proj_field(name.clone()), t))),
        )))
        .with_ty(Type::Record(fields.clone())),
        Type::Tuple(elems) => Expr::new(TypedExprNode::Tuple(
            elems
                .iter()
                .enumerate()
                .map(|(i, t)| project(Expr::proj_index(i), t))
                .collect(),
        ))
        .with_ty(Type::Tuple(elems.clone())),
        other => panic!("a seed of product type {target} has a product type, got {other}"),
    };
    let spelled_ty = spelled.ty.clone();
    *e = Expr::let_in(binding(seed, ty), value, spelled).with_ty(spelled_ty);
}

/// Restate `e`'s introduction at `target`, minting one where `e` has none.
pub(crate) fn view_at(e: &mut Expr, target: Type) {
    if let TypedExprNode::Apply { function, argument } = &mut e.node
        && matches!(function.node, TypedExprNode::Builtin(Builtin::Box))
    {
        function.ty = Type::fun(argument.ty.clone(), target.clone());
        e.ty = target;
        return;
    }
    let inner = std::mem::replace(e, Expr::lit(Lit::Unit));
    let mut boxed = Expr::builtin(Builtin::Box);
    boxed.ty = Type::fun(inner.ty.clone(), target.clone());
    *e = Expr::apply(inner, boxed);
    e.ty = target;
}

/// Collect the value type each mutable binder declares: a declaration's, and a parameter's
/// that borrows a mutable variable, which a keyed write through a `Mut` parameter reaches
/// whenever its writer is not inlined.
fn collect_mut_value_types(expr: &Expr, out: &mut HashMap<Name, Type>) {
    expr.walk_binders(|binding| {
        if let Some(value) = binding.ty.mut_value_type() {
            out.insert(binding.name.clone(), value.clone());
        }
    });
    expr.walk_children(&mut |c| collect_mut_value_types(c, out));
}

/// Resolves an assignment where it occurs. Sequential statements already name
/// their current bindings. A writer reads its root and operands through its
/// environment, including values assigned earlier in the same body.
fn resolve_write(
    mut place: Place,
    mut value: Expr,
    option: Option<&Rc<crate::ccl::nominal::NominalDecl>>,
    kind: WriteKind,
    root: impl FnOnce(&Name) -> Expr,
    resolve: impl Fn(Expr) -> Expr,
) -> (Name, Occurrence, Expr) {
    let name = place.binding_name().clone();
    if place.is_whole() {
        debug_assert_eq!(kind, WriteKind::Replace, "a removal names an entry");
        return (name, place.occurrence, resolve(value));
    }
    // Inlining can expose a place reference where ANF had named a value read.
    // Name such operands at their read types before building the value algebra:
    // neither an insert argument nor a reconstructed product can contain a place.
    let mut reads = Vec::new();
    for index in place.indices_mut() {
        name_projection_operand(index, &mut reads);
        *index = resolve(std::mem::take(index));
    }
    name_projection_operand(&mut value, &mut reads);
    let mut updated = update_at_path(
        root(&name),
        place.path.into_iter(),
        resolve(value),
        option,
        kind,
    );
    for (binding, init) in reads.into_iter().rev() {
        let ty = updated.ty.clone();
        updated = Expr::let_in(binding, resolve(init), updated).with_ty(ty);
    }
    (name, place.occurrence, updated)
}

fn name_projection_operand(operand: &mut Expr, reads: &mut Vec<(TypedBinding, Expr)>) {
    if operand.ty.as_place().is_none() {
        return;
    }
    let ty = operand.ty.read_value_type().clone();
    let name = Name::fresh("__place_value");
    let read = std::mem::replace(operand, tvar(&name, ty.clone()));
    reads.push((binding(name, ty), read));
}

/// Rebuild a product by replacing the selected component. Bind the containing
/// value once before projecting its siblings. `kind` is what the write does at the path's last
/// step: a [`WriteKind::Remove`] drops the entry its terminal index names, and `written` is then
/// the `unit` it stores nothing of.
fn update_at_path(
    root: Expr,
    mut path: std::vec::IntoIter<crate::ccl::place::Projection>,
    written: Expr,
    option: Option<&Rc<crate::ccl::nominal::NominalDecl>>,
    kind: WriteKind,
) -> Expr {
    use crate::ccl::place::{Projection, select_entry, select_field};
    let ty = root.ty.clone();
    let step = path.next().expect("a projected update has a nonempty path");
    match step {
        Projection::Index(key) if path.as_slice().is_empty() => match kind {
            WriteKind::Replace => insert_at_key(root, *key, written),
            WriteKind::Remove => remove_at_key(root, *key),
        },
        Projection::Index(key) => {
            let collection = Name::fresh("__place");
            let index = Name::fresh("__place_key");
            let key_ty = key.ty.clone();
            let read = select_entry(
                tvar(&collection, ty.clone()),
                tvar(&index, key_ty.clone()),
                option,
            );
            let value = update_at_path(read, path, written, option, kind);
            let updated = insert_at_key(
                tvar(&collection, ty.clone()),
                tvar(&index, key_ty.clone()),
                value,
            );
            let updated = Expr::let_in(binding(index, key_ty), *key, updated).with_ty(ty.clone());
            Expr::let_in(binding(collection, ty.clone()), root, updated).with_ty(ty)
        }
        Projection::Field { key, occurrence } => {
            let (selected, _) = ty
                .product_field(&key)
                .expect("inference checked the projected field");
            let binder = Name::fresh("__place");
            let project = |key: ProjKey| select_field(tvar(&binder, ty.clone()), key);
            let mut replace = Some((path, written, occurrence));
            let body = match ty.peel_refinements() {
                Type::Record(fields) => {
                    let entries = fields
                        .iter()
                        .enumerate()
                        .map(|(i, (label, field))| {
                            if i == selected {
                                let (rest, value, occurrence) = replace.take().unwrap();
                                RecordEntry::new(
                                    label.clone(),
                                    occurrence,
                                    update_component(field, rest, value, option, kind, || {
                                        project(ProjKey::Field(label.clone()))
                                    }),
                                )
                            } else {
                                RecordEntry::new(
                                    label.clone(),
                                    Occurrence::mint(),
                                    project(ProjKey::Field(label.clone())),
                                )
                            }
                        })
                        .collect();
                    Expr::new(TypedExprNode::Record(entries)).with_ty(ty.clone())
                }
                Type::Tuple(fields) => {
                    let entries = fields
                        .iter()
                        .enumerate()
                        .map(|(i, field)| {
                            if i == selected {
                                let (rest, value, _) = replace.take().unwrap();
                                update_component(field, rest, value, option, kind, || {
                                    project(ProjKey::Index(i))
                                })
                            } else {
                                project(ProjKey::Index(i))
                            }
                        })
                        .collect();
                    Expr::tuple(entries).with_ty(ty.clone())
                }
                _ => unreachable!("inference checked the product type"),
            };
            debug_assert!(
                replace.is_none(),
                "the selected projection belongs to the product"
            );
            Expr::let_in(binding(binder, ty.clone()), root, body).with_ty(ty)
        }
    }
}

fn update_component(
    field: &Type,
    rest: std::vec::IntoIter<crate::ccl::place::Projection>,
    mut value: Expr,
    option: Option<&Rc<crate::ccl::nominal::NominalDecl>>,
    kind: WriteKind,
    read: impl FnOnce() -> Expr,
) -> Expr {
    if rest.as_slice().is_empty() {
        debug_assert_eq!(
            kind,
            WriteKind::Replace,
            "a removal's path ends in an index"
        );
        if holds_a_sum(field) {
            view_at_value_type(&mut value, field);
        }
        value
    } else {
        update_at_path(read(), rest, value, option, kind)
    }
}

fn insert_at_key(collection: Expr, key: Expr, written: Expr) -> Expr {
    let ty = collection.ty.clone();
    let arg_ty = Type::tuple(vec![ty.clone(), key.ty.clone(), written.ty.clone()]);
    let arg = Expr::tuple(vec![collection, key, written]).with_ty(arg_ty.clone());
    let insert = Expr::builtin(Builtin::Insert).with_ty(Type::fun(arg_ty, ty.clone()));
    Expr::apply(arg, insert).with_ty(ty)
}

/// `(collection, key) ▷ remove`, the collection without `key`'s entry, at the collection's own
/// type.
fn remove_at_key(collection: Expr, key: Expr) -> Expr {
    let ty = collection.ty.clone();
    let arg_ty = Type::tuple(vec![ty.clone(), key.ty.clone()]);
    let arg = Expr::tuple(vec![collection, key]).with_ty(arg_ty.clone());
    let remove = Expr::builtin(Builtin::Remove).with_ty(Type::fun(arg_ty, ty.clone()));
    Expr::apply(arg, remove).with_ty(ty)
}

/// A `Var` reference stamped with its concrete type.
pub(crate) fn tvar(name: &Name, ty: Type) -> Expr {
    let mut e = Expr::var(name.clone());
    e.ty = ty;
    e
}

/// Refuse a feed a loop body declares that the iteration feeds in two places: the two
/// collections it builds would be unioned, and a union of collections that vary with the
/// iteration is not supported, as `[x] ++ [x * 10]` in a loop body is not. One place may sit
/// under a condition or in an inner loop. A loop's iteration is a `For`'s body or, for a loop
/// that writes no mutable variable, the body of the function the loop applies to the element
/// at each position, `λ 𝑟 → (𝑟 ▷ 𝑠) ▷ (λ 𝑥 → body)` (`crate::ccl::comprehension`'s
/// `index_loop`). Runs on the inlined tree ahead of [`run`], so a feed a called function makes
/// stands where the call does.
pub(crate) fn check_iteration_channel_feeds(
    expr: &Expr,
) -> Result<(), provenance::Located<String>> {
    let iterations: Vec<&Expr> = match &expr.node {
        TypedExprNode::For { body, .. } => vec![body],
        TypedExprNode::Lambda { params, body } => match &body.node {
            TypedExprNode::Apply { argument, function }
                if matches!(&argument.node, TypedExprNode::Apply { argument: at, .. }
                    if matches!(&at.node, TypedExprNode::Var(n)
                        if *n == crate::ccl::one_param(params).name)) =>
            {
                match &function.node {
                    TypedExprNode::Lambda { body, .. } => vec![&**body],
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        },
        _ => Vec::new(),
    };
    for body in iterations {
        let mut declared = Vec::new();
        declared_channels(body, &mut declared);
        for channel in &declared {
            let mut feeds = Vec::new();
            feeds_into(body, channel, &mut feeds);
            if let [_, second, ..] = feeds.as_slice() {
                return Err(provenance::Located::new(
                    format!(
                        "`{}`, which the loop's body declares, is fed in two places in one \
                         iteration, which unions two collections that vary with the iteration; \
                         that union is not supported yet, as `[a] ++ [b]` in a loop body is not",
                        channel.base()
                    ),
                    *second,
                ));
            }
        }
    }
    let mut result = Ok(());
    expr.walk_children(|child| {
        if result.is_ok() {
            result = check_iteration_channel_feeds(child);
        }
    });
    result
}

/// Every name a statement of the iteration `body` declares a feed by, `h: Feed(_)`: a `let`
/// of a `Defer` on its spine. A feed a value of the iteration makes and returns, as an inlined
/// generator's result is, stands inside the `let` that binds the value instead, and is
/// `channelize`'s defer-returning lift to resolve.
fn declared_channels(body: &Expr, out: &mut Vec<Name>) {
    let mut at = body;
    loop {
        match &at.node {
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                if matches!(bound_expr.node, TypedExprNode::Defer) {
                    out.push(binding.name.clone());
                }
                at = body;
            }
            TypedExprNode::ExprStmt { body, .. } | TypedExprNode::LetType { body, .. } => at = body,
            _ => return,
        }
    }
}

/// Each feed into `channel` in `expr`.
fn feeds_into(expr: &Expr, channel: &Name, out: &mut Vec<NodeId>) {
    if let TypedExprNode::Feed { name, .. } = &expr.node
        && name == channel
    {
        out.push(expr.node_id());
    }
    expr.walk_children(|child| feeds_into(child, channel, out));
}

/// Destructure a loop source's collection read view into its domain and item type. A loop
/// over a feed holds the channel, typed `Feed` until `channelize`, whose read view is the
/// collection the channel assembles to. `transact_phase` reads its writer sources through
/// this too.
pub(crate) fn fun_parts(ty: &Type) -> (Type, Type) {
    match source_fun(ty) {
        Type::Fun {
            domain, codomain, ..
        } => (*domain, *codomain),
        other => panic!("a loop source is not a function: {other}"),
    }
}

/// The collection a loop source denotes, including a read of a place.
fn source_fun(ty: &Type) -> Type {
    ty.read_view().into_owned()
}

/// `iter` as the collection a loop reads its items from: a sum unboxed, so its domain names the
/// witness through the source exactly as the loop's positions do ([`loop_domain`]). A plain
/// collection is itself.
pub(crate) fn unboxed_source(iter: &Expr) -> Expr {
    let value_ty = source_fun(&iter.ty);
    // Every node this builds, the stamp's binder reference included, is a mint the loop's
    // source owes: recorded against it, so a later rewrite naming one has its history.
    let _g = provenance::enter(
        iter.node_id(),
        "mut_elim.unbox",
        provenance::Nature::Machinery,
    );
    let Some(stamp) = crate::ccl::ty::unbox_type(&value_ty) else {
        return iter.duplicate();
    };
    let source = Rc::new(source_value(iter));
    let unboxed_ty = crate::ccl::ty::unboxed_type(&value_ty, &source)
        .expect("`unbox_type` stamped a type, so the source is a sum");
    let mut unboxed = Expr::apply(
        source_value(iter),
        Expr::builtin(Builtin::Unbox).with_ty(stamp),
    );
    unboxed.ty = unboxed_ty;
    unboxed
}

/// A copy of the loop source at the collection it denotes: a mutable collection read to its value
/// ([`fun_parts`]), as `erase_mut` leaves the source node.
fn source_value(iter: &Expr) -> Expr {
    let _frame = provenance::copy_frame("mut_elim.projected_source");
    let mut source = iter.duplicate();
    source.ty = source_fun(&iter.ty);
    source
}

/// Bind the source of every `for` loop over a sum to a fresh name, unless it is a variable
/// already: `for x in e: …` becomes `let __src = e in for x in __src: …`.
///
/// A loop over a sum types its history over the source's projected witness ([`loop_domain`]),
/// and a projection holds its term. Holding a variable leaves every later rewrite of the
/// source to the binding's definition, where the passes after this phase already reach it;
/// a held copy of the source itself is a second copy those passes skip. Runs ahead of the
/// transactional slice and [`run`], which both fold a loop through [`loop_domain`].
///
/// Only a source no enclosing loop varies is bound: one reading nothing an enclosing loop binds
/// or writes. Its binding stands outside every enclosing loop, so the inner domain depends on no
/// enclosing position. A source computed per position of an enclosing loop is left in place.
pub(crate) fn bind_sum_loop_sources(expr: Expr) -> Expr {
    bind_sources(expr, &HashSet::new(), &mut HashSet::new())
}

/// [`bind_sum_loop_sources`] under the names the enclosing loops scope, recording each name it
/// binds in `sources`.
fn bind_sources(mut expr: Expr, enclosing: &HashSet<Name>, sources: &mut HashSet<Name>) -> Expr {
    let TypedExprNode::ExprStmt {
        expr: effect,
        body: cont,
    } = &mut expr.node
    else {
        expr.map_children(|child| bind_sources(child, enclosing, sources));
        return expr;
    };
    **cont = bind_sources(std::mem::take(&mut **cont), enclosing, sources);
    if !matches!(effect.node, TypedExprNode::For { .. }) {
        **effect = bind_sources(std::mem::take(&mut **effect), enclosing, sources);
        return expr;
    }
    let mut scoped = enclosing.clone();
    names_scoped_by(effect, &mut scoped);
    let TypedExprNode::For { iter, body, .. } = &mut effect.node else {
        unreachable!("matched a For")
    };
    **iter = bind_sources(std::mem::take(&mut **iter), enclosing, sources);
    **body = bind_sources(std::mem::take(&mut **body), &scoped, sources);
    let mut invariant = Vec::new();
    take_sources(body, sources, &mut invariant);
    debug_assert!(
        invariant
            .iter()
            .all(|(_, _, definition)| !reads_any(definition, &scoped)),
        "a source binding taken out of a loop reads a name the loop scopes"
    );
    if !matches!(iter.node, TypedExprNode::Var(_))
        && source_fun(&iter.ty).sum().is_some()
        && !reads_any(iter, enclosing)
    {
        let _g = provenance::enter(
            iter.node_id(),
            "mut_elim.loop_source",
            provenance::Nature::Machinery,
        );
        let source = Name::fresh("__src");
        let reference = tvar(&source, iter.ty.clone());
        let definition = std::mem::replace(&mut **iter, reference);
        sources.insert(source.clone());
        expr = Expr::let_in(binding(source, definition.ty.clone()), definition, expr);
    }
    for (id, binding, definition) in invariant.into_iter().rev() {
        expr = Expr::let_in_preserving(id, binding, definition, expr);
    }
    expr
}

/// Whether `e` reads any of `names`.
fn reads_any(e: &Expr, names: &HashSet<Name>) -> bool {
    crate::ccl::ccl_utils::free_names(e)
        .iter()
        .any(|name| names.contains(name))
}

/// Every name a binder in `e` binds or a write in `e` writes.
fn names_scoped_by(e: &Expr, out: &mut HashSet<Name>) {
    e.walk_bound_names(|name| {
        out.insert(name.clone());
    });
    if let TypedExprNode::MutWrite {
        place: Place {
            root: PlaceRoot::Binding(name),
            ..
        },
        ..
    } = &e.node
    {
        out.insert(name.clone());
    }
    e.walk_children(|child| names_scoped_by(child, out));
}

/// Remove from `e` each binding of one of `sources`, collecting it in `out` in the order met.
fn take_sources(
    e: &mut Expr,
    sources: &HashSet<Name>,
    out: &mut Vec<(NodeId, TypedBinding, Expr)>,
) {
    while let TypedExprNode::Let { binding, .. } = &e.node
        && sources.contains(&binding.name)
    {
        let id = e.node_id();
        let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = std::mem::take(e).node
        else {
            unreachable!("matched a Let")
        };
        out.push((id, binding, *bound_expr));
        *e = *body;
    }
    e.walk_children_mut(|child| take_sources(child, sources, out));
}

/// The domain a loop over `iter` ranges over, spelled for types outside the source's own: a
/// sum's witnesses projected through the source (`src/ccl/design/collections.md`, "A `for`
/// loop over a sum"). A plain collection's domain is its own.
pub(crate) fn loop_domain(iter: &Expr) -> Type {
    let fun = source_fun(&iter.ty);
    let (domain, _) = fun_parts(&fun);
    let Some(witnesses) = fun.sum() else {
        return domain;
    };
    let source = Rc::new(source_value(iter));
    witnesses
        .iter()
        .enumerate()
        .fold(domain, |domain, (position, witness)| {
            let projection = crate::ccl::ty::projected_witness(&source, position, witness);
            crate::ccl::ty::instantiate_witness(
                &mut Closed::default(),
                &domain,
                witness.id(),
                &projection,
            )
        })
}

/// A per-iteration feed collected from a loop body: the target defer, the
/// fresh record field carrying its per-iteration value, and that value
/// (already resolved in the read-your-writes environment at the feed site).
/// The loop's history binding computes the field alongside the recurrence;
/// the phase hoists a loop over `__hist ▷ .field` feeding each value
/// ([`hoist_feeds`]), which channelize routes as an ordinary loop's feed.
pub(crate) struct FeedSite {
    pub(crate) defer: Name,
    pub(crate) field: Label,
    pub(crate) value: FeedValue,
    /// The feed statement this tap is recorded against, so the view resolves to
    /// the `<<` the user wrote rather than to the enclosing loop.
    site: StmtSite,
    /// The control-flow path under which this feed fires — `true` for a feed on
    /// the loop spine, the enclosing guards conjoined ([`conjoin_path`]) for a feed
    /// inside an `if`. A conditional feed (`fire != true`) rides the decision as a tap that
    /// is `` `fired `` on its own route and `` `idle `` elsewhere, so the engine
    /// emits the reply only there; its path also joins the commit gate so the
    /// firing position appends a change carrying the tap.
    fire: Expr,
    /// The feed's tap itself, where a merged tuple's slot already holds it
    /// ([`WriterWalk::merge_as_tuple`]): `` `fired `` of the value exactly where `fire` holds,
    /// and `` `idle `` elsewhere. `value` and `fire` are then reads of it, and the decision
    /// carries the tap as it stands rather than gating its value by `fire` once more, which
    /// would rebuild the same tap. `None` while the feed is a value and a path.
    tap: Option<Expr>,
    /// How many loop levels `value` already holds, curried outermost first: 0 for a
    /// value fed here, one per loop for an inner loop's whole tap collection.
    pub(crate) levels: usize,
    /// The site of the feed the values came from ([`crate::ccl::site`]).
    pub(crate) fed_at: Option<Rc<crate::ccl::site::Site>>,
}

impl FeedSite {
    /// The feed's tap: `` `fired `` of its value where it fires and `` `idle `` elsewhere.
    fn tap(&self) -> Expr {
        match &self.tap {
            Some(tap) => tap.duplicate(),
            None => crate::ccl::ccl_utils::tap_gated(
                self.fire.duplicate(),
                self.value.value.duplicate(),
                self.value.row.clone(),
            ),
        }
    }

    /// The terms leaving a branch with the feed: its tap where it holds one, else its value
    /// and path.
    fn leaving(&self) -> Vec<&Expr> {
        match &self.tap {
            Some(tap) => vec![tap],
            None => vec![&self.value.value, &self.fire],
        }
    }

    /// Close the feed over `kept`, the bindings of the scope it leaves.
    fn close(&mut self, kept: &[Kept]) {
        close_in_place(&mut self.value, kept);
        self.fire = close_over(std::mem::take(&mut self.fire), kept);
        if let Some(tap) = &mut self.tap {
            *tap = close_over(std::mem::take(tap), kept);
        }
    }

    /// Put the feed under `condition`: it fires where it did and `condition` holds.
    fn gate(&mut self, condition: &Expr) {
        if is_true_lit(condition) {
            return;
        }
        if let Some(tap) = &mut self.tap {
            let ty = tap.ty.clone();
            let idle = crate::ccl::ccl_utils::tap_idle(self.value.row.clone());
            *tap = guard_case(condition.duplicate(), std::mem::take(tap), idle, ty);
        }
        self.fire = conjoin_path(condition, &self.fire);
    }
}

/// A writer body's parameter `p`: the snapshot of each variable the writer reads, one slot
/// each, then the item of the source it runs over. A mutation loop's recurrence and a
/// transaction's commit engine both hand the body this tuple.
pub(crate) struct WriterParam {
    pub(crate) name: Name,
    pub(crate) ty: Type,
}

impl WriterParam {
    pub(crate) fn new(name: Name, snapshot_tys: Vec<Type>, item_ty: Type) -> Self {
        let mut tys = snapshot_tys;
        tys.push(item_ty);
        WriterParam {
            name,
            ty: Type::Tuple(tys),
        }
    }

    /// `p.i`: the snapshot in slot `i`.
    pub(crate) fn snapshot(&self, i: usize) -> Expr {
        let Type::Tuple(tys) = &self.ty else {
            unreachable!("a writer parameter is a tuple")
        };
        proj_of(&self.name, &self.ty, i, &tys[i])
    }

    /// The item, in the last slot.
    pub(crate) fn item(&self) -> Expr {
        let Type::Tuple(tys) = &self.ty else {
            unreachable!("a writer parameter is a tuple")
        };
        self.snapshot(tys.len() - 1)
    }
}

/// `p ▷ .i : elt_ty` — projection of a tuple-typed variable (a writer-body
/// snapshot slot).
fn proj_of(p: &Name, tuple_ty: &Type, i: usize, elt_ty: &Type) -> Expr {
    let mut proj = Expr::proj_index(i);
    proj.ty = Type::fun(tuple_ty.clone(), elt_ty.clone());
    let mut app = Expr::apply(tvar(p, tuple_ty.clone()), proj);
    app.ty = elt_ty.clone();
    app
}

/// `ty`, a type a loop's writer states over its parameter `p`, read at one position: each
/// projection `p.𝑖` becomes `components[𝑖]`, and a read of the whole parameter becomes
/// `whole`. The item's component reads the position, so a fed row whose keys depend on the
/// loop variable depends on it. An accumulator's component is its previous value, read out of
/// `prev`, the write set the history holds before the position, so a type reading it would be
/// the type of the history it reads; that is refused.
fn read_at_position(ty: &Type, p: &Name, components: &[Expr], whole: &Expr, prev: &Name) -> Type {
    if !crate::ccl::subst::type_free_vars(ty).contains(p) {
        return ty.clone();
    }
    let mut ty = ty.clone();
    crate::ccl::subst::rewrite_pairing_projections(p, components, &mut ty);
    if crate::ccl::subst::type_free_vars(&ty).contains(p) {
        ty = Subst::discharge(p.clone(), whole.duplicate()).apply_type(&ty);
    }
    assert!(
        !crate::ccl::subst::type_free_vars(&ty).contains(prev),
        "a feed whose rows depend on a mutable variable its loop writes is not supported yet: \
         the rows' type would read the history that holds them, got {ty}"
    );
    ty
}

/// ``__hist ≫ .writes ≫ .acc ≫ variant_project(`fired)``, one accumulator's writes: its value
/// at the positions that write it, a [`crate::ccl::ccl_utils::pointwise_view`] so that
/// recognition and the causal-slot grammar match it structurally. The write set is keyed by
/// accumulator name, so the view is named too.
fn writes_key_view(h: &Name, hist_ty: &Type, decision_ty: &Type, acc: &Label, vty: &Type) -> Expr {
    crate::ccl::ccl_utils::pointwise_view(
        &mut Closed::default(),
        tvar(h, hist_ty.clone()),
        crate::ccl::ccl_utils::write_view_steps(decision_ty, acc, vty),
    )
}

/// A [`TypedBinding`] with `name : ty` and no user annotation: a binder this pass
/// makes, its occurrence minted under the open recording.
pub(crate) fn binding(name: Name, ty: Type) -> TypedBinding {
    TypedBinding {
        parameter_mode: Default::default(),
        name,
        occurrence: Occurrence::mint(),
        ty,
        user_annotation: None,
        transparency: BindingTransparency::Transparent,
        site: None,
    }
}

/// Close a recurrence group: wrap `cont` in `letrec { bindings } in <feed hoists>
/// in <trailing reads> in cont`.
///
/// Both mutability paths end at this shape, which is why it lives here rather than in
/// either: an induction loop and a transaction store differ in how they *find* their
/// bindings (one loop's accumulators, versus every writer site's footprint) and in where
/// the group is spliced, not in how a group is closed. Both supply:
///
/// - `bindings` — the guarded history bindings (plus, for a transaction, its
///   commit-record and tap bindings), whose causality is asserted here so neither
///   caller can forget to;
/// - `reads` — one `let x = final_read(⟨history⟩)` per key, the trailing read that
///   samples a history at the value the continuation names. Prepended in
///   reverse so the first is outermost;
/// - `feeds` — the in-group feeds to route ([`hoist_feeds`], whose source-order
///   invariant this preserves by hoisting *outside* the reads).
///
/// The nesting order is load-bearing and shared: feeds outermost, then reads, then
/// the continuation. A read may not be hoisted over a feed — `channelize` collects
/// feeds outermost-first — and a feed's view names only group bindings, never a read.
pub(crate) fn close_recurrence_group(
    bindings: Vec<(TypedBinding, Expr)>,
    reads: Vec<(TypedBinding, Expr)>,
    feeds: Vec<LoopFeed>,
    cont: Expr,
) -> Expr {
    let mut body = cont;
    for (b, def) in reads.into_iter().rev() {
        body = Expr::let_in(b, def, body);
    }
    let body = hoist_feeds(body, feeds);
    debug_assert!(
        check_letrec_causal(&bindings).is_ok(),
        "mutability phase emitted a non-causal group: {:?}",
        check_letrec_causal(&bindings)
    );
    let ty = body.ty.clone();
    Expr::new(TypedExprNode::LetRec {
        bindings,
        body: Box::new(body),
    })
    .with_ty(ty)
}

/// Wrap `body` in one loop per collected in-body feed, feeding each value the loop fed:
/// `for x in view: defer << x`, over `view` flattened to one level keyed by the tuple of
/// positions (`docs/chl-spec.md`, "8.4 Deferred collections"). A `Feed`
/// appends one element, so a loop's whole tap is fed through a loop over it, which
/// `channelize` routes as it routes any loop's feed. Both the mutation-loop phase and the
/// transaction phase collect their feeds differently but hoist them through this one
/// routine.
///
/// **Invariant (load-bearing): source order is preserved.** Feeds are wrapped in
/// reverse, so the first source feed becomes the *outermost* `ExprStmt`.
/// `channelize` collects feeds outermost-first into a channel's union, so
/// this ordering is what fixes the union's variant tags when several feeds
/// target one defer. Pass `feeds` in source order.
pub(crate) fn hoist_feeds(mut body: Expr, feeds: Vec<LoopFeed>) -> Expr {
    for LoopFeed {
        defer,
        view,
        levels,
        site,
    } in feeds.into_iter().rev()
    {
        // The loop is what the view became, so it is recorded under the view, which is
        // itself recorded under the feed that rode the tap.
        let g = provenance::enter(
            view.value.node_id(),
            FEED_LABEL,
            provenance::Nature::Expansion,
        );
        let view = view.flatten(levels);
        let each = feed_each(defer, view, site);
        drop(g);
        // `expr_stmt` carries the body's type itself — an `ExprStmt`'s type *is*
        // its body's.
        body = Expr::expr_stmt(each, body);
    }
    body
}

/// `for x in collection: defer << x` — the loop `λ 𝑟 → (𝑟 ▷ collection) ▷ (λ x → Feed(defer,
/// x))`, indexed by the collection's position as a comprehension's step is, so a fed item whose
/// type reads the position reads the loop's binder. Its feed is at `site`, the site of the feed
/// the values came from.
fn feed_each(defer: Name, collection: FeedValue, site: Option<Rc<crate::ccl::site::Site>>) -> Expr {
    let domain_ty = collection
        .value
        .ty
        .read_view()
        .domain()
        .expect("a fed collection has a domain");
    let collection_ty = collection.value.ty.clone();
    let position = Name::fresh("__iter_record");
    let at = tvar(&position, domain_ty.clone());
    let item_ty = crate::ccl::ccl_utils::applied_type(&collection_ty, &at);
    let row = crate::ccl::ccl_utils::applied_type(&collection.row, &at);
    let x = Name::fresh("__fed");
    let feed =
        FeedValue::new(tvar(&x, item_ty.clone()), row).into_feed(defer, Occurrence::mint(), site);
    let mut lambda = Expr::lambda(x, Occurrence::mint(), item_ty.clone(), feed);
    lambda.ty = Type::fun(item_ty.clone(), Type::Base(BaseType::Unit));
    let read = Expr::apply(at, collection.value).with_ty(item_ty);
    let step = Expr::apply(read, lambda).with_ty(Type::Base(BaseType::Unit));
    // A loop over the collection is a read of it, so it is whatever the collection is.
    Expr::lambda(position, Occurrence::mint(), domain_ty.clone(), step).with_ty(Type::fun_like(
        &collection_ty,
        domain_ty,
        Type::Base(BaseType::Unit),
    ))
}

/// Rewrite one loop. `cont` is the raw continuation after the loop
/// statement; trailing reads of each accumulator inside it are re-pointed
/// at the extracted final value, and only then is the continuation itself
/// recursed into (so a later loop over the same variable sees the
/// extracted value as its own pre-loop binding).
///
/// The binding is emitted **decision-factored** — the writer body is an
/// opaque lambda applied to a snapshot tuple, exactly the shape
/// `transact_phase` emits for a commit decision:
///
/// ```text
/// __hist : D ⇒ {writes: {acc₀: {`fired{V₀} | `idle}, …}, __to_<feed>*} =
///   λ r → let __prev = (acc₀: get_prev_seq((__hist ≫ .writes ≫ .acc₀ ≫ fired, r, init₀)), …)
///         in (__prev.acc₀, …, r ▷ iter) ▷ (λ __p → ⟨RYW chain over __p⟩
///                                       ending in (writes: ⟨…⟩, __to_*: ⟨…⟩))
/// ```
///
/// Factoring here — where the pointful information exists — is what lets
/// induction and transaction bindings share ONE post-`lambda_elim` normal
/// form (`(guard, source) ▷ zip ≫ body`), so recognition splits snapshot
/// from body structurally and never rebuilds either. `writes` is a record keyed
/// by the variable written, as [`WriterWalk::body`] builds it for a transaction
/// too; the guard reads the *writes
/// projection* of the history (causal — see `check_letrec_causal`); each
/// feed rides the decision as a `__to_<feed>` field, hoisted as a loop over
/// `__hist ≫ .__to_<feed>` feeding each value ([`hoist_feeds`]) for `channelize` to route.
fn transform_loop(
    loop_site: StmtSite,
    position: Name,
    target: TypedBinding,
    iter: Expr,
    loop_body: Expr,
    cont: Expr,
    declared: &mut Declared,
) -> Expr {
    let (target, iter, loop_body) = carry_position(&position, target, iter, loop_body);
    // Accumulating variables in first-write order, with their value types and
    // every write to each.
    let mut accs: Vec<AccumulatorVariable> = Vec::new();
    collect_writes(&loop_body, declared, &mut accs);
    if accs.is_empty() {
        // A loop with no accumulator. If its body feeds — a stateless generator,
        // or an unwrapped `with begin():` block that mentions no root cell
        // (`for r in iter: with begin(): out << r`) —
        // it's the design's "plain map" path: each feed in the block becomes an
        // ordinary map of the loop source. Otherwise the body inlined to neither
        // a write nor a feed (a `for x: pure_call()` whose call didn't mutate) —
        // observationally a no-op; drop the loop and keep the continuation.
        if feeds(&loop_body) {
            let iter = unboxed_source(&iter);
            // The plain-map hoist below (`transform_feed_only_loop`) takes straight-line
            // feeds only. A body holding a **conditional** feed (`if p: out << e`, a
            // statement-`Case`) or a loop of its own stays whole instead: it becomes the loop
            // `λ 𝑟 → (𝑟 ▷ iter) ▷ (λ target → body)` at its position, the shape lowering gives
            // a feeding loop whose body feeds directly. `channelize` fans a conditional feed
            // out into one refined-source channel per feeding arm, and keys a feed under
            // nested loops by their positions. A nested loop reaches this phase as a `For`
            // where its body feeds through a call (`for b: say(b)`), which lowering cannot
            // see, so the body is rewritten first.
            if body_has_statement_case(&loop_body) || holds_loop(&loop_body) {
                // Normalize away the block's trailing `; unit` terminals (a
                // `with begin():` block lowers each arm as `Feed; unit` and the
                // whole `Case` as `Case; unit`), so the `Case` matches the clean
                // `{gᵢ → Feed; true → unit}` shape `channelize::try_extract_fanout_feed`
                // recognizes — the same shape a non-transactional conditional feed
                // lowers to directly.
                //
                // The products stay on the enclosing `letrec.loop`, unlike the two
                // paths that split per feed. One lambda carries the whole body
                // here, however many arms feed, so there is no product to hand to
                // any one feed statement.
                let body = strip_trailing_unit(rewrite(loop_body, declared));
                let body_ty = body.ty.clone();
                // The lambda's binder stands for the loop's target.
                let mut lambda = Expr::lambda(
                    target.name.clone(),
                    target.occurrence.duplicate(),
                    target.ty.clone(),
                    body,
                );
                lambda.ty = Type::fun(target.ty.clone(), body_ty);
                let map = crate::ccl::ccl_utils::indexed_loop(Some(position), iter, lambda);
                let cont = rewrite(cont, declared);
                return Expr::expr_stmt(map, cont);
            }
            return transform_feed_only_loop(
                loop_site, &position, target, iter, loop_body, cont, declared,
            );
        }
        return rewrite(cont, declared);
    }

    // A conditional induction write (`if p: total += x`) lowers to a
    // statement-position guard-`Case`; `WriterWalk` merges its branches into
    // one commit-gated decision with a per-accumulator value-`Case` write set
    // (see its `Case` arm). So the conditional case folds through the SAME
    // single-writer path as a plain loop — one writer over the full source, no
    // per-leg restricted sources — which recognition packages as a single-writer
    // `Transact` and op-conversion routes to the changelog `InductionStore`.

    // Fold the accumulators into a decision-factored history binding, then wrap it
    // in a nested `LetRec`: re-point the continuation's trailing reads at the
    // extracted finals, recurse into it, prepend the reads, and hoist the feeds.
    let fold = fold_induction_loop(&position, &target, &iter, loop_body, declared);
    let mut cont = cont;
    for (acc, x_final) in &fold.renames {
        rename_uses(&mut cont, acc, x_final);
        declared.advance(acc, x_final);
    }
    close_recurrence_group(
        vec![fold.binding],
        fold.reads,
        fold.feed_views,
        rewrite(cont, declared),
    )
}

/// The loop `For{position, target, iter, body}` with its position carried in its item where its
/// body reads it: `For{position, λ ξ → (iter(ξ), ξ), let target = 𝑝.0 in body[position ↦
/// 𝑝.1]}`, binding the item `𝑝`. Unchanged where the body reads no position, or where the
/// item's type reads it.
///
/// A loop's body is a function of its item: a writer body of its snapshot and its item alone,
/// and a feed's step of the element it is fed. A block's value is read at the loop's position
/// where the block stands ([`crate::ccl::transact_phase`]), so that read takes the position from
/// the item, and a branch reads the value only at the positions it runs at.
fn carry_position(
    position: &Name,
    target: TypedBinding,
    iter: Expr,
    body: Expr,
) -> (TypedBinding, Expr, Expr) {
    let (dom, item_ty) = fun_parts(&iter.ty);
    if !reads_position(position, &body, &item_ty) {
        return (target, iter, body);
    }
    let _g = provenance::enter(
        iter.node_id(),
        "letrec.carried_position",
        provenance::Nature::Expansion,
    );
    let x = Name::fresh("__zx");
    let at_x = tvar(&x, dom.clone());
    let tuple_ty = Type::Tuple(vec![item_ty.clone(), dom.clone()]);
    let source_ty = iter.ty.clone();
    let tuple = Expr::tuple(vec![
        Expr::apply(at_x.duplicate(), iter).with_ty(item_ty.clone()),
        at_x,
    ])
    .with_ty(tuple_ty.clone());
    let source = Expr::lambda(x.clone(), Occurrence::mint(), dom.clone(), tuple)
        .with_ty(Type::fun_like(&source_ty, dom.clone(), tuple_ty.clone()));
    let p = binding(Name::fresh("__item"), tuple_ty.clone());
    let component = |i: usize, ty: &Type| {
        let mut proj = Expr::proj_index(i);
        proj.ty = Type::fun(tuple_ty.clone(), ty.clone());
        Expr::apply(tvar(&p.name, tuple_ty.clone()), proj).with_ty(ty.clone())
    };
    let mut body = body;
    Subst::discharge_in_place(&mut body, position, &component(1, &dom));
    let ty = body.ty.clone();
    let body = Expr::let_in(target, component(0, &item_ty), body).with_ty(ty);
    (p, source, body)
}

/// Whether a loop's `body` reads its `position` where [`carry_position`] carries it: in its
/// value, with an item type that does not read it.
fn reads_position(position: &Name, body: &Expr, item_ty: &Type) -> bool {
    crate::ccl::ccl_utils::is_free_in_value(position, body)
        && !crate::ccl::subst::type_free_vars(item_ty).contains(position)
}

/// One accumulating mutable variable of an induction loop: the variable, the value
/// type its recurrence slot carries, and every write to it in the loop body.
///
/// One entry per variable, not per write. The variable's own `field_key` labels
/// its slot in the decision write set (`writes.acc`), so a variable the body
/// writes five times holds one slot and one entry, and [`collect_writes`]'s
/// traversal order fixes only the layout of `writes`, not which slot is which
/// variable.
pub(crate) struct AccumulatorVariable {
    pub name: Name,
    /// The first write's applied occurrence of the variable, which the binder of its
    /// value after the loop copies, so that binder resolves to the name.
    pub occurrence: NodeId,
    pub ty: Type,
    /// Every write to the variable, in [`collect_writes`]'s pre-order walk order:
    /// source order along the flattened statement spine, branch order inside a
    /// `Case`. Non-empty — an entry exists because a write created it.
    writes: Vec<StmtSite>,
}

impl AccumulatorVariable {
    /// Open a recording over one of the slot's products, named on the first write
    /// and blaming the rest.
    ///
    /// The slot belongs to the variable rather than to any one write, so every
    /// write answers with the slot's products. Only the first is ancestry: a later
    /// write's marker and `ExprStmt` die, and its value becomes a binding of the
    /// writer body ([`WriterWalk`]) rather than a product of the slot.
    ///
    /// TODO: blaming every write says which writes a product is about and not
    /// which one it came from. Two of the five products — the guard's seed and the
    /// trailing final read's default — are the variable's pre-loop binding, so they
    /// belong to its `MutDecl`, and the rest belong to the slot as a whole. Naming
    /// the `MutDecl` needs its `NodeId` threaded down from [`rewrite`]'s `MutDecl`
    /// arm, which is an ancestor of the loop statement and outside the body
    /// [`collect_writes`] walks.
    fn enter(&self, label: RewriteLabel, nature: provenance::Nature) -> RecordingGuard {
        let (first, rest) = self
            .writes
            .split_first()
            .expect("an accumulating variable has at least the write that created it");
        let g = first.enter(label, nature);
        for w in rest {
            w.blamed_in(&g);
        }
        g
    }
}

/// An induction loop folded into a single decision-factored history binding,
/// *without* touching the continuation — the reusable core shared by the
/// induction path ([`transform_loop`], which wraps it in a nested `LetRec`) and
/// the transaction path ([`crate::ccl::transact_phase`], which merges the
/// `binding` into a shared store letrec over the commit order, so a commit decision can read an
/// induction accumulator at its request position — the `cnt(r)` cross-domain
/// read). The caller applies `renames` to its continuation, recurses, prepends
/// `reads`, and hoists `feed_views`. The `hist`/type/`accs` fields let the
/// transaction phase synthesize a per-position accumulator read
/// (`__hist ≫ .writes ≫ .acc` applied at a position).
pub(crate) struct InductionFold {
    /// `(__hist, λ r → …)` — the guarded induction history binding.
    pub binding: (TypedBinding, Expr),
    /// Trailing final-value lets (`let x_final = final_read(…)`) to prepend
    /// to the continuation, in accumulator order.
    pub reads: Vec<(TypedBinding, Expr)>,
    /// `(acc, x_final)` renames to apply to the continuation before recursing.
    pub renames: Vec<(Name, Name)>,
    /// Feeds to hoist over the continuation, in source order.
    pub feed_views: Vec<LoopFeed>,
    /// The history binder and its shape, for per-position accumulator reads.
    pub hist: Name,
    pub hist_ty: Type,
    pub decision_ty: Type,
    /// Accumulating variables in first-write order. The order is the layout; a
    /// variable's slot in the write set is named by its `field_key`
    /// (`writes.acc`), not by its position here.
    pub accs: Vec<AccumulatorVariable>,
}

impl InductionFold {
    /// `__hist ≫ .writes ≫ .acc ≫ fired : domain ⇒ vty` — accumulator `i`'s writes,
    /// read by the name it declares rather than by `i`.
    /// A per-position cross-domain read of that accumulator (`acc(pos)`) is this
    /// applied at `pos`; the transaction phase uses it to resolve a `commits(r)`
    /// decision that reads an induction accumulator at its request position.
    ///
    /// The view is the slot's product, so the recording is the accumulating
    /// variable's: one slot's stream, named on the statement that writes it.
    /// Opening it here rather than at the call site is what puts it on the write
    /// statement at all — the caller is `transact_phase`, which holds the
    /// enclosing `transact.cross_domain_fold` recording on the loop statement and
    /// has no access to [`AccumulatorVariable`]'s writes.
    pub(crate) fn acc_view(&self, i: usize) -> Expr {
        let acc = &self.accs[i];
        let _g = acc.enter(ACCUMULATOR_LABEL, provenance::Nature::Expansion);
        writes_key_view(
            &self.hist,
            &self.hist_ty,
            &self.decision_ty,
            &acc.name.field_key(),
            &acc.ty,
        )
    }
}

/// See [`InductionFold`]. Caller must guard on a non-empty accumulator set
/// (an accumulator-free loop is a feed-only/no-op loop, handled separately).
///
/// `declared` supplies each accumulator's value type.
pub(crate) fn fold_induction_loop(
    position: &Name,
    target: &TypedBinding,
    iter: &Expr,
    loop_body: Expr,
    declared: &Declared,
) -> InductionFold {
    fold_with_edit_slots(
        position,
        target,
        iter,
        loop_body,
        declared,
        &EditSlots::new(),
        &mut Observations::default(),
    )
}

/// The projected roots of an enclosing transaction whose assignments ride edit slots, each
/// with the root's value type ([`WriterWalk::transaction`]).
pub(crate) type EditSlots = HashMap<Name, (Name, Type)>;

/// [`fold_induction_loop`] inside a transaction's writer, where an assignment to a root in
/// `edits` is an edit fed to the root's slot rather than a write of an accumulator. The loop's
/// history carries the edits as a tap, one per position, and a loop whose only writes are
/// edits folds with no accumulator.
fn fold_with_edit_slots(
    position: &Name,
    target: &TypedBinding,
    iter: &Expr,
    loop_body: Expr,
    declared: &Declared,
    edits: &EditSlots,
    observations: &mut Observations,
) -> InductionFold {
    let carried;
    let (target, iter, loop_body) = if reads_position(position, &loop_body, &fun_parts(&iter.ty).1)
    {
        let _g = provenance::enter(
            iter.node_id(),
            "letrec.carried_position",
            provenance::Nature::Expansion,
        );
        carried = carry_position(position, target.duplicate(), iter.duplicate(), loop_body);
        (&carried.0, &carried.1, carried.2)
    } else {
        (target, iter, loop_body)
    };
    let mut accs: Vec<AccumulatorVariable> = Vec::new();
    collect_writes(&loop_body, declared, &mut accs);
    accs.retain(|acc| !edits.contains_key(&acc.name));
    assert!(
        !accs.is_empty() || !edits.is_empty(),
        "fold_induction_loop: caller must guard on a non-empty accumulator set"
    );

    let r = position.clone();
    // The element at the position: a group's reads its key.
    let element_ty = {
        let source = source_fun(&iter.ty);
        let Type::Fun {
            binder,
            domain,
            codomain,
            ..
        } = &source
        else {
            panic!("letrec phase: loop source is not a function: {source}")
        };
        crate::ccl::subst::codomain_renamed(&mut Closed::default(), binder, domain, &r, codomain)
    };
    let domain_ty = loop_domain(iter);
    // The writer's argument carries nothing per position but the item, so a body whose value
    // reads the loop's position (a reading's operand, `src/ccl/observe_world.rs`) takes it from
    // the item, `(r, r ▷ iter)`. A type reading it stays over `r`, which `read_at_position`
    // reads at each position.
    let reads_position =
        crate::ccl::free_names::count(position, &loop_body, crate::ccl::free_names::VALUE_READS)
            > 0;
    let item_ty = match reads_position {
        true => Type::Tuple(vec![domain_ty.clone(), element_ty.clone()]),
        false => element_ty.clone(),
    };
    let acc_tys: Vec<Type> = accs.iter().map(|a| a.ty.clone()).collect();
    // The proposed write set, labelled by the accumulators' own names. A
    // positional tuple reads the same everywhere downstream and costs nothing
    // here, but the labels are the only record of which variable a slot belongs
    // to: `planning::plan_loops` is handed this and nothing else, so an
    // unlabelled write set leaves it inventing `acc0`/`acc1` from position, and
    // a slot identified only by position cannot be matched back to its variable
    // by anything downstream — including a second compilation of the same
    // program, which is what makes the labels worth carrying.
    let writes_ty = Type::Record(
        accs.iter()
            .map(|a| (a.name.field_key(), a.ty.clone()))
            .collect(),
    );

    let h = Name::fresh("__hist");

    let prev = Name::fresh("__prev");

    // The writer body reads and writes the accumulators: each reads its snapshot slot
    // `__p ▷ .i`, and the loop binder the item.
    let param = WriterParam::new(Name::fresh("__p"), acc_tys, item_ty.clone());
    let mut env: HashMap<Name, Expr> = HashMap::new();
    for (i, acc) in accs.iter().enumerate() {
        let _g = acc.enter(ACCUMULATOR_LABEL, provenance::Nature::Expansion);
        env.insert(acc.name.clone(), param.snapshot(i));
    }
    if reads_position {
        let item = param.item();
        let component = |i: usize, ty: &Type| {
            let mut proj = Expr::proj_index(i);
            proj.ty = Type::fun(item_ty.clone(), ty.clone());
            let mut app = Expr::apply(item.duplicate(), proj);
            app.ty = ty.clone();
            app
        };
        env.insert(position.clone(), component(0, &domain_ty));
        env.insert(target.name.clone(), component(1, &element_ty));
    } else {
        env.insert(target.name.clone(), param.item());
    }
    let p = param.name.clone();
    let p_ty = param.ty.clone();

    // A position writes the accumulators a write reaches, and the changelog records nothing
    // for the rest, so it stays sparse.
    let mut feed_counter = 0;
    let writes = accs
        .iter()
        .map(|a| (a.name.clone(), a.ty.clone()))
        .collect();
    let mut walk = WriterWalk::new(env, &mut feed_counter, None, writes, declared);
    walk.edit_slots = edits.clone();
    walk.observations = std::mem::take(observations);
    // A loop accumulator reads earlier positions. Its lookup is not a snapshot read.
    if !accs.is_empty() && !walk.observations.lookups.is_empty() {
        entry_accesses::visit_all(&loop_body, &mut |term| {
            if let Some(observer) = walk.observations.lookups.get(&term.node_id())
                && accs.iter().any(|acc| acc.name == observer.root)
            {
                walk.observations.missed.insert(observer.slot.clone());
            }
        });
    }
    let mut kept = Vec::new();
    walk.walk(loop_body, &mut kept);
    *observations = std::mem::take(&mut walk.observations);
    // The opaque writer body: `λ __p → ⟨chain⟩ ending in the decision`.
    let (body_lam, feeds, _) = walk.body(kept, param, None);

    // The decision as the writer states it, over its parameter `__p`. The record is exactly
    // the one the walk built (its type propagates through the kept `let`s), so `hist_ty` and
    // the body lambda match it by construction.
    // A body whose decision reads `__p` is a Pi, closed over it, so the codomain is opened at
    // `__p` for the rewrites below to read it by name.
    let writer_decision_ty = crate::ccl::subst::open_codomain(
        &body_lam.ty,
        &body_lam
            .ty
            .codomain()
            .expect("a writer body is a function to its decision"),
    );

    // The writer's argument at position `r`: each accumulator's previous value, read by
    // name out of the write set, then the loop's item `r ▷ iter`. The body's parameter stays
    // a positional tuple (`WriterParam`), which is what the drive builds.
    let mut snap_elts: Vec<Expr> = accs
        .iter()
        .map(|a| {
            let _g = a.enter(ACCUMULATOR_LABEL, provenance::Nature::Expansion);
            let mut proj = Expr::proj_field(a.name.field_key());
            proj.ty = Type::fun(writes_ty.clone(), a.ty.clone());
            let mut app = Expr::apply(tvar(&prev, writes_ty.clone()), proj);
            app.ty = a.ty.clone();
            app
        })
        .collect();
    let mut item_read = Expr::apply(tvar(&r, domain_ty.clone()), unboxed_source(iter));
    item_read.ty = element_ty.clone();
    if reads_position {
        item_read = Expr::tuple(vec![tvar(&r, domain_ty.clone()), item_read]);
        item_read.ty = item_ty.clone();
    }
    snap_elts.push(item_read);
    // The type rewrites read the argument without placing it, so they take copies that keep
    // its identity; the term places the argument itself.
    let components: Vec<Expr> = snap_elts.iter().map(Expr::clone_preserving_ids).collect();
    let mut snap = Expr::tuple(snap_elts);
    snap.ty = p_ty.clone();
    let whole = snap.clone_preserving_ids();

    // The decision at position `r` is the writer's codomain at that argument. A feed keyed
    // by the loop's position reads the item there, so the decision, and the history of
    // decisions, depend on the position
    // (`src/ccl/design/type-inference.md`, "A history's value may depend on its position").
    let at_position = |ty: &Type| read_at_position(ty, &p, &components, &whole, &prev);
    let decision_ty = at_position(&writer_decision_ty);
    // The recurrence binds the loop's history, so it is a collection — and a `Type::fun`
    // here rode down into everything lambda elimination mints out of the position binder,
    // the loop's own iteration source among them.
    let hist_ty = Type::fun_over(
        r.clone(),
        domain_ty.clone(),
        decision_ty.clone(),
        crate::ccl::ty::FunKind::Data(None),
    );

    // The recurrence guard reads each accumulator's own writes:
    // `(acc₀: get_prev_seq((__hist ≫ .writes ≫ .acc₀ ≫ fired, r, init₀)), …)` — a view of
    // the history is a causal reference (see `check_letrec_causal`), and an accumulator a
    // position leaves alone keeps the value of its latest earlier write. The defaults are the
    // accumulators' pre-loop bindings, under the labels of the write set they default.
    let guard = {
        let fields: Vec<(Label, Expr)> = accs
            .iter()
            .map(|a| {
                let _g = a.enter(ACCUMULATOR_LABEL, provenance::Nature::Expansion);
                let label = a.name.field_key();
                let view = writes_key_view(&h, &hist_ty, &decision_ty, &label, &a.ty);
                let arg_ty = Type::Tuple(vec![
                    crate::ccl::ccl_utils::history_ty(&domain_ty, &a.ty),
                    domain_ty.clone(),
                    a.ty.clone(),
                ]);
                let arg = Expr::tuple(vec![
                    view,
                    tvar(&r, domain_ty.clone()),
                    tvar(&a.name, a.ty.clone()),
                ])
                .with_ty(arg_ty.clone());
                let f = Expr::builtin(Builtin::GetPrevSeq).with_ty(Type::fun(arg_ty, a.ty.clone()));
                (label, Expr::apply(arg, f).with_ty(a.ty.clone()))
            })
            .collect();
        Expr::new(TypedExprNode::Record(RecordEntry::minted(fields))).with_ty(writes_ty.clone())
    };

    // λ r → let __prev = ⟨guard⟩ in (__prev.acc₀, …, r ▷ iter) ▷ __body.
    let mut decision = Expr::apply(snap, body_lam);
    decision.ty = decision_ty.clone();
    let lambda_body = Expr::let_in(binding(prev.clone(), writes_ty.clone()), guard, decision);
    let mut lambda = Expr::lambda(
        r.clone(),
        Occurrence::mint(),
        domain_ty.clone(),
        lambda_body,
    );
    lambda.ty = hist_ty.clone();

    // Trailing reads: one final value per accumulator — `final_read(__hist ≫ .writes ≫
    // .acc)`, the accumulator's carried value where the loop finishes — paired with the
    // `(acc → fresh-final)` rename the caller applies to its continuation (so a later
    // loop over the same variable accumulates from the read value). A sample of the
    // history rather than a reduction of a stream: where the loop runs no position the
    // store holds its seed, which is the pre-loop value or the one a retired version
    // handed on, so there is no default to supply.
    let mut reads: Vec<(TypedBinding, Expr)> = Vec::new();
    let mut renames: Vec<(Name, Name)> = Vec::new();
    for acc in accs.iter() {
        let _g = acc.enter(ACCUMULATOR_LABEL, provenance::Nature::Expansion);
        let vty = &acc.ty;
        let view = writes_key_view(&h, &hist_ty, &decision_ty, &acc.name.field_key(), vty);
        let mut f = Expr::builtin(Builtin::FinalRead);
        f.ty = Type::fun(view.ty.clone(), vty.clone());
        let mut read = Expr::apply(view, f);
        read.ty = vty.clone();

        let x_final = Name::fresh_like(&acc.name);
        renames.push((acc.name.clone(), x_final.clone()));
        let mut final_binding = binding(x_final, vty.clone());
        final_binding.occurrence = Occurrence::copied_from(acc.occurrence);
        reads.push((final_binding, read));
    }

    // Each in-loop feed as a hoistable `(defer, __hist ▷ .__to_<feed>)` view, in
    // source order (`hoist_feeds` preserves it).
    let feed_views = feeds
        .iter()
        .map(|f| {
            let _g = f.site.enter(FEED_LABEL, provenance::Nature::Expansion);
            // The decision carries the tap as `` {`fired{𝑉} | `idle} ``, so the
            // view reads the field at that type and eliminates `` `fired ``:
            // the channel is the fired positions with their values
            // ([`fired_project`](crate::ccl::ccl_utils::fired_project)).
            let value_ty = at_position(&f.value.row);
            let tap_ty = crate::ccl::ccl_utils::tap_variant_ty(value_ty.clone());
            let steps = vec![
                Expr::proj_field(f.field.clone()).with_ty(Type::fun(decision_ty.clone(), tap_ty)),
                crate::ccl::ccl_utils::fired_project(value_ty.clone()),
            ];
            let row = Type::fun_over(
                r.clone(),
                domain_ty.clone(),
                value_ty,
                crate::ccl::FunKind::Data(None),
            );
            let view = crate::ccl::ccl_utils::pointwise_view(
                &mut Closed::default(),
                tvar(&h, hist_ty.clone()),
                steps,
            );
            // This loop's positions are one more level over what the feed held.
            LoopFeed {
                defer: f.defer.clone(),
                view: FeedValue::new(view, row),
                levels: 1 + f.levels,
                site: f.fed_at.clone(),
            }
        })
        .collect();

    InductionFold {
        // The loop's site names the store this history becomes (`src/ccl/design/sites.md`,
        // "Stores").
        binding: (
            TypedBinding {
                site: target.site.clone(),
                ..binding(h.clone(), hist_ty.clone())
            },
            lambda,
        ),
        reads,
        renames,
        feed_views,
        hist: h,
        hist_ty,
        decision_ty,
        accs,
    }
}

/// Rewrite an accumulator-free loop — one whose `with begin():` block mentions no
/// root cell and was unwrapped onto it (`for target in iter: out << value`) —
/// to the plain-map form. Each
/// feed in the block becomes a loop of its own, `iter ≫ (λ target → Feed(defer, value))`,
/// which `channelize` routes as an ordinary loop's feed: its channel is the loop
/// source mapped through the fed value at each position. There is no history
/// binding and no letrec.
fn transform_feed_only_loop(
    loop_site: StmtSite,
    position: &Name,
    target: TypedBinding,
    iter: Expr,
    loop_body: Expr,
    cont: Expr,
    declared: &mut Declared,
) -> Expr {
    let mut prefix: Vec<Kept> = Vec::new();
    let mut feeds: Vec<FedAt> = Vec::new();
    collect_feed_only(loop_body, &mut prefix, &mut feeds);
    debug_assert!(
        !feeds.is_empty(),
        "letrec phase: accumulator-free loop with no feed — lowering rejects an empty \
         `with begin():` block, so a `For` here always carries a feed"
    );
    let mut body_out = rewrite(cont, declared);
    // Emit in reverse so the first source feed ends up outermost — channelize
    // collects feeds outermost-first into the channel union, preserving source
    // order (mirrors the accumulator path's hoist ordering).
    for (defer, defer_occurrence, value, site, fed_at, in_scope) in feeds.into_iter().rev() {
        // The map is what this feed became: one per feed, so each is recorded
        // against its own statement rather than all of them against the loop.
        // The enclosing `letrec.loop` mints nothing of its own on this path —
        // an accumulator-free loop is its feeds — so the `For` rides the blame
        // column instead: the map iterates, and the loop keyword is what that
        // is about, without being an ancestor of a node the feed produced.
        let g = site.enter(FEED_LABEL, provenance::Nature::Expansion);
        loop_site.blamed_in(&g);

        // The loop with this feed alone in its body,
        // `λ 𝑟 → (𝑟 ▷ iter) ▷ (λ target → Feed(defer, value))`, which `channelize` routes as
        // it does any loop's feed. Each binds a position of its own.
        //
        // The feed is the source statement's, under the bindings before it that it reads, and
        // the lambda's binder stands for the loop's target. The bindings close the statement
        // rather than its value: a binding a type in the value reads stays a `let`, and around
        // the value that `let` would discharge its definition into the value's type.
        let unit = Type::Base(BaseType::Unit);
        let feed = close_over(
            value.into_feed(defer, defer_occurrence, fed_at),
            &prefix[..in_scope],
        );
        let mut lambda = Expr::lambda(
            target.name.clone(),
            target.occurrence.duplicate(),
            target.ty.clone(),
            feed,
        );
        lambda.ty = Type::fun(target.ty.clone(), unit);
        let own = position.refreshed();
        let lambda = Subst::rename(position.clone(), own.clone()).apply_expr(&lambda);
        let each = crate::ccl::ccl_utils::indexed_loop(Some(own), iter.duplicate(), lambda);
        // As above: `expr_stmt` carries the continuation's type itself.
        body_out = Expr::expr_stmt(each, body_out);
    }
    body_out
}

/// A feed's target, payload, statement attribution and site, and how many of the body's
/// bindings ([`collect_feed_only`]'s `prefix`) are in scope at it.
type FedAt = (
    Name,
    Occurrence,
    FeedValue,
    StmtSite,
    Option<Rc<crate::ccl::site::Site>>,
    usize,
);

/// Collect an accumulator-free body's feeds, and its bindings in `prefix`.
/// Discarded pure results contain no feed or mutable-write markers.
fn collect_feed_only(expr: Expr, prefix: &mut Vec<Kept>, out: &mut Vec<FedAt>) {
    let stmt_id = expr.node_id();
    match expr.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            prefix.push(Kept::Let(Some(stmt_id), binding, *bound_expr));
            collect_feed_only(*body, prefix, out);
        }
        TypedExprNode::ExprStmt { expr: effect, body } => {
            let site = StmtSite::new(stmt_id, effect.node_id());
            match effect.node {
                TypedExprNode::Feed {
                    name_occurrence,
                    name,
                    value,
                    row,
                    site: fed_at,
                } => {
                    let value = FeedValue::new(*value, row);
                    out.push((name, name_occurrence, value, site, fed_at, prefix.len()));
                }
                other => {
                    let pure = Expr {
                        node: other,
                        ..*effect
                    };
                    // An inlined call can leave its discarded result after its out.
                    assert!(
                        !contains_marker(&pure) && !feeds(&pure),
                        "letrec phase: unexpected statement in an unwrapped `with begin():` block: {}",
                        symbolic(&pure)
                    );
                }
            }
            collect_feed_only(*body, prefix, out);
        }
        TypedExprNode::Lit(Lit::Unit) => {}
        other => panic!(
            "letrec phase: unexpected node in an unwrapped `with begin():` block: {}",
            symbolic(&Expr::throwaway(other).with_ty(expr.ty))
        ),
    }
}

/// Each mutable variable's value type, read off the binder that declares it.
///
/// Inference types that binder at the join of the seed and every write (`emit_mut_decl`), so
/// it is the one place the whole type is stated: a write names its variable without its type,
/// and a variable nothing reads has no reference to carry it. Names are unique by this phase,
/// so one map built over the whole tree serves every loop in it. A phase that advances a
/// variable to a fresh name, after a loop or a write outside one, records the new name as the
/// same variable ([`Declared::advance`]).
///
/// It also carries `std`'s `Option` declaration, which a write path through a partial
/// collection's entry reads with (`place::select_entry`). It is `None` only for a tree that
/// links no `std`, which holds no partial collection to write through.
pub(crate) struct Declared {
    tys: HashMap<Name, Type>,
    option: Option<Rc<crate::ccl::nominal::NominalDecl>>,
}

impl Declared {
    pub(crate) fn of(expr: &Expr, option: Option<&Rc<crate::ccl::nominal::NominalDecl>>) -> Self {
        let mut tys = HashMap::new();
        collect_mut_value_types(expr, &mut tys);
        Declared {
            tys,
            option: option.cloned(),
        }
    }

    /// Record `to` as the variable `from` advanced to, which later writes name.
    pub(crate) fn advance(&mut self, from: &Name, to: &Name) {
        let ty = self.value_ty(from).clone();
        self.tys.insert(to.clone(), ty);
    }

    /// `std`'s `Option` declaration, the answer type of a checked lookup.
    pub(crate) fn option(&self) -> Option<&Rc<crate::ccl::nominal::NominalDecl>> {
        self.option.as_ref()
    }

    /// The value type of the mutable variable `name`.
    fn value_ty(&self, name: &Name) -> &Type {
        self.tys.get(name).unwrap_or_else(|| {
            panic!(
                "letrec phase: mutable variable `{name}` has no declaring binder in the tree, \
                 neither a `MutDecl` nor a borrowed parameter"
            )
        })
    }
}

/// Collect the loop's accumulating variables in first-write order, each with its
/// declared value type — the join inference records over the seed and every write —
/// and the statements of every write to it.
///
/// One variable is one recurrence slot however many times the body writes it, so a
/// repeat write extends that variable's entry rather than adding one; the entry
/// order is the order of first writes, which is the slot order
/// ([`AccumulatorVariable`]).
fn collect_writes(expr: &Expr, declared: &Declared, out: &mut Vec<AccumulatorVariable>) {
    collect_writes_in(expr, None, declared, &mut Vec::new(), out);
}

/// `stmt` is the `ExprStmt` whose effect `expr` is, when the walk arrived through
/// one. Post-[`flatten_spine`] every write on a statement chain is a direct
/// `ExprStmt` effect, so a write reached with `stmt` unset is one in a
/// hand-built tree; its own node then stands as the whole site.
///
/// `introduced` names the mutable variables a [`TypedExprNode::MutDecl`] on the way down
/// declared. A write to one of those accumulates over the introduction's own scope, so it
/// is not this loop's — the inner loop that sequences it carries it, and claiming it here
/// would give this loop a key whose seed names something bound inside its own body.
fn collect_writes_in(
    expr: &Expr,
    stmt: Option<NodeId>,
    declared: &Declared,
    introduced: &mut Vec<Name>,
    out: &mut Vec<AccumulatorVariable>,
) {
    if let TypedExprNode::MutDecl {
        binding,
        init,
        body,
        ..
    } = &expr.node
    {
        collect_writes_in(init, None, declared, introduced, out);
        introduced.push(binding.name.clone());
        collect_writes_in(body, None, declared, introduced, out);
        introduced.pop();
        return;
    }
    if let TypedExprNode::MutWrite {
        place:
            Place {
                root: PlaceRoot::Binding(name),
                occurrence: name_occurrence,
                ..
            },
        ..
    } = &expr.node
        && !introduced.contains(name)
    {
        let write = expr.node_id();
        let site = StmtSite::new(stmt.unwrap_or(write), write);
        match out.iter_mut().find(|a| a.name == *name) {
            Some(acc) => acc.writes.push(site),
            None => out.push(AccumulatorVariable {
                name: name.clone(),
                occurrence: name_occurrence.id(),
                ty: declared.value_ty(name).clone(),
                writes: vec![site],
            }),
        }
    }
    if let TypedExprNode::ExprStmt { expr: effect, body } = &expr.node {
        collect_writes_in(effect, Some(expr.node_id()), declared, introduced, out);
        collect_writes_in(body, None, declared, introduced, out);
        return;
    }
    expr.walk_children(|c| collect_writes_in(c, None, declared, introduced, out));
}

/// Drop the trailing `; unit` terminals a `with begin():` block lowering leaves
/// on a read-only feed body, recursively: `ExprStmt { effect, unit }` collapses to
/// the normalized `effect`, a statement-`Case`'s arm bodies are normalized in
/// place, and so is the body of each `let` ahead of them, such as the bindings of a loop's
/// item and of the values of its blocks ([`crate::ccl::transact_phase`]). The result is the
/// clean generator body (`Case { gᵢ → Feed; true → unit }` / a bare `Feed`) under its `let`s
/// that `channelize`'s feed fan-out recognizes.
fn strip_trailing_unit(expr: Expr) -> Expr {
    // The rebuilt `Case` below is the same logical node with stripped branch
    // bodies, so it carries its original `NodeId`; a pass that minted here would
    // break the node's link to the source it came from. See
    // `src/ccl/design/provenance.md`, "Node identity".
    let node_id = expr.node_id();
    match expr.node {
        TypedExprNode::ExprStmt { expr: effect, body }
            if matches!(body.node, TypedExprNode::Lit(Lit::Unit)) =>
        {
            strip_trailing_unit(*effect)
        }
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            let mut rebuilt =
                Expr::let_in_preserving(node_id, binding, *bound_expr, strip_trailing_unit(*body));
            rebuilt.user_annotation = expr.user_annotation;
            rebuilt
        }
        TypedExprNode::Case {
            scrutinee,
            branches,
            refuted,
        } => {
            let branches = branches
                .into_iter()
                .map(|b| Branch {
                    pattern: b.pattern,
                    guard: b.guard,
                    body: strip_trailing_unit(b.body),
                })
                .collect();
            let mut rebuilt = Expr::preserve(
                node_id,
                TypedExprNode::Case {
                    scrutinee,
                    branches,
                    refuted,
                },
            )
            .with_ty(expr.ty);
            rebuilt.user_annotation = expr.user_annotation;
            rebuilt
        }
        _ => expr,
    }
}

/// Whether a loop body contains a **statement-position** `Case` (`if p: …`, lowered to
/// `ExprStmt { effect: Case{scrutinee: None}, … }`, or a `match`, whose `Case` has a
/// scrutinee) — a conditional feed/write. Distinguishes a conditional feed loop (fanned out by
/// `channelize`, which reads a `match` as the guards it converts to) from a straight-line feed
/// loop (hoisted by `transform_feed_only_loop`). Ignores *value*-position `Case`s (a ternary in
/// a feed value is straight-line).
fn body_has_statement_case(expr: &Expr) -> bool {
    if let TypedExprNode::ExprStmt { expr: effect, .. } = &expr.node
        && matches!(&effect.node, TypedExprNode::Case { .. })
    {
        return true;
    }
    expr.any_child(body_has_statement_case)
}

/// Replace the terminal `Unit` of a statement chain with `tail` — splicing the
/// post-`Case` remainder onto the end of a branch's chain (both end in `Unit`).
fn splice_after_unit(chain: Expr, tail: Expr) -> Expr {
    match chain.node {
        TypedExprNode::Lit(Lit::Unit) => tail,
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => Expr::let_in(binding, *bound_expr, splice_after_unit(*body, tail)),
        TypedExprNode::ExprStmt { expr, body } => {
            Expr::expr_stmt(*expr, splice_after_unit(*body, tail))
        }
        // A mutable variable the branch introduces scopes over the rest of that branch,
        // so the splice goes inside it as it does inside a `Let`. Splicing after it
        // instead leaves the whole introduction in *effect* position, where a statement
        // walk meets a `MutDecl` as an `ExprStmt`'s effect and has no arm for it.
        TypedExprNode::MutDecl {
            storage,
            binding,
            init,
            body,
        } => {
            let spliced = splice_after_unit(*body, tail);
            let ty = spliced.ty.clone();
            Expr::preserve(
                chain.node_id,
                TypedExprNode::MutDecl {
                    binding,
                    init,
                    body: Box::new(spliced),
                    storage,
                },
            )
            .with_ty(ty)
        }
        // A `Unit`-valued terminal that is not the sentinel — a branch whose last
        // statement is a bare write or feed, which lowering leaves unwrapped
        // (`{p → acc := e; true → unit}`). It is a statement, so `tail` sequences
        // after it.
        other if matches!(chain.ty, Type::Base(BaseType::Unit)) => {
            let terminal = Expr {
                node: other,
                ty: chain.ty,
                user_annotation: chain.user_annotation,
                capabilities: chain.capabilities,
                own_capabilities: chain.own_capabilities,
                node_id: chain.node_id,
                site: chain.site,
            };
            Expr::expr_stmt(terminal, tail)
        }
        // A non-chain terminal: recursion has reached a leaf that is not the
        // `Unit` sentinel a lowered chain ends in, so there is nowhere to splice
        // `tail`. This is reachable only if `tail` is itself empty — otherwise we
        // would silently drop continuation code (the worst failure for a
        // statement chain). Lowering guarantees every spliceable branch ends in
        // `Unit`, so assert the tail is trivial here rather than discarding it.
        other => {
            debug_assert!(
                matches!(tail.node, TypedExprNode::Lit(Lit::Unit)),
                "splice_after_unit would drop a non-trivial tail onto a non-`Unit` terminal"
            );
            Expr::new(other)
        }
    }
}

/// One binding a [`WriterWalk`] keeps: a `let`, or the recurrence group an inner loop
/// folds to.
// A writer holds a short vector of these, mostly `let`s, so boxing the large variant would
// allocate once per binding to shrink the rare one.
#[allow(clippy::large_enum_variant)]
pub(crate) enum Kept {
    /// A `let`: the source node it moves, or `None` for one the walk mints, then its
    /// binder and value.
    Let(Option<NodeId>, TypedBinding, Expr),
    /// An inner loop's history bindings. They are mutually recursive, so there is no
    /// value to substitute for one: the group is kept whole.
    Group(Vec<(TypedBinding, Expr)>),
}

impl Kept {
    fn binders(&self) -> Vec<&Name> {
        match self {
            Kept::Let(_, b, _) => vec![&b.name],
            Kept::Group(bs) => bs.iter().map(|(b, _)| &b.name).collect(),
        }
    }

    fn reads(&self, name: &Name) -> bool {
        match self {
            Kept::Let(_, _, value) => reads(name, value),
            Kept::Group(bs) => bs.iter().any(|(_, value)| reads(name, value)),
        }
    }

    /// `body` under this binding. A moved `let` keeps its node.
    fn wrap(self, body: Expr) -> Expr {
        match self {
            Kept::Let(Some(id), b, value) => Expr::let_in_preserving(id, b, value, body),
            Kept::Let(None, b, value) => Expr::let_in(b, value, body),
            Kept::Group(bs) => close_recurrence_group(bs, Vec::new(), Vec::new(), body),
        }
    }
}

/// `e` closed under the entries of `kept` it reads, transitively, since an entry it reads may
/// read another: what a value leaving the scope of `kept` takes with it. A `let` that the
/// term reads at most once, and that no type in the term reads, is substituted for its read,
/// which shares nothing it would not. The others are α-renamed, because two copies in sibling
/// positions of one writer body reach the same scope once `lambda_elim` lifts each `let` out
/// of it, where two bindings of one name shadow.
///
/// Where a type in the term reads the binder, the binder stays. Typing derives that type from
/// the term, and it needs the variable there: a `match` over `𝑥` is refined by
/// `𝑥 ▷ ctor_is(…)`, and a `match` over `𝑥`'s definition is not.
fn close_in_place<T: Closable>(e: &mut T, kept: &[Kept]) {
    let needed = needed_by_reads(kept, |name| e.reads(name));
    for (entry, _) in kept.iter().zip(&needed).rev().filter(|(_, n)| **n) {
        match entry {
            Kept::Let(_, b, value) if e.substitutable(&b.name) => e.discharge(&b.name, value),
            Kept::Let(_, b, value) => e.under_fresh_let(b.duplicate(), value.duplicate()),
            Kept::Group(bs) => e.under_group(bs.duplicate()),
        }
    }
}

/// Whether a guard of a `Case` in `e`, other than its last branch's, reads `name`. Such a read
/// counts once in the term and more than once in the decision: `lambda_elim` compiles a
/// first-match `Case` to restricts whose every later branch reads the negation of each guard
/// before it, so substituting the definition there evaluates it once per later branch.
fn read_by_a_guard_before_the_last(name: &Name, e: &Expr) -> bool {
    if let TypedExprNode::Case { branches, .. } = &e.node
        && let Some((_, earlier)) = branches.split_last()
        && earlier.iter().any(|br| reads(name, &br.guard))
    {
        return true;
    }
    e.any_child(|child| read_by_a_guard_before_the_last(name, child))
}

/// Whether a binding of a recurrence group in `e`, an inner loop's history, reads `name`: the
/// seed of a loop that [`WriterWalk::bind_inner_seeds`] bound. Substituted there, the definition
/// stands under the history's parameter, which letrec recognition does not restate onto the
/// enclosing position (`planning::loops`, `onto_enclosing`).
fn read_by_a_recurrence(name: &Name, e: &Expr) -> bool {
    if let TypedExprNode::LetRec { bindings, .. } = &e.node
        && bindings.iter().any(|(_, def)| reads(name, def))
    {
        return true;
    }
    e.any_child(|child| read_by_a_recurrence(name, child))
}

/// [`close_in_place`] for a term.
fn close_over(mut e: Expr, kept: &[Kept]) -> Expr {
    close_in_place(&mut e, kept);
    e
}

/// What [`close_in_place`] closes: a term, or a feed's fed value and row, which close together.
trait Closable {
    /// Whether the value or its types read `name`.
    fn reads(&self, name: &Name) -> bool;
    /// Whether a `let` of `name` is substituted for its read rather than kept: the value reads
    /// `name` at most once, and no type in the value reads it.
    fn substitutable(&self, name: &Name) -> bool;
    fn discharge(&mut self, name: &Name, definition: &Expr);
    /// Under `binding` renamed to a fresh name.
    fn under_fresh_let(&mut self, binding: TypedBinding, definition: Expr);
    fn under_group(&mut self, bindings: Vec<(TypedBinding, Expr)>);
}

impl Closable for Expr {
    fn reads(&self, name: &Name) -> bool {
        reads(name, self)
    }

    fn substitutable(&self, name: &Name) -> bool {
        use crate::ccl::free_names::{EVERY_READ, VALUE_READS, count};
        let in_term = count(name, self, VALUE_READS);
        in_term <= 1
            && count(name, self, EVERY_READ) == in_term
            && !read_by_a_guard_before_the_last(name, self)
            && !read_by_a_recurrence(name, self)
    }

    fn discharge(&mut self, name: &Name, definition: &Expr) {
        *self = Subst::discharge_env_in_place(
            std::mem::take(self),
            &HashMap::from([(name.clone(), definition.duplicate())]),
            crate::ccl::Ids::Fresh,
        );
    }

    fn under_fresh_let(&mut self, mut binding: TypedBinding, definition: Expr) {
        let body = refresh_let_binder(&mut binding, std::mem::take(self));
        *self = Expr::let_in(binding, definition, body);
    }

    fn under_group(&mut self, bindings: Vec<(TypedBinding, Expr)>) {
        *self = close_recurrence_group(bindings, Vec::new(), Vec::new(), std::mem::take(self));
    }
}

impl Closable for FeedValue {
    fn reads(&self, name: &Name) -> bool {
        FeedValue::reads(self, name)
    }

    fn substitutable(&self, name: &Name) -> bool {
        self.value.substitutable(name)
    }

    fn discharge(&mut self, name: &Name, definition: &Expr) {
        self.substitute(&Subst::discharge(name.clone(), definition.duplicate()));
    }

    fn under_fresh_let(&mut self, mut binding: TypedBinding, definition: Expr) {
        let old = binding.name.clone();
        binding.name = old.refreshed();
        self.substitute(&Subst::discharge(
            old,
            tvar(&binding.name, binding.ty.clone()),
        ));
        self.bind_let(binding, definition);
    }

    fn under_group(&mut self, bindings: Vec<(TypedBinding, Expr)>) {
        let row_reads = crate::ccl::subst::type_free_vars(&self.row);
        assert!(
            !bindings.iter().any(|(b, _)| row_reads.contains(&b.name)),
            "a contribution's row reads a recursive binding it is closed over, which no `let` \
             can lift out of the row: {}",
            self.row
        );
        self.value.under_group(bindings);
    }
}

/// Which entries of `kept` `e` reads, transitively: the ones [`close_in_place`] puts it under.
fn needed_by(e: &Expr, kept: &[Kept]) -> Vec<bool> {
    needed_by_reads(kept, |name| reads(name, e))
}

fn needed_by_reads(kept: &[Kept], reads: impl Fn(&Name) -> bool) -> Vec<bool> {
    let mut needed = vec![false; kept.len()];
    for i in (0..kept.len()).rev() {
        needed[i] = kept[i].binders().into_iter().any(|name| {
            reads(name)
                || kept[i + 1..]
                    .iter()
                    .zip(&needed[i + 1..])
                    .any(|(later, kept_later)| *kept_later && later.reads(name))
        });
    }
    needed
}

/// Whether two of `values` read one entry of `kept`, so that closing each over `kept`
/// would copy that entry into both.
fn share_a_binding(values: &[&Expr], kept: &[Kept]) -> bool {
    let mut readers = vec![0usize; kept.len()];
    for v in values {
        for (n, needed) in readers.iter_mut().zip(needed_by(v, kept)) {
            *n += usize::from(needed);
        }
    }
    readers.iter().any(|&n| n > 1)
}

/// Whether `e` is an `if` or a `match` some branch of which writes, feeds, or runs a loop. The
/// write may sit in a binding of the branch (`u = if …: x += 1; …`), off the branch's spine.
pub(crate) fn is_writing_case(e: &Expr) -> bool {
    matches!(e.node, TypedExprNode::Case { .. }) && (holds_loop(e) || writes(e) || feeds(e))
}

/// The end of a chain of statements, which is `unit`.
fn assert_statement_end(end: &Expr) {
    assert!(
        matches!(end.node, TypedExprNode::Lit(Lit::Unit)),
        "writer walk: unexpected node in a statement chain: {}",
        symbolic(end)
    );
}

/// Whether a [`WriterWalk`] keeps a binding of `value` rather than inlining it.
///
/// A value whose type names a term is inlined, because a binder of that type carries the
/// name out of the value: into the tap type of a feed that reads it, or, for a refined
/// write's contribution `{Int | __elem == __anf + 1}`, to a read segment's snapshot binder
/// that an opaque binding leaves standing in the type (see the walk's `Let` arm). A value
/// that is a lambda or a cast is inlined too: bound at the writer's domain, a
/// comprehension's collection has a type reading the writer's parameter
/// (`{[0, 2] | __elem ▷ xs ▷ (λ z → z > __p.0)} ⤇ Int`), which `lambda_elim` does not
/// eliminate the parameter from. An aggregate is kept: its type is its result's. A literal
/// is inlined as well: it costs nothing to copy, and a list literal bound to a name reaches
/// op-conversion without the `iterate` planning puts before one it meets in place. A boxed
/// value, a sum `Σ (σ : 𝐾). 𝐶`, is inlined too: a binding read after a step that drops keys,
/// a write under an `if` read by the commit arm, pairs with the reader's input in a `zip`
/// (`operator_conversion`'s `Var` arm), and that zip never completes on a boxed binding.
pub(crate) fn keeps(value: &Expr) -> bool {
    keeps_shape(value) && crate::ccl::subst::type_free_vars(&value.ty).is_empty()
}

/// Whether `value` is of a shape [`keeps`] keeps, whatever its type names: not a lambda, a cast,
/// a literal or a sum.
fn keeps_shape(value: &Expr) -> bool {
    !matches!(
        value.node,
        TypedExprNode::Lambda { .. }
            | TypedExprNode::Cast { .. }
            | TypedExprNode::Lit(_)
            | TypedExprNode::List(_)
    ) && !matches!(
        value.ty.peel_refinements(),
        Type::Fun { fun_kind, .. } if !fun_kind.witnesses().is_empty()
    )
}

/// A transparent binding stays in the writer if every name its type still reads at lambda
/// elimination leaves the scope with it. A value refinement may read the snapshot directly.
/// A data domain or a witness projection keeps its dependencies through erasure.
fn keeps_under(value: &Expr, kept: &[Kept]) -> bool {
    if !keeps_shape(value) {
        return false;
    }
    let mut ty = value.ty.clone();
    crate::ccl::erase_refinements::erase_in_type(&mut ty);
    crate::ccl::subst::type_free_vars(&ty)
        .iter()
        .all(|n| kept.iter().any(|k| k.binders().contains(&n)))
}

/// `guard`, a branch guard of a writing `Case` the walk merges, bound once in `kept` where it
/// is more than a read of a bound value, and the read of its binder. Every merge of the `Case`
/// reads the guard: each variable's merge, each written path and each slot of a merged tuple
/// holds a copy, and a nested `Case` copies the outer guards into each of its own. Bound,
/// those copies are reads of one value, so the decision grows with the variables a `Case`
/// changes rather than with their product with the guards' size. Every guard is evaluated
/// wherever the `Case` is reached already: `lambda_elim` compiles each merge to a union of
/// restricts over the arm predicates, each of which reads every guard before it.
///
/// A guard that tests a tag stays in place: an arm's checked read of a map entry is typed by
/// the `variant_is` test of the guard above it, which proves the key present. So does a guard
/// that binds a name, whose copies each take their own binder.
fn bind_guard(guard: Expr, kept: &mut Vec<Kept>) -> Expr {
    fn tests_a_tag_or_binds(e: &Expr) -> bool {
        matches!(
            e.node,
            TypedExprNode::Builtin(Builtin::VariantIs(_))
                | TypedExprNode::Let { .. }
                | TypedExprNode::Lambda { .. }
        ) || e.any_child(tests_a_tag_or_binds)
    }
    if matches!(guard.node, TypedExprNode::Lit(_))
        || is_projection_path(&guard)
        || !keeps(&guard)
        || tests_a_tag_or_binds(&guard)
    {
        return guard;
    }
    let ty = guard.ty.clone();
    let name = Name::fresh("__guard");
    kept.push(Kept::Let(None, binding(name.clone(), ty.clone()), guard));
    tvar(&name, ty)
}

/// Whether `value` is a variable or a chain of projections out of one, `__p.2.0`: a read of a
/// part of a value already bound, which costs nothing to repeat.
fn is_projection_path(value: &Expr) -> bool {
    match &value.node {
        TypedExprNode::Var(_) => true,
        TypedExprNode::Apply { argument, function } => {
            matches!(function.node, TypedExprNode::Proj(_)) && is_projection_path(argument)
        }
        _ => false,
    }
}

/// A copy of `value`, a variable's value in the walk's environment, placed in the tree. The
/// environment holds one term for each variable, and each placement of it is a second binding of
/// every name it binds, so the copy renames them (`src/ccl/design/type-inference.md`, "Every
/// binder is bound in one place").
fn placed_copy(value: &Expr) -> Expr {
    let mut copy = value.duplicate();
    crate::ccl::scope::freshen_bound_names(&mut copy, crate::ccl::Ids::Fresh);
    copy
}

/// Bind `value`, what the mutable variable `name` holds after its declaration, a write or a
/// merge, to a fresh binder in `kept`, and return the read of it the environment holds:
/// inlined, each value that reads `name` twice doubles what follows it. A value [`keeps`]
/// declines is returned as it is.
///
/// The binder is at `occurrence`: the declaration's or the write's, which the walk consumes,
/// or for a merge a copy of the last of those.
fn bind_value(kept: &mut Vec<Kept>, name: &Name, occurrence: Occurrence, value: Expr) -> Expr {
    if !keeps(&value) {
        return value;
    }
    let mut b = binding(Name::fresh_like(name), value.ty.clone());
    b.occurrence = occurrence;
    let read = tvar(&b.name, b.ty.clone());
    kept.push(Kept::Let(None, b, value));
    read
}

/// Check each arm at the merge that introduces its tap. A nested merge has already checked
/// its own branches. The enclosing arm must pass that tap through unchanged.
#[cfg(any(debug_assertions, test))]
fn check_write_tap(tap: &Expr, written: bool, inherited: Option<&Expr>) {
    use crate::ccl::{FieldKey, V_FIRED, V_IDLE};
    let valid = match inherited {
        Some(previous) => tap == previous,
        None => matches!(&tap.node, TypedExprNode::Apply { function, .. }
            if matches!(&function.node, TypedExprNode::Builtin(Builtin::VariantWrap(FieldKey::Name(tag)))
                if *tag == if written { V_FIRED } else { V_IDLE })),
    };
    assert!(
        valid,
        "a held tap fires exactly on the paths that write the variable: {}",
        symbolic(tap)
    );
}

/// One branch of a `Case` the writer walk has walked, before its values are closed over
/// its bindings ([`WriterWalk::walk_case`]).
struct Arm {
    /// The branch's guard, resolved before the `Case`.
    guard: Expr,
    /// The branch's first-match predicate: its guard and no earlier one.
    pi: Expr,
    /// What each variable holds where the branch ends.
    env: HashMap<Name, Expr>,
    /// The variables that hold their tap where the branch ends
    /// ([`WriterWalk::held_as_taps`]).
    held_as_taps: HashSet<Name>,
    /// The branch's own bindings.
    kept: Vec<Kept>,
    /// Each variable the branch writes, with the path within the branch on which it does.
    written: Vec<(Name, Expr)>,
    /// The value the branch ends in, for a `Case` in value position.
    end: Option<Expr>,
    /// The feeds the branch makes, in the walk's `feeds`, each with its value and fire path
    /// relative to the branch.
    feeds: std::ops::Range<usize>,
}

/// The transaction and its nested writers discharge one set of pending lookups. Only
/// the transaction collects their taps. A nested writer leaves them in its history.
#[derive(Default)]
struct Observations {
    /// The entry observations the walk feeds where the block evaluates their keys, each by its
    /// lookup's key occurrence (`transact_phase::entry_accesses::EntryPlan`).
    lookups: HashMap<NodeId, Rc<Observer>>,
    /// The slots of the observations, which the decision carries in `entry_accesses` rather
    /// than as taps.
    slots: HashSet<Name>,
    /// The slots with a key the walk could not observe.
    missed: HashSet<Name>,
}

/// The walk that builds a writer body from its block of statements: a mutation loop's body
/// ([`fold_induction_loop`]) and a `with begin():` block (`transact_phase::build_writer`)
/// alike.
///
/// It threads the read-your-writes environment. A transparent `let`, a write's value, a
/// declaration's initial value and the value an `if` merges for a variable stay bindings
/// ([`Kept`], [`keeps`]); the environment holds a read of each. A statement-`if` walks each
/// branch from the environment it meets, then merges every variable a branch changed into
/// a first-match value-`Case` over the branch guards, whose arms read the branch's values
/// and whose fall-through reads the value before the `if`. The branch's own bindings stay
/// apart: each value leaving the branch takes the ones it reads with it ([`close_over`]),
/// or, where two of them read one, the branch's values leave together in one tuple
/// ([`merge_as_tuple`](Self::merge_as_tuple)). See `src/ccl/design/mutability.md`,
/// "Loop-body bindings".
///
/// Every write and feed records the path it is reached on, and the decision commits on
/// their disjunction ([`body`](Self::body)). A branch records its paths relative to
/// itself and puts each under its own first-match predicate as it is left
/// ([`walk_case`](Self::walk_case)).
pub(crate) struct WriterWalk<'a> {
    // Each projected root collects one gated edit per source write. These
    // branch-local values leave the writer in the decision, never as replies.
    /// Each projected root's edit slot, the feed its assignments ride, with the root's value
    /// type. An inner loop's walk takes the enclosing walk's slots, so an assignment in the
    /// loop rides the same slot as one on the block's spine.
    edit_slots: EditSlots,
    /// Point reads that still use only lookups after lowering the block.
    point_reads: Vec<Label>,
    /// A later statement also reads the value produced by these assignments.
    read_back: HashSet<Name>,
    /// The projected roots the writer may deliver as a shared root: the block does not write
    /// one whole, nor read back one whose entries are collections ([`Self::transaction`]).
    shareable: HashSet<Name>,
    /// What each name the walk resolves holds where it stands.
    env: HashMap<Name, Expr>,
    /// The variables written on some paths that the block does not read, so no snapshot stands
    /// in for them on the others (`transact_phase::txn_keys`). Each holds its tap in `env`,
    /// `` `fired(𝑣) `` where a path wrote `𝑣` and `` `idle `` elsewhere, until a write on the
    /// spine gives it a value on every path. The tap is `` `fired `` exactly on the paths that
    /// write the variable, so the decision writes the tap as it stands ([`body`](Self::body)).
    held_as_taps: HashSet<Name>,
    /// Each write, in walk order: the variable written and the path it is written on,
    /// relative to the branch the walk is in.
    written: Vec<(Name, Expr)>,
    feeds: Vec<FeedSite>,
    /// Numbers each feed's tap field, uniquely across the writers one store holds.
    feed_counter: &'a mut usize,
    /// The variables a write may target, where the caller fixes them.
    allowed_writes: Option<&'a HashSet<Name>>,
    /// The variables the writer writes, in the write set's order, with their value types.
    writes: Vec<(Name, Type)>,
    /// The feeds the block declares ([`walk_channel`](Self::walk_channel)). A feed into one
    /// stays in its binding, so it does not commit.
    channels: HashSet<Name>,
    /// The occurrence that last named each mutable variable the walk binds a value of: its
    /// declaration or a write. The binder of a merged value copies it ([`bind_value`]).
    named_at: HashMap<Name, NodeId>,
    /// Each mutable variable's value type, which an inner loop's fold reads.
    declared: &'a Declared,
    observations: Observations,
    /// The projected roots the block reads back only by keyed lookups ([`keyed_read_back`]).
    /// Each such lookup resolves through the edits that precede it ([`Self::resolve_keyed`]),
    /// so the root holds no whole value inside the block.
    keyed: HashSet<Name>,
    /// For each root in [`Self::keyed`], the tap fields of its edits that precede the walk's
    /// position on its path, in walk order.
    overlay: HashMap<Name, Vec<Label>>,
    /// Each copy of a root in [`Self::keyed`] (`let 𝑐 = 𝑟`, the read segment's snapshot), with
    /// the root and the edits that preceded the copy.
    copies: HashMap<Name, (Name, Vec<Label>)>,
    /// The path and kind of each edit of a root in [`Self::keyed`], by its tap field. The path's
    /// operands are those the walk bound, which a lookup outside the edit's branch does not
    /// read: it reads them off the edit's tap ([`Self::overlay_lookup`]).
    edit_paths: HashMap<Label, (Vec<crate::ccl::place::Projection>, WriteKind)>,
    /// The binding of each lookup [`Self::resolve_keyed`] resolved where the walk stands, by the
    /// copy it reads and the edits before it, with its key. A later lookup of the same entry
    /// through the same copy reads the binding: a `match`'s arm reads its scrutinee where its
    /// guard tested it, and the arm's types state the guard's test of that one binding.
    resolved: std::cell::RefCell<ResolvedLookups>,
}

/// The memo and, in order, the key of each binding it holds, so a branch can drop its own.
type ResolvedLookups = (
    HashMap<(Name, Vec<Label>), Vec<(Expr, Name, Type)>>,
    Vec<(Name, Vec<Label>)>,
);

/// A lambda or cast evaluates the predicates of its domain. Result types can carry copies
/// of those predicates without evaluating them again.
fn evaluated_domains(e: &Expr, mut visit: impl FnMut(&Type)) {
    match &e.node {
        TypedExprNode::Lambda { params, .. } => {
            for param in params {
                visit(&param.ty);
            }
        }
        TypedExprNode::Cast { target, .. } => visit(target),
        _ => {}
    }
}

fn reads_value_of(name: &Name, e: &Expr) -> bool {
    let mut found = matches!(&e.node, TypedExprNode::Var(n) if n == name);
    evaluated_domains(e, |ty| {
        found |= crate::ccl::subst::type_free_vars(ty).contains(name)
    });
    found || e.any_child(|c| reads_value_of(name, c))
}

/// The projected roots in `candidates` whose every read in `block` is a keyed lookup
/// `(𝑟, 𝑘) ▷ lookup?` of the root or of a copy of it (`let 𝑐 = 𝑟`), outside any loop and any
/// lambda, aggregate or cast in the block. A read in a loop is discharged by the loop's fold, which
/// does not resolve lookups through the block's edits. A binding read under a lambda, an aggregate
/// or a cast is copied into its terms and not its types where the decision is assembled
/// (`copy_into_inner_writers`), so a resolved lookup bound there leaves the types stating a
/// binding the terms no longer read. A predicate in an evaluated domain needs the root's
/// value too ([`evaluated_domains`]).
fn keyed_read_back(block: &Expr, candidates: &HashSet<Name>) -> HashSet<Name> {
    // The writer records a copy and the edits that precede it only at a let it walks.
    // A let inside an operand, such as an inlined call in a write value, is not walked.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Position {
        Statement,
        Operand,
        Nested,
    }
    use Position::{Nested, Operand, Statement};
    fn visit(
        e: &Expr,
        tracked: &mut HashMap<Name, Name>,
        refused: &mut HashSet<Name>,
        position: Position,
    ) {
        let operand = if position == Nested { Nested } else { Operand };
        if !tracked.is_empty() {
            evaluated_domains(e, |ty| {
                for name in crate::ccl::subst::type_free_vars(ty) {
                    if let Some(root) = tracked.get(&name) {
                        refused.insert(root.clone());
                    }
                }
            });
        }
        match &e.node {
            TypedExprNode::Apply { argument, function }
                if matches!(
                    function.node,
                    TypedExprNode::Builtin(Builtin::LookupChecked)
                ) =>
            {
                if let TypedExprNode::Tuple(pair) = &argument.node
                    && let [collection, key] = pair.as_slice()
                    && let TypedExprNode::Var(name) = &collection.node
                    && let Some(root) = tracked.get(name)
                {
                    if position == Nested {
                        refused.insert(root.clone());
                    }
                    visit(key, tracked, refused, operand);
                    return;
                }
            }
            TypedExprNode::Var(name) => {
                if let Some(root) = tracked.get(name) {
                    refused.insert(root.clone());
                }
                return;
            }
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                if let TypedExprNode::Var(name) = &bound_expr.node
                    && let Some(root) = tracked.get(name).cloned()
                {
                    if position != Statement {
                        refused.insert(root.clone());
                    }
                    tracked.insert(binding.name.clone(), root);
                } else {
                    visit(bound_expr, tracked, refused, operand);
                }
                visit(body, tracked, refused, position);
                return;
            }
            TypedExprNode::MutDecl { init, body, .. } => {
                visit(init, tracked, refused, operand);
                visit(body, tracked, refused, position);
                return;
            }
            TypedExprNode::For { iter, body, .. } => {
                visit(iter, tracked, refused, operand);
                visit(body, tracked, refused, Nested);
                return;
            }
            TypedExprNode::ExprStmt { expr, body } => {
                let effect = if crate::ccl::ccl_utils::loop_parts(expr).is_some()
                    || matches!(expr.node, TypedExprNode::Compose(_))
                {
                    Nested
                } else {
                    position
                };
                visit(expr, tracked, refused, effect);
                visit(body, tracked, refused, position);
                return;
            }
            TypedExprNode::Case {
                scrutinee,
                branches,
                ..
            } if position == Statement => {
                if let Some(scrutinee) = scrutinee {
                    visit(scrutinee, tracked, refused, Operand);
                }
                for branch in branches {
                    visit(&branch.guard, tracked, refused, Operand);
                    visit(&branch.body, tracked, refused, Statement);
                }
                return;
            }
            _ if has_own_domain(e) => {
                e.walk_children(&mut |c| visit(c, tracked, refused, Nested));
                return;
            }
            _ => {}
        }
        e.walk_children(&mut |c| visit(c, tracked, refused, operand));
    }
    let mut tracked: HashMap<Name, Name> = candidates
        .iter()
        .map(|root| (root.clone(), root.clone()))
        .collect();
    let mut refused = HashSet::new();
    visit(block, &mut tracked, &mut refused, Statement);
    candidates
        .iter()
        .filter(|root| !refused.contains(*root))
        .cloned()
        .collect()
}

/// The variables a transaction's block writes only by projected assignments, which the
/// decision carries as edits rather than as a whole value, and those of them a loop in the
/// block assigns.
///
/// A loop's assignment is an edit as a spine one is: the loop's history carries one per
/// position, in position order ([`fold_with_edit_slots`]). A variable a loop writes whole, or
/// reads in a loop that writes it, is not a projected root. The loop folds it as an
/// accumulator, and the decision writes its final value whole.
///
/// The third set holds the variables the block writes whole, outside a loop or by a loop that
/// reads them.
fn projected_roots(block: &Expr) -> (HashSet<Name>, HashSet<Name>, HashSet<Name>) {
    fn visit(
        expr: &Expr,
        roots: &mut HashSet<Name>,
        looped: &mut HashSet<Name>,
        whole: &mut HashSet<Name>,
    ) {
        match &expr.node {
            TypedExprNode::MutWrite { place, .. } if !place.is_whole() => {
                roots.insert(place.binding_name().clone());
            }
            TypedExprNode::MutWrite { place, .. } => {
                whole.insert(place.binding_name().clone());
            }
            TypedExprNode::For { body, .. } => {
                let mut written = HashSet::new();
                collect_write_targets(body, &mut written);
                for name in written {
                    if reads_value_of(&name, body) {
                        whole.insert(name.clone());
                    }
                    looped.insert(name);
                }
            }
            _ => {}
        }
        expr.walk_children(|c| visit(c, roots, looped, whole));
    }
    let mut roots = HashSet::new();
    let mut looped = HashSet::new();
    let mut whole = HashSet::new();
    visit(block, &mut roots, &mut looped, &mut whole);
    roots.retain(|r| !(looped.contains(r) && whole.contains(r)));
    looped.retain(|r| roots.contains(r));
    (roots, looped, whole)
}

/// Close a loop slot over its positions before it leaves the writer. Both a boxed source
/// and a domain projected from a box state the kind of the slot's witness.
fn box_over_source(view: &mut FeedValue, iter: &Expr) {
    let source = source_fun(&iter.ty);
    let source = source.peel_refinements();
    let Some(domain) = source.domain() else {
        return;
    };
    let row = view
        .row
        .read_view()
        .codomain()
        .expect("a loop slot is a collection");
    let row = without_value_refinements_reading_names(&row);
    let target = if let Type::WitnessProjection(p) = domain.peel_refinements()
        && let Some(witness) = p.witness()
    {
        Type::sum_over(witness.type_kind(), crate::ccl::FunBinder::None, row)
    } else if source.sum().is_some() {
        let Type::Fun {
            binder,
            fun_kind,
            domain,
            capabilities,
            ..
        } = source.clone()
        else {
            unreachable!("a sum is a data function")
        };
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain: Box::new(row),
            capabilities,
        }
    } else {
        return;
    };
    view_at(&mut view.value, target.clone());
    view.row = target;
}

/// The variables a statement of `block` reads after a statement before it writes them, in
/// walk order. A projected write to one also gives it a value inside the block. A write in
/// one branch of a `Case` precedes the statements after the `Case` and none in another
/// branch.
pub(crate) fn read_back(block: &Expr) -> HashSet<Name> {
    fn visit(e: &Expr, written: &mut HashSet<Name>, roots: &mut HashSet<Name>) {
        if !written.is_empty() {
            evaluated_domains(e, |ty| {
                roots.extend(
                    crate::ccl::subst::type_free_vars(ty)
                        .into_iter()
                        .filter(|n| written.contains(n)),
                );
            });
        }
        if let TypedExprNode::Var(name) = &e.node
            && written.contains(name)
        {
            roots.insert(name.clone());
        }
        if let TypedExprNode::Case {
            scrutinee,
            branches,
            ..
        } = &e.node
        {
            if let Some(scrutinee) = scrutinee {
                visit(scrutinee, written, roots);
            }
            let before = written.clone();
            for branch in branches {
                let mut in_branch = before.clone();
                visit(&branch.guard, &mut in_branch, roots);
                visit(&branch.body, &mut in_branch, roots);
                written.extend(in_branch);
            }
            return;
        }
        e.walk_children(&mut |c| visit(c, written, roots));
        if let TypedExprNode::MutWrite { place, .. } = &e.node {
            written.insert(place.binding_name().clone());
        }
    }
    let mut roots = HashSet::new();
    visit(block, &mut HashSet::new(), &mut roots);
    roots
}

/// The projected roots a loop in a transaction's `block` assigns, whose assignments in the loop
/// the decision carries as edits ([`projected_roots`]). A root read after a loop assigns it is
/// not one: the loop's edits leave no value inside the block, so the loop folds it as an
/// accumulator and the decision writes it whole. Entry-access planning reads this to leave a
/// loop's entry assignments out of the observed entries (`transact_phase::entry_accesses`).
pub(crate) fn loop_edit_roots(block: &Expr) -> HashSet<Name> {
    let (_, looped, _) = projected_roots(block);
    let back = read_back(block);
    looped.into_iter().filter(|r| !back.contains(r)).collect()
}

/// The loop-edited roots of a transaction's `block` ([`loop_edit_roots`]) that the block only
/// assigns: it reads none of them, and every assignment replaces or removes one entry. Such an
/// assignment reads nothing of the map, so the writer takes no snapshot of it
/// (`transact_phase::txn_keys`) and the store applies its edits to the map as it stands at the
/// commit.
pub(crate) fn entry_assigned_roots(block: &Expr) -> HashSet<Name> {
    fn whole_entry_writes(expr: &Expr, name: &Name) -> bool {
        let own = match &expr.node {
            TypedExprNode::MutWrite { place, .. } if place.binding_name() == name => {
                matches!(
                    place.path.as_slice(),
                    [crate::ccl::place::Projection::Index(_)]
                )
            }
            _ => true,
        };
        own && !expr.any_child(|c| !whole_entry_writes(c, name))
    }
    loop_edit_roots(block)
        .into_iter()
        .filter(|root| !reads_value_of(root, block) && whole_entry_writes(block, root))
        .collect()
}

/// Every variable a `MutWrite` in `expr` names.
fn collect_write_targets(expr: &Expr, out: &mut HashSet<Name>) {
    if let TypedExprNode::MutWrite { place, .. } = &expr.node {
        out.insert(place.binding_name().clone());
    }
    expr.walk_children(|c| collect_write_targets(c, out));
}

fn edit_record(entries: Vec<(Label, Expr)>) -> Expr {
    let ty = Type::record(
        entries
            .iter()
            .map(|(key, value)| (key.clone(), value.ty.clone()))
            .collect(),
    );
    Expr::new(TypedExprNode::Record(RecordEntry::minted(entries))).with_ty(ty)
}

/// A typed edit contains the concrete operands of one assignment. Its leaf is `(replace: v)`
/// for a [`WriteKind::Replace`], including when a map entry is newly inserted, and
/// `(remove: unit)` for a [`WriteKind::Remove`], whose path ends in the removed entry's index.
/// `Change::from_write` decodes both.
fn edit_path(path: &[crate::ccl::place::Projection], value: Expr, kind: WriteKind) -> Expr {
    use crate::ccl::place::Projection;
    let leaf = match kind {
        WriteKind::Replace => "replace",
        WriteKind::Remove => "remove",
    };
    let mut edit = edit_record(vec![(Label::fixed(leaf), value)]);
    for step in path.iter().rev() {
        edit = match step {
            Projection::Field { key, .. } => {
                let field = match key {
                    ProjKey::Field(label) => label.clone(),
                    ProjKey::Index(i) => Label::new(format!("_{i}")),
                };
                edit_record(vec![(
                    Label::fixed("field"),
                    edit_record(vec![(field, edit)]),
                )])
            }
            Projection::Index(index) => edit_record(vec![
                (Label::fixed("index"), index.as_ref().duplicate()),
                (Label::fixed("edit"), edit),
            ]),
        };
    }
    edit
}

/// The operands of the edit `edit`, a record [`edit_path`] built for `path` and `kind`, read
/// off the record: the index of the entry it edits, the rest of the path with each index read
/// off the record, and the value it writes (`unit` for a removal).
fn edit_operands(
    edit: Expr,
    path: &[crate::ccl::place::Projection],
    kind: WriteKind,
) -> (Expr, Vec<crate::ccl::place::Projection>, Expr) {
    use crate::ccl::place::{Projection, select_field};
    let field = |e: Expr, label: &'static str| select_field(e, ProjKey::Field(Label::fixed(label)));
    let mut cursor = edit;
    let mut steps = Vec::with_capacity(path.len());
    for step in path {
        match step {
            Projection::Index(_) => {
                steps.push(Projection::Index(Box::new(field(
                    cursor.duplicate(),
                    "index",
                ))));
                cursor = field(cursor, "edit");
            }
            Projection::Field { key, .. } => {
                let label = match key {
                    ProjKey::Field(label) => label.clone(),
                    ProjKey::Index(i) => Label::new(format!("_{i}")),
                };
                cursor = select_field(field(cursor, "field"), ProjKey::Field(label));
                steps.push(Projection::Field {
                    key: key.clone(),
                    occurrence: Occurrence::mint(),
                });
            }
        }
    }
    let leaf = match kind {
        WriteKind::Replace => field(cursor, "replace"),
        WriteKind::Remove => unit_expr(),
    };
    // Each operand is a copy of the edit's record, which may bind names of its own: a written
    // collection built by a comprehension, say.
    let fresh = |mut e: Expr| {
        crate::ccl::scope::freshen_bound_names(&mut e, crate::ccl::Ids::Fresh);
        e
    };
    let leaf = fresh(leaf);
    let mut steps = steps.into_iter().map(|step| match step {
        Projection::Index(index) => Projection::Index(Box::new(fresh(*index))),
        field => field,
    });
    let Some(Projection::Index(index)) = steps.next() else {
        unreachable!("an edit of a looked-up root starts at an entry")
    };
    (*index, steps.collect(), leaf)
}

/// `Case[guard → then; true → otherwise]` at `ty`.
fn guard_case(guard: Expr, then: Expr, otherwise: Expr, ty: Type) -> Expr {
    Expr::new(TypedExprNode::Case {
        scrutinee: None,
        branches: vec![
            Branch {
                pattern: None,
                guard,
                body: then,
            },
            Branch {
                pattern: None,
                guard: bool_lit(true),
                body: otherwise,
            },
        ],
        refuted: Default::default(),
    })
    .with_ty(ty)
}

impl<'a> WriterWalk<'a> {
    pub(crate) fn transaction(
        &mut self,
        block: Expr,
        kept: &mut Vec<Kept>,
        point_reads: Vec<Label>,
    ) -> Vec<Label> {
        self.point_reads = point_reads;
        // A read after a write needs its applied value inside the block.
        // The proposal still carries only the assignments that fired.
        let (roots, looped, whole) = projected_roots(&block);
        self.read_back = read_back(&block);
        // A root read back only by keyed lookups resolves each through the edits before it,
        // so it needs no value inside the block: it is delivered as a root with no read back.
        let candidates = self
            .read_back
            .iter()
            .filter(|r| roots.contains(*r) && !looped.contains(*r) && !whole.contains(*r))
            .filter(|r| self.collection_entries(r))
            .cloned()
            .collect();
        self.keyed = keyed_read_back(&block, &candidates);
        self.read_back.retain(|r| !self.keyed.contains(r));
        for root in &self.keyed {
            self.overlay.insert(root.clone(), Vec::new());
        }
        let loop_edits = loop_edit_roots(&block);
        for root in self
            .writes
            .iter()
            .map(|(name, _)| name)
            .filter(|name| roots.contains(*name))
            .filter(|name| !looped.contains(*name) || loop_edits.contains(*name))
            .cloned()
            .collect::<Vec<_>>()
        {
            // A projected root read after its write has its value built from the snapshot in
            // the decision. A shared root supplies the snapshot as a level, which the edits
            // apply to unless an entry is a collection (`unwrap_or_on_an_entry_of_a_map_of_maps`).
            // A root written whole has the whole value beside the built one, and a `Union` of a
            // level with a value fails, so it is not shared.
            let read_back = self.read_back.contains(&root);
            if read_back || whole.contains(&root) {
                self.point_reads.retain(|label| *label != root.field_key());
            }
            let collection_entries = self.collection_entries(&root);
            if !whole.contains(&root) && !(read_back && collection_entries) {
                self.shareable.insert(root.clone());
            }
            let ty = self.written_ty(&root);
            self.edit_slots.insert(root, (Name::fresh("__edit"), ty));
        }
        self.walk(block, kept);
        std::mem::take(&mut self.point_reads)
    }

    /// Whether the entries of `root`, a variable the writer writes, are collections.
    fn collection_entries(&self, root: &Name) -> bool {
        self.writes
            .iter()
            .find(|(name, _)| name == root)
            .is_some_and(|(_, declared)| {
                declared
                    .read_value_type()
                    .peel_refinements()
                    .codomain()
                    .is_some_and(|entry| entry.peel_refinements().codomain().is_some())
            })
    }

    /// Binds the operands of one guarded edit without reading the whole root.
    fn feed_edit(
        &mut self,
        slot: Name,
        mut place: Place,
        mut value: Expr,
        kind: WriteKind,
        site: StmtSite,
        kept: &mut Vec<Kept>,
    ) -> (Place, Expr) {
        let name = place.binding_name().clone();
        let mut bind = |operand: &mut Expr| {
            let mut reads = Vec::new();
            name_projection_operand(operand, &mut reads);
            for (binder, init) in reads {
                let v = Subst::discharge_env_in_place(init, &self.env, crate::ccl::Ids::Fresh);
                kept.push(Kept::Let(None, binder, v));
            }
            let v = Subst::discharge_env_in_place(
                std::mem::take(operand),
                &self.env,
                crate::ccl::Ids::Fresh,
            );
            *operand = bind_value(kept, &name, Occurrence::mint(), v);
        };
        for index in place.indices_mut() {
            bind(index);
        }
        bind(&mut value);

        // Product selection accepts several spellings of a tuple position.
        // Canonicalize only on tuples. A record named "_00" keeps its label.
        let mut ty = self.written_ty(&name);
        let depth = place.path.len();
        for (i, step) in place.path.iter_mut().enumerate() {
            use crate::ccl::place::Projection;
            let base = ty.read_value_type().peel_refinements();
            match step {
                Projection::Field { key, .. } => {
                    let (position, child) = base
                        .product_field(key)
                        .expect("a typed transaction path selects an existing field");
                    if matches!(base, Type::Tuple(_)) {
                        *key = ProjKey::Index(position);
                    }
                    ty = child.clone();
                }
                Projection::Index(index) => {
                    // The edit names the entry by a value of the map's key type. An index of a
                    // narrower type, a key of another collection a loop runs over, types its
                    // edit by a witness the writer's history does not bind.
                    if let Some(key) = entry_accesses::map_key_type(base)
                        && index.ty != key
                    {
                        index.ty = key;
                    }
                    if i + 1 < depth {
                        ty = base
                            .codomain()
                            .expect("a nonterminal entry has a known codomain");
                    }
                }
            }
        }
        let edit = edit_path(&place.path, value.duplicate(), kind);
        let row = edit.ty.clone();
        self.feed(slot, FeedValue::new(edit, row), site, 0, None);
        (place, value)
    }

    pub(crate) fn new(
        env: HashMap<Name, Expr>,
        feed_counter: &'a mut usize,
        allowed_writes: Option<&'a HashSet<Name>>,
        writes: Vec<(Name, Type)>,
        declared: &'a Declared,
    ) -> Self {
        WriterWalk {
            edit_slots: HashMap::new(),
            point_reads: Vec::new(),
            read_back: HashSet::new(),
            shareable: HashSet::new(),
            env,
            held_as_taps: HashSet::new(),
            written: Vec::new(),
            feeds: Vec::new(),
            feed_counter,
            allowed_writes,
            writes,
            channels: HashSet::new(),
            named_at: HashMap::new(),
            declared,
            observations: Observations::default(),
            keyed: HashSet::new(),
            overlay: HashMap::new(),
            copies: HashMap::new(),
            edit_paths: HashMap::new(),
            resolved: Default::default(),
        }
    }

    /// `place` with each lookup in its index operands resolved ([`Self::resolve_keyed`]).
    fn resolve_keyed_in_place(
        &self,
        mut place: Place,
        env: &HashMap<Name, Expr>,
        kept: &mut Vec<Kept>,
    ) -> Place {
        for index in place.indices_mut() {
            *index = self.resolve_keyed(std::mem::take(index), env, kept);
        }
        place
    }

    /// `term` with each keyed lookup of a root in [`Self::keyed`] resolved through the edits
    /// that precede it ([`Self::overlay_lookup`]). A lookup of a copy of the root resolves
    /// through the edits that preceded the copy. The result reads the root's snapshot only at
    /// the looked-up key. See `src/ccl/design/mutability.md`, "A keyed read after an edit".
    ///
    /// A resolved lookup whose key reads no name `term` binds is bound in `kept`, resolved in
    /// `env`, and `term` reads the binding. Every copy of `term` then reads one binding: a guard
    /// that tests a tag stays in place, and each later branch's predicate copies it.
    fn resolve_keyed(
        &self,
        mut term: Expr,
        env: &HashMap<Name, Expr>,
        kept: &mut Vec<Kept>,
    ) -> Expr {
        if self.keyed.is_empty() {
            return term;
        }
        let overlaid = self.overlaid();
        if !overlaid.is_empty() {
            crate::ccl::subst::forget_reads_in_types(&mut term, &overlaid);
        }
        let mut bound = HashSet::new();
        names_scoped_by(&term, &mut bound);
        let mut hoisted = Vec::new();
        let term = self.resolve_keyed_under(term, &bound, &mut hoisted);
        for (name, lookup) in hoisted {
            let lookup = Subst::discharge_env_in_place(lookup, env, crate::ccl::Ids::Fresh);
            kept.push(Kept::Let(None, binding(name, lookup.ty.clone()), lookup));
        }
        term
    }

    /// The keyed roots and copies of them that some edit precedes: names whose value inside the
    /// block is not the snapshot they are discharged to. A refinement reading one would state a
    /// fact of the snapshot about the edited value, so the walk drops it
    /// (`subst::forget_reads_in_types`), as a discharge drops a refinement stating a term a type may not
    /// state.
    fn overlaid(&self) -> HashSet<Name> {
        self.overlay
            .iter()
            .filter(|(_, edits)| !edits.is_empty())
            .map(|(root, _)| root.clone())
            .chain(
                self.copies
                    .iter()
                    .filter(|(_, (_, edits))| !edits.is_empty())
                    .map(|(copy, _)| copy.clone()),
            )
            .collect()
    }

    fn resolve_keyed_under(
        &self,
        mut term: Expr,
        bound: &HashSet<Name>,
        hoisted: &mut Vec<(Name, Expr)>,
    ) -> Expr {
        term.walk_children_mut(|c| {
            *c = self.resolve_keyed_under(std::mem::take(c), bound, hoisted);
        });
        let TypedExprNode::Apply { argument, function } = &term.node else {
            return term;
        };
        if !matches!(
            function.node,
            TypedExprNode::Builtin(Builtin::LookupChecked)
        ) {
            return term;
        }
        let TypedExprNode::Tuple(pair) = &argument.node else {
            return term;
        };
        let [collection, key] = pair.as_slice() else {
            return term;
        };
        let TypedExprNode::Var(read) = &collection.node else {
            return term;
        };
        let edits = if self.keyed.contains(read) {
            self.overlay[read].clone()
        } else if let Some((_, edits)) = self.copies.get(read) {
            edits.clone()
        } else {
            return term;
        };
        if edits.is_empty() {
            return term;
        }
        let local = crate::ccl::ccl_utils::free_names(key)
            .iter()
            .any(|name| bound.contains(name));
        let memo_key = (read.clone(), edits.clone());
        if !local
            && let Some((name, ty)) = self.resolved.borrow().0.get(&memo_key).and_then(|bound| {
                bound
                    .iter()
                    .find(|(k, _, _)| k == key)
                    .map(|(_, name, ty)| (name.clone(), ty.clone()))
            })
        {
            return tvar(&name, ty);
        }
        let key = key.duplicate();
        let resolved = self.overlay_lookup(term, &edits);
        if local {
            return resolved;
        }
        let name = Name::fresh("__lookup");
        let ty = resolved.ty.clone();
        {
            let (memo, log) = &mut *self.resolved.borrow_mut();
            memo.entry(memo_key.clone())
                .or_default()
                .push((key, name.clone(), ty.clone()));
            log.push(memo_key);
        }
        hoisted.push((name.clone(), resolved));
        tvar(&name, ty)
    }

    /// The lookup `(𝑐, 𝑥) ▷ lookup?` of a copy `𝑐` of a root after its edits `edits`, resolved
    /// through them, last first:
    ///
    /// ```text
    /// let 𝑝₀ = (𝑐, 𝑥) ▷ lookup?
    /// in let 𝑝₁ = Case[{𝑓₁ → 𝑒₁.index == 𝑥; true → false} → 𝑎₁(𝑝₀); true → 𝑝₀]
    /// in …
    /// ```
    ///
    /// `𝑓ᵢ` is the path edit `𝑖` fires on and `𝑒ᵢ` its edit record, both as its tap holds them
    /// where the walk stands. `𝑎ᵢ` applies the edit to the entry: `some(𝑣)` for a replacement,
    /// `none` for a removal, and `some` of the entry with the rest of the edit's path updated
    /// for an edit into the entry. The guard reads the edit's index only where the edit fires,
    /// and `𝑎ᵢ` reads the entry only where the edit hits it.
    fn overlay_lookup(&self, mut lookup: Expr, edits: &[Label]) -> Expr {
        let option = self
            .declared
            .option()
            .expect("a block that looks up a map entry links `std`'s `Option`");
        let answer = lookup.ty.peel_refinements().clone();
        lookup.ty = answer.clone();
        let mut bindings: Vec<(TypedBinding, Expr)> = Vec::new();
        let (key, entry_ty) = {
            let TypedExprNode::Apply { argument, .. } = &mut lookup.node else {
                unreachable!("a lookup is an application")
            };
            let TypedExprNode::Tuple(pair) = &mut argument.node else {
                unreachable!("a lookup's argument is a pair")
            };
            let entry_ty = pair[0]
                .ty
                .read_value_type()
                .peel_refinements()
                .codomain()
                .expect("a looked-up map has an entry type");
            let key = &mut pair[1];
            if !crate::ccl::anf::is_atomic_term(key) {
                let name = Name::fresh("__lookup_key");
                let ty = key.ty.clone();
                let bound = std::mem::replace(key, tvar(&name, ty.clone()));
                bindings.push((binding(name, ty), bound));
            }
            (key.duplicate(), entry_ty)
        };
        let some_tag = crate::ccl::FieldKey::Name(option.tag(crate::ccl::V_SOME.name()));
        let none_tag = crate::ccl::FieldKey::Name(option.tag(crate::ccl::V_NONE.name()));
        let some = |v: Expr| {
            let wrap = Expr::builtin(Builtin::VariantWrap(some_tag.clone()))
                .with_ty(Type::fun(entry_ty.clone(), answer.clone()));
            Expr::apply(v, wrap).with_ty(answer.clone())
        };
        let none = || {
            let wrap = Expr::builtin(Builtin::VariantWrap(none_tag.clone()))
                .with_ty(Type::fun(Type::Base(BaseType::Unit), answer.clone()));
            Expr::apply(unit_expr(), wrap).with_ty(answer.clone())
        };
        let mut current = lookup;
        for label in edits {
            let site = self
                .feeds
                .iter()
                .find(|f| f.field == *label)
                .expect("an edit before a lookup is fed");
            let (path, kind) = &self.edit_paths[label];
            let (index, rest, leaf) = edit_operands(site.value.value.duplicate(), path, *kind);
            let prev = Name::fresh("__entry");
            bindings.push((binding(prev.clone(), answer.clone()), current));
            let prev_read = || tvar(&prev, answer.clone());
            let equal = Expr::binop(
                index,
                crate::ccl::BinOpKind::Compare(crate::ccl::CompareKind::Equals),
                key.duplicate(),
            )
            .with_ty(Type::Base(BaseType::Bool));
            let hit = if is_true_lit(&site.fire) {
                equal
            } else {
                let mut fire = site.fire.duplicate();
                crate::ccl::scope::freshen_bound_names(&mut fire, crate::ccl::Ids::Fresh);
                guard_case(fire, equal, bool_lit(false), Type::Base(BaseType::Bool))
            };
            let applied = match (rest.is_empty(), kind) {
                (true, WriteKind::Replace) => some(leaf),
                (true, WriteKind::Remove) => none(),
                (false, _) => {
                    let project = Expr::builtin(Builtin::VariantProject(some_tag.clone()))
                        .with_ty(Type::fun(answer.clone(), entry_ty.clone()));
                    let entry = Expr::apply(prev_read(), project).with_ty(entry_ty.clone());
                    some(update_at_path(
                        entry,
                        rest.into_iter(),
                        leaf,
                        Some(option),
                        *kind,
                    ))
                }
            };
            current = guard_case(hit, applied, prev_read(), answer.clone());
        }
        for (b, bound) in bindings.into_iter().rev() {
            let ty = current.ty.clone();
            current = Expr::let_in(b, bound, current).with_ty(ty);
        }
        current
    }

    /// Feed the observations `plan` leaves to the walk.
    pub(crate) fn observe_entries(&mut self, plan: &EntryPlan) {
        self.observations.lookups = plan.lookups.clone();
        self.observations.slots = plan.slots();
    }

    /// Feed the observation of each planned lookup that evaluating `term` evaluates, where the
    /// walk stands ([`entry_accesses::evaluated_occurrences`]). The decision evaluates an
    /// observation wherever the walk stands, so a lookup `term` evaluates on some paths only, or
    /// one whose key reads a binding inside `term`, is not fed, and its slot misses it.
    ///
    /// Returns the slot and the key term of each observation it fed.
    fn observe_lookups(&mut self, term: &Expr, site: StmtSite) -> Vec<(Name, Expr)> {
        let mut observed = Vec::new();
        if self.observations.lookups.is_empty() {
            return observed;
        }
        let mut contains = false;
        entry_accesses::visit_all(term, &mut |t| {
            contains |= self.observations.lookups.contains_key(&t.node_id());
        });
        if !contains {
            return observed;
        }
        let found: Vec<(NodeId, Option<Expr>)> =
            entry_accesses::evaluated_occurrences(term, &|id| {
                self.observations.lookups.contains_key(&id)
            })
            .into_iter()
            .map(|(key, closed)| (key.node_id(), closed.then(|| key.duplicate())))
            .collect();
        for (id, key) in found {
            let Some(observer) = self.observations.lookups.remove(&id) else {
                continue;
            };
            match key {
                Some(key) => {
                    observed.push((observer.slot.clone(), key.duplicate()));
                    let key = Subst::discharge_env_in_place(key, &self.env, crate::ccl::Ids::Fresh);
                    self.feed_observation(&observer, key, site);
                }
                None => {
                    self.observations.missed.insert(observer.slot.clone());
                }
            }
        }
        observed
    }

    /// A let whose value is demanded on every path below it supplies a safe key here, even
    /// when only some paths use its lookup. Observe each map once for all free occurrences of
    /// this immutable name in the body. Edits can change the lookup's result but validation
    /// always compares the entry at the original snapshot.
    fn observe_bound_key(&mut self, name: &Name, body: &Expr, site: StmtSite) {
        let mut seen = HashSet::new();
        for key in entry_accesses::uses_of_key(body, name) {
            if let Some(observer) = self.observations.lookups.remove(&key.node_id())
                && seen.insert(observer.slot.clone())
            {
                let key = Subst::discharge_env_in_place(
                    key.duplicate(),
                    &self.env,
                    crate::ccl::Ids::Fresh,
                );
                self.feed_observation(&observer, key, site);
            }
        }
    }

    /// Drop the planned lookups in `later`, a guard of a statement `Case` after its first,
    /// whose slot and key term are those of an observation `first` fed. The guards are
    /// evaluated in one environment, so the same key term names the same entry, which the
    /// first guard's observation already covers: the guards of a `match` each test the
    /// scrutinee's tag.
    fn drop_lookups_observed(&mut self, later: &Expr, first: &[(Name, Expr)]) {
        entry_accesses::visit_all(later, &mut |t| {
            let covered = self
                .observations
                .lookups
                .get(&t.node_id())
                .is_some_and(|observer| {
                    first
                        .iter()
                        .any(|(slot, key)| *slot == observer.slot && key == t)
                });
            if covered {
                self.observations.lookups.remove(&t.node_id());
            }
        });
    }

    /// Drop the planned lookups `dead` holds, a term whose value the decision never reads, from
    /// those the walk must reach.
    fn drop_lookups_in(&mut self, dead: &Expr) {
        entry_accesses::visit_all(dead, &mut |t| {
            self.observations.lookups.remove(&t.node_id());
        });
    }

    /// Feed the observation of `key` into `observer`'s slot where the walk stands.
    fn feed_observation(&mut self, observer: &Observer, key: Expr, site: StmtSite) {
        let observation = observer.observation(key);
        let row = observation.ty.clone();
        self.feed(
            observer.slot.clone(),
            FeedValue::new(observation, row),
            site,
            0,
            None,
        );
    }

    /// Walk `block`, a chain of statements, keeping its bindings in `kept`.
    pub(crate) fn walk(&mut self, block: Expr, kept: &mut Vec<Kept>) {
        let end = self.walk_chain(block, kept);
        assert_statement_end(&end);
    }

    /// Walk `block` and return the value it ends in, where the walk stands: `unit` for a
    /// chain of statements, the branch's value for a branch of a writing `if` that binds
    /// one.
    fn walk_chain(&mut self, block: Expr, kept: &mut Vec<Kept>) -> Expr {
        let stmt_id = block.node_id();
        match block.node {
            TypedExprNode::Lit(Lit::Unit) => unit_expr(),
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } if matches!(bound_expr.node, TypedExprNode::Defer) => {
                self.walk_channel(stmt_id, binding, *bound_expr, *body, kept)
            }
            // An opaque binding is inlined. It is the read segment's snapshot — the
            // binding A-normalization hoisted and `mut_read` sealed, one per segment
            // (`crate::ccl::mut_read`, "A read A-normalization already named") — and a
            // refined mutable variable's contribution predicate names its binder:
            // `{Int | __elem == __anf + 1}` on the value the next segment writes.
            // Keeping the binder leaves that predicate pointing at a `let` the
            // point-free rebuild turns into a function of the writer parameter, whose
            // codomain then references an enclosing function with no binder to open at
            // (`subst::open_codomain`).
            //
            // A binding of an `if` whose branches write (`t = if 𝑐: x += 1; 𝑣 else: 𝑤`) is
            // walked as a statement `if`, and the value it binds merges as a variable's
            // does: `Case[𝑔ᵢ → 𝑣ᵢ]` over the branches' values ([`Self::walk_value_case`]).
            TypedExprNode::Let {
                mut binding,
                bound_expr,
                body,
            } => {
                // The rest of the chain decides whether the block evaluates the binding. A
                // binding no term of the rest reads contributes nothing to the decision, so its
                // lookups need no observation: the checked read lowering binds beside a write
                // through an entry is read by the write's types alone.
                let mut demanded_key = None;
                if !self.observations.lookups.is_empty() {
                    if crate::ccl::ccl_utils::count_free_in_value(&binding.name, &body) == 0 {
                        self.drop_lookups_in(&bound_expr);
                    } else if entry_accesses::demanded(&body).contains(&binding.name) {
                        self.observe_lookups(&bound_expr, StmtSite::new(stmt_id, stmt_id));
                        demanded_key = Some(binding.name.clone());
                    }
                }
                if let TypedExprNode::Var(read) = &bound_expr.node {
                    let copied = if self.keyed.contains(read) {
                        Some((read.clone(), self.overlay[read].clone()))
                    } else {
                        self.copies.get(read).cloned()
                    };
                    if let Some(copied) = copied {
                        self.copies.insert(binding.name.clone(), copied);
                    }
                }
                let bound = if is_writing_case(&bound_expr) {
                    self.walk_value_case(*bound_expr, kept)
                } else {
                    let bound_expr = self.resolve_keyed(*bound_expr, &self.env, kept);
                    Subst::discharge_env_in_place(bound_expr, &self.env, crate::ccl::Ids::Fresh)
                };
                if !self.keyed.is_empty() {
                    let overlaid = self.overlaid();
                    if !overlaid.is_empty() {
                        crate::ccl::subst::forget_reads_in_binder(&mut binding, &overlaid);
                    }
                }
                if binding.transparency == BindingTransparency::Transparent
                    && keeps_under(&bound, kept)
                {
                    // The binder's type too: a filter reading a snapshot puts the
                    // snapshot's binder in the type of the collection it filters.
                    Subst::discharge_env_in_binder(&mut binding, &self.env);
                    kept.push(Kept::Let(Some(stmt_id), binding, bound));
                } else {
                    self.env.insert(binding.name, bound);
                }
                if let Some(name) = demanded_key
                    && !self.observations.lookups.is_empty()
                {
                    self.observe_bound_key(&name, &body, StmtSite::new(stmt_id, stmt_id));
                }
                self.walk_chain(*body, kept)
            }
            // A mutable variable the body introduces, scoped to it. Its writes belong to
            // whatever sequences them — an inner loop folds them into its own recurrence
            // — so it never reaches this writer's write set. Seeding the environment with
            // its initial value, bound as a write's value is, is the whole of the
            // introduction.
            TypedExprNode::MutDecl {
                binding: b,
                init,
                body,
                ..
            } => {
                let init = self.resolve_keyed(*init, &self.env, kept);
                let seed = Subst::discharge_env_in_place(init, &self.env, crate::ccl::Ids::Fresh);
                self.named_at.insert(b.name.clone(), b.occurrence.id());
                let seed = bind_value(kept, &b.name, b.occurrence, seed);
                self.env.insert(b.name, seed);
                self.walk_chain(*body, kept)
            }
            // A statement-position tag-`Case` (``match m: case `t(w): acc += e``),
            // rewritten into the guard-`Case` the arm below walks. Each arm binds its payload
            // once, and a value leaving the arm takes the binding with it as it takes any
            // other binding of the arm ([`close_over`]), so the payload's projection is
            // evaluated once per arm rather than once per read
            // ([`tag_case_to_guard_case`](crate::ccl::ccl_utils::tag_case_to_guard_case)).
            TypedExprNode::ExprStmt { expr: effect, body }
                if matches!(
                    &effect.node,
                    TypedExprNode::Case {
                        scrutinee: Some(_),
                        ..
                    }
                ) =>
            {
                let rewritten = Expr::expr_stmt(
                    crate::ccl::ccl_utils::tag_case_to_guard_case(*effect),
                    *body,
                );
                self.walk_chain(rewritten, kept)
            }
            TypedExprNode::ExprStmt { expr: effect, body } => {
                let effect = *effect;
                let effect_id = effect.node_id();
                let site = StmtSite::new(stmt_id, effect_id);
                let is_feed_loop = crate::ccl::ccl_utils::loop_parts(&effect).is_some()
                    || matches!(effect.node, TypedExprNode::Compose(_));
                // A statement that is an atom makes no write whatever its stated capabilities
                // claim: a clause (`causes only WriteCell(x)`) may name a write the body never
                // makes, and the atom the spliced body ends in is then a discarded value too.
                let discarded_value = effect.capabilities.set().causes.is_empty()
                    || crate::ccl::anf::is_atomic_term(&effect);
                match effect.node {
                    TypedExprNode::Case {
                        scrutinee: None,
                        branches,
                        ..
                    } => {
                        // The first guard is evaluated wherever the statement is reached.
                        if let Some((first, later)) = branches.split_first() {
                            let observed = self.observe_lookups(&first.guard, site);
                            for branch in later {
                                self.drop_lookups_observed(&branch.guard, &observed);
                            }
                        }
                        self.walk_case(branches, kept, None);
                        self.walk_chain(*body, kept)
                    }
                    TypedExprNode::MutWrite { place, value, kind } => {
                        self.observe_lookups(&value, site);
                        let name = place.binding_name();
                        // A block's writes target the variables its caller recorded, the
                        // only ones its write set holds: a write to any other name would
                        // be dropped from the decision.
                        debug_assert!(
                            self.allowed_writes
                                .is_none_or(|allowed| allowed.contains(name)),
                            "writer walk: a write to `{name}`, which the writer's write set \
                             does not hold, would be dropped from the decision"
                        );
                        let root = name.clone();
                        let place = self.resolve_keyed_in_place(place, &self.env, kept);
                        let value = Box::new(self.resolve_keyed(*value, &self.env, kept));
                        let (place, value) =
                            if let Some((slot, _)) = self.edit_slots.get(&root).cloned() {
                                let read_back = self.read_back.contains(&root);
                                let value = *value;
                                let operands = self.feed_edit(slot, place, value, kind, site, kept);
                                if self.keyed.contains(&root) {
                                    let field = self
                                        .feeds
                                        .last()
                                        .expect("feed_edit feeds the edit")
                                        .field
                                        .clone();
                                    let path =
                                        operands.0.path.iter().map(Duplicate::duplicate).collect();
                                    self.edit_paths.insert(field.clone(), (path, kind));
                                    self.overlay
                                        .get_mut(&root)
                                        .expect("a keyed root has an overlay")
                                        .push(field);
                                }
                                if !read_back {
                                    return self.walk_chain(*body, kept);
                                }
                                operands
                            } else {
                                (place, *value)
                            };
                        let (name, name_occurrence, value) = resolve_write(
                            place,
                            value,
                            self.declared.option(),
                            kind,
                            |name| placed_copy(&self.env[name]),
                            |expr| {
                                Subst::discharge_env_in_place(
                                    expr,
                                    &self.env,
                                    crate::ccl::Ids::Fresh,
                                )
                            },
                        );
                        self.named_at.insert(name.clone(), name_occurrence.id());
                        let value = bind_value(kept, &name, name_occurrence, value);
                        self.env.insert(name.clone(), value);
                        self.held_as_taps.remove(&name);
                        // A projected root's writes are its edits, each with its own tap, and
                        // the decision writes it from them alone ([`Self::body`]): a path for
                        // it would be a flag no term reads.
                        if !self.edit_slots.contains_key(&name) {
                            self.written.push((name, bool_lit(true)));
                        }
                        self.walk_chain(*body, kept)
                    }
                    TypedExprNode::Feed {
                        name_occurrence: _,
                        name,
                        value,
                        row,
                        site: fed_at,
                    } => {
                        self.observe_lookups(&value, site);
                        let value = self.resolve_keyed(*value, &self.env, kept);
                        let value = FeedValue::new(value, row).discharge_env(&self.env);
                        self.feed(name, value, site, 0, fed_at);
                        self.walk_chain(*body, kept)
                    }
                    // A bare `unit` statement is a no-op. This is the discarded terminal
                    // of a spliced borrowing writer body: inlining a `def f(…): …`
                    // whose body ends in a value-less statement leaves a `unit` before the
                    // call site's continuation.
                    TypedExprNode::Lit(Lit::Unit) => self.walk_chain(*body, kept),
                    // A nested statement sequence spliced as one effect, such as an
                    // inlined writer body headed by a feed. Sequencing is associative, so
                    // `(a; b); c` is walked as `a; (b; c)`.
                    TypedExprNode::ExprStmt {
                        expr: inner_e,
                        body: inner_b,
                    } => {
                        let spliced = Expr::expr_stmt(*inner_e, Expr::expr_stmt(*inner_b, *body));
                        self.walk_chain(spliced, kept)
                    }
                    // A binding heading what the arm above moved into effect position. It
                    // scopes over the continuation.
                    TypedExprNode::Let {
                        binding,
                        bound_expr,
                        body: rest,
                    } => {
                        let spliced =
                            Expr::let_in(binding, *bound_expr, Expr::expr_stmt(*rest, *body));
                        self.walk_chain(spliced, kept)
                    }
                    // An inner loop that writes no mutable variable outside it, which
                    // lowering builds as it builds a feed-only loop anywhere, indexed by its
                    // position before inference: `λ 𝑟 → (𝑟 ▷ 𝑠) ▷ (λ 𝑥 → body)`. It carries
                    // nothing, so there is no recurrence to fold. Each feed in it rides this
                    // decision as a tap: one collection per position of this level.
                    node @ (TypedExprNode::Compose(_) | TypedExprNode::Lambda { .. })
                        if is_feed_loop =>
                    {
                        let feed_loop = crate::ccl::TypedExpr {
                            node,
                            ty: effect.ty,
                            user_annotation: effect.user_annotation,
                            capabilities: effect.capabilities,
                            own_capabilities: effect.own_capabilities,
                            node_id: effect_id,
                            site: effect.site,
                        };
                        for LoopFeed {
                            defer,
                            view,
                            levels,
                            site: fed_at,
                        } in crate::ccl::channelize::loop_contributions(feed_loop)
                        {
                            let value = view.discharge_env(&self.env);
                            self.feed(defer, value, site, levels, fed_at);
                        }
                        self.walk_chain(*body, kept)
                    }
                    // An inner loop: a recurrence nested in the writer. Folding it here is
                    // what makes nesting work at any depth: the fold walks the inner body
                    // with a walk of its own, so a third loop meets this arm again. The
                    // inner history binds inside the writer's decision, closing over the
                    // writer's parameter, which lets the inner source depend on it. A
                    // variable's value after the inner loop is that loop's final read.
                    TypedExprNode::For {
                        position,
                        target,
                        iter,
                        body: inner_body,
                    } => {
                        // An inner loop whose calls inlined to no write, and which feeds
                        // nothing, is a no-op, as a flat one is: lowering let it through
                        // only because a call might have hidden a write to a borrowed place.
                        let mut inner_accs = Vec::new();
                        collect_writes(&inner_body, self.declared, &mut inner_accs);
                        if inner_accs.is_empty() && !feeds(&inner_body) {
                            return self.walk_chain(*body, kept);
                        }
                        self.bind_inner_seeds(&inner_accs, kept);
                        let iter = self.bind_sum_source(*iter, kept);
                        let fold = fold_with_edit_slots(
                            &position,
                            &target,
                            &iter,
                            *inner_body,
                            self.declared,
                            &self.edit_slots,
                            &mut self.observations,
                        );
                        // Both halves of a binding: a binder's declared type is written in
                        // the enclosing scope, so an inner loop correlated with this one's
                        // binder carries it there too, in the refinement on its own
                        // iteration domain, say.
                        let (mut hist_binding, hist_def) = fold.binding;
                        Subst::discharge_env_in_binder(&mut hist_binding, &self.env);
                        let hist_def = Subst::discharge_env_in_place(
                            hist_def,
                            &self.env,
                            crate::ccl::Ids::Fresh,
                        );
                        kept.push(Kept::Group(vec![(hist_binding, hist_def)]));
                        for (b, def) in fold.reads {
                            let def = Subst::discharge_env_in_place(
                                def,
                                &self.env,
                                crate::ccl::Ids::Fresh,
                            );
                            kept.push(Kept::Let(None, b, def));
                        }
                        // Typed from the fold's own accumulators: an inner loop may write a
                        // variable it never reads, which the reads it was folded against
                        // omit.
                        for (acc, x_final) in &fold.renames {
                            let ty = fold
                                .accs
                                .iter()
                                .find(|a| a.name == *acc)
                                .map(|a| a.ty.clone())
                                .unwrap_or_else(|| {
                                    unreachable!("a rename names a folded accumulator")
                                });
                            self.env.insert(acc.clone(), tvar(x_final, ty));
                        }
                        for (acc, _) in &fold.renames {
                            self.written.push((acc.clone(), bool_lit(true)));
                        }
                        // A feed from inside the inner loop is a feed of this body: it rides
                        // this decision as a tap holding the inner history's own tap, one
                        // collection per position of this level.
                        for LoopFeed {
                            defer,
                            view,
                            levels,
                            site: fed_at,
                        } in fold.feed_views
                        {
                            // The view reads the inner history, whose binding the environment
                            // was discharged into above, and its type can read this level's
                            // binders as well, a fed row filtered by this loop's variable say.
                            let mut view = view.discharge_env(&self.env);
                            if self.observations.slots.contains(&defer)
                                || self.edit_slots.values().any(|(slot, _)| *slot == defer)
                            {
                                box_over_source(&mut view, &iter);
                            }
                            let view = self.bind_feed_view(view, kept);
                            self.feed(defer, view, site, levels, fed_at);
                        }
                        self.walk_chain(*body, kept)
                    }
                    // The discarded terminal of a spliced writer body that ends in a value,
                    // where its call is a statement: `def add(c: Mut(Int), n): c += n; n`
                    // called as `add(t, x)` in a loop body leaves `n` before the call site's
                    // continuation. It is a no-op.
                    _ if discarded_value => self.walk_chain(*body, kept),
                    other => panic!(
                        "writer walk: unexpected statement: {}",
                        symbolic(&Expr::throwaway(other))
                    ),
                }
            }
            // The value the chain ends in. A writing `if` there continues the paths into
            // its branches, as a bound one does.
            other => {
                let end = crate::ccl::TypedExpr {
                    node: other,
                    ty: block.ty,
                    user_annotation: block.user_annotation,
                    capabilities: block.capabilities,
                    own_capabilities: block.own_capabilities,
                    node_id: stmt_id,
                    site: block.site,
                };
                if is_writing_case(&end) {
                    self.walk_value_case(end, kept)
                } else {
                    Subst::discharge_env_in_place(end, &self.env, crate::ccl::Ids::Fresh)
                }
            }
        }
    }

    /// Bind the value each of `accs`, the variables an inner loop writes, holds where the loop
    /// starts, so the loop's seed reads a binding of this writer.
    ///
    /// The seed is the value entering the inner loop at this writer's position. Folded into the
    /// inner history, an unbound value stands under the inner writer's parameter, and
    /// `lambda_elim` makes it a morphism of the pair of this position and the inner one, which
    /// letrec recognition restates onto this position only for a projection of the pair, a
    /// filter, a zip or a `const` (`planning::loops`, `onto_enclosing`). A value a write or a
    /// merge leaves unbound ([`keeps`]), such as a map built by `insert` under a `let`, or the
    /// final read of an earlier inner loop closed over that loop's history, is none of those.
    /// Bound here, the seed is a read of this writer's binding.
    fn bind_inner_seeds(&mut self, accs: &[AccumulatorVariable], kept: &mut Vec<Kept>) {
        for acc in accs {
            let Some(value) = self.env.get_mut(&acc.name) else {
                continue;
            };
            if is_projection_path(value) {
                continue;
            }
            let ty = value.ty.clone();
            let seed = std::mem::take(value);
            let name = Name::fresh_like(&acc.name);
            kept.push(Kept::Let(None, binding(name.clone(), ty.clone()), seed));
            *value = tvar(&name, ty);
        }
    }

    /// An inner loop's source, bound to a fresh name in `kept` where it is a sum this walk
    /// computes: `for x in 𝑒` with `𝑒` reading what the writer computes, such as an entry of
    /// a snapshot (`carts[c]`), becomes `let __src = 𝑒` ahead of a loop over `__src`.
    ///
    /// A loop over a sum ranges over the sum's witness projected through its source
    /// ([`loop_domain`]), so the inner history's type holds the source term. Bound, the type
    /// holds the binder, and `lambda_elim` carries a collection bound from the parameter
    /// beside the parameter, so the domain stays a projection of the writer's argument. A
    /// source that reads only parts of the writer's parameter needs no binding, such as a sum
    /// chosen by an enclosing loop's binder.
    fn bind_sum_source(&mut self, iter: Expr, kept: &mut Vec<Kept>) -> Expr {
        let reads_computed = self.env.iter().any(|(name, value)| {
            !is_projection_path(value) && crate::ccl::ccl_utils::count_free(name, &iter) > 0
        });
        if source_fun(&iter.ty).sum().is_none() || !reads_computed {
            return iter;
        }
        let source =
            Subst::discharge_env_in_place(iter.duplicate(), &self.env, crate::ccl::Ids::Fresh);
        if is_projection_path(&source) {
            return iter;
        }
        let name = Name::fresh("__src");
        let ty = source.ty.clone();
        kept.push(Kept::Let(None, binding(name.clone(), ty.clone()), source));
        tvar(&name, ty)
    }

    /// Bind an inner loop's feed view, a read of the inner history, beside the inner loop's
    /// final reads, and return the feed of the bound name. Bound there, the read is taken
    /// from the writer's parameter where the history is in scope. Left in the feed, it is read
    /// wherever the decision places the tap, under a guard on the block's outcome or behind
    /// the value the parameter is zipped with, which letrec recognition does not take apart.
    fn bind_feed_view(&mut self, view: FeedValue, kept: &mut Vec<Kept>) -> FeedValue {
        let name = Name::fresh("__inner_tap");
        let ty = view.value.ty.clone();
        kept.push(Kept::Let(
            None,
            binding(name.clone(), ty.clone()),
            view.value,
        ));
        FeedValue::new(tvar(&name, ty), view.row)
    }

    /// Walk a writing `if` or `match` in value position as [`Self::walk_case`] does a
    /// statement one, and return the value it takes: `Case[𝑔ᵢ → 𝑣ᵢ]` over the branch
    /// guards, each `𝑣ᵢ` the value branch `𝑖` ends in, taking the branch's bindings with
    /// it.
    ///
    /// A `match` without a `case _:` arm becomes a guard-`Case` ending in the `true → unit`
    /// carry a statement `match` takes where no arm fires. A `match` with a value covers
    /// every tag, so its last arm is guarded by `true` in place of that carry. A `case _:`
    /// arm is already the trailing `true` arm, and stays.
    fn walk_value_case(&mut self, case: Expr, kept: &mut Vec<Kept>) -> Expr {
        let (is_match, has_default) = match &case.node {
            TypedExprNode::Case {
                scrutinee: Some(_),
                branches,
                ..
            } => (true, branches.iter().any(|b| b.pattern.is_none())),
            _ => (false, false),
        };
        let case = if is_match {
            crate::ccl::ccl_utils::tag_case_to_guard_case(case)
        } else {
            case
        };
        let ty = case.ty.clone();
        let TypedExprNode::Case { mut branches, .. } = case.node else {
            unreachable!("matched as a writing `Case`")
        };
        if is_match && !has_default && branches.len() > 1 {
            debug_assert!(
                branches
                    .last()
                    .is_some_and(|b| matches!(b.body.node, TypedExprNode::Lit(Lit::Unit))),
                "a `match` without a default arm converts to a guard-`Case` ending in its carry"
            );
            branches.pop();
            if let Some(last) = branches.last_mut() {
                last.guard = bool_lit(true);
            }
        }
        self.walk_case(branches, kept, Some(ty))
            .expect("a value `Case` merges to its value")
    }

    /// Record a feed of `value` to `defer`, fired wherever the walk reaches it, which also
    /// commits there unless `defer` is a feed the block declares.
    fn feed(
        &mut self,
        defer: Name,
        value: FeedValue,
        site: StmtSite,
        levels: usize,
        fed_at: Option<Rc<crate::ccl::site::Site>>,
    ) {
        let field = defer.defer_tap_field(*self.feed_counter);
        *self.feed_counter += 1;
        self.feeds.push(FeedSite {
            defer,
            field,
            value,
            fire: bool_lit(true),
            tap: None,
            site,
            levels,
            fed_at,
        });
    }

    /// Walk `body`, the rest of the block after `let 𝑐 = Defer`, a feed the block declares,
    /// `𝑐: Feed(_)`, and return the value it ends in.
    ///
    /// Any other feed rides the decision as a tap and is hoisted out of the writer
    /// ([`hoist_feeds`]), outside the declared feed's scope. The declared feed belongs to one
    /// run of the block, so the feeds into it stay in its binding, which becomes the feed with
    /// every feed the rest of the block makes into it ([`iteration_channel`]). Each is closed
    /// over the bindings the rest keeps, which its binding stands outside of.
    fn walk_channel(
        &mut self,
        stmt_id: NodeId,
        mut binding: TypedBinding,
        defer: Expr,
        body: Expr,
        kept: &mut Vec<Kept>,
    ) -> Expr {
        Subst::discharge_env_in_binder(&mut binding, &self.env);
        let channel = binding.name.clone();
        self.channels.insert(channel.clone());
        let at = kept.len();
        let collected = self.feeds.len();
        kept.push(Kept::Let(Some(stmt_id), binding, defer));
        let end = self.walk_chain(body, kept);
        let (own, others): (Vec<FeedSite>, Vec<FeedSite>) = self
            .feeds
            .drain(collected..)
            .partition(|f| f.defer == channel);
        self.feeds.extend(others);
        let rest = &kept[at + 1..];
        let own = own
            .into_iter()
            .map(|mut f| {
                f.close(rest);
                f
            })
            .collect();
        let Kept::Let(_, binding, value) = &mut kept[at] else {
            unreachable!("the declared feed's binding was kept above")
        };
        *value = iteration_channel(binding, std::mem::take(value), own);
        end
    }

    /// Walk a statement-position `if`/`elif`/`else` `Case`: each branch from the
    /// environment the `Case` meets, then merge every variable a branch changed.
    ///
    /// The merge for a variable is `Case[𝑔ᵢ → 𝑣ᵢ; …; true → 𝑣]`, first-match over the
    /// branch guards resolved before the `Case`, where `𝑣ᵢ` is what branch `𝑖` leaves the
    /// variable holding and `𝑣` what it held before. `lambda_elim` compiles it to the
    /// union of restricts `⧺ᵢ filter_values(π̂ᵢ) ≫ 𝑣ᵢ`, so a partial op (`//`, `%`) in a
    /// branch's value is evaluated only where its guard holds.
    ///
    /// A path leaving branch `𝑖` is `π̂ᵢ ∧ 𝑝` ([`conjoin_path`]), where `𝑝` is the path within
    /// the branch, closed over the branch's bindings. The bindings are then evaluated only
    /// where `π̂ᵢ` holds, as the branch's values are.
    ///
    /// With `value_ty`, the `Case` is in value position, and its value is returned as a
    /// merge of the same shape over the values the branches end in, typed `value_ty`.
    fn walk_case(
        &mut self,
        branches: Vec<Branch>,
        kept: &mut Vec<Kept>,
        value_ty: Option<Type>,
    ) -> Option<Expr> {
        // A variable a branch leaves unchanged takes its value from before the `Case` on
        // the trailing arm, so the merge is total only if the branch list ends in the
        // unconditional `true` complement lowering appends.
        debug_assert!(
            branches
                .last()
                .is_some_and(|b| matches!(&b.guard.node, TypedExprNode::Lit(Lit::Bool(true)))),
            "a statement `Case` ends in the `true` complement (totality)"
        );
        let before = self.env.duplicate();
        let taps_before = self.held_as_taps.clone();
        // A variable already written on every path the `Case` is reached on commits there
        // whatever a branch does, so a branch's path for it adds nothing to the disjunction the
        // decision commits it on ([`Self::body`]), and the merge carries none.
        let written_everywhere: HashSet<Name> = self
            .written
            .iter()
            .filter(|(_, path)| is_true_lit(path))
            .map(|(name, _)| name.clone())
            .collect();
        let mut arms: Vec<Arm> = Vec::with_capacity(branches.len());
        let mut priors: Vec<Expr> = Vec::new();
        // Each branch's edits precede the statements after the `Case` and none in another
        // branch, as its writes do.
        let overlay_before = self.overlay.clone();
        let mut overlay_after = overlay_before.clone();
        for br in branches {
            self.overlay = overlay_before.clone();
            let guard = self.resolve_keyed(br.guard, &before, kept);
            let resolved_before = self.resolved.borrow().1.len();
            let guard = Subst::discharge_env_in_place(guard, &before, crate::ccl::Ids::Fresh);
            let guard = bind_guard(guard, kept);
            let pi = synthesize_arm_predicate(&guard, &priors);
            priors.push(guard.duplicate());
            self.env = before.duplicate();
            self.held_as_taps = taps_before.clone();
            // The branch's bindings stay apart from the block's: binding one around the
            // decision would evaluate it on rows that never take the branch. Each value
            // leaving the branch takes the ones it reads with it.
            let mut arm_kept: Vec<Kept> = Vec::new();
            let (writes_before, feeds_before) = (self.written.len(), self.feeds.len());
            let end = self.walk_chain(br.body, &mut arm_kept);
            if value_ty.is_none() {
                assert_statement_end(&end);
            }
            let written = per_variable(
                self.written
                    .drain(writes_before..)
                    .filter(|(name, _)| !written_everywhere.contains(name)),
            );
            arms.push(Arm {
                guard,
                pi,
                env: std::mem::take(&mut self.env),
                held_as_taps: std::mem::take(&mut self.held_as_taps),
                kept: arm_kept,
                written,
                end: value_ty.is_some().then_some(end),
                feeds: feeds_before..self.feeds.len(),
            });
            // A binding the branch resolved stays in the branch.
            {
                let (memo, log) = &mut *self.resolved.borrow_mut();
                for key in log.drain(resolved_before..).rev() {
                    memo.get_mut(&key)
                        .expect("a logged binding is memoized")
                        .pop();
                }
            }
            for (root, edits) in &self.overlay {
                let at = overlay_before[root].len();
                overlay_after
                    .get_mut(root)
                    .expect("a keyed root has an overlay")
                    .extend(edits[at..].iter().cloned());
            }
        }
        self.overlay = overlay_after;
        self.env = before.duplicate();
        self.held_as_taps = taps_before;
        // Sorted, so the binders the merge mints come out in one order on every run. A
        // variable before the `Case` changes where a branch leaves it holding another value,
        // and one the writer writes that only a branch holds changes too. Any other name a
        // branch binds stays in it.
        let mut changed: Vec<Name> = arms
            .iter()
            .flat_map(|arm| &arm.env)
            .filter(|(name, value)| match before.get(*name) {
                Some(before) => before != *value,
                None => self.writes.iter().any(|(w, _)| w == *name),
            })
            .map(|(name, _)| name.clone())
            .collect::<HashSet<_>>()
            .into_iter()
            .collect();
        changed.sort();
        // An unwritten arm can pass the previous map into a join with a replacement.
        // Both arms of that join must present a collection at the same level.
        self.point_reads.retain(|label| {
            !changed.iter().any(|name| {
                name.field_key() == *label
                    && before.contains_key(name)
                    && arms.iter().any(|arm| arm.env.get(name) == before.get(name))
            })
        });
        let shared = arms.iter().any(|arm| {
            let mut leaving: Vec<&Expr> = changed
                .iter()
                .filter_map(|name| arm.env.get(name).filter(|v| Some(*v) != before.get(name)))
                .collect();
            leaving.extend(arm.written.iter().map(|(_, path)| path));
            leaving.extend(&arm.end);
            for f in &self.feeds[arm.feeds.clone()] {
                if self.leaves_in_a_slot(f, arm) {
                    // The row names no binding of this arm (leaves_in_a_slot), so only
                    // the fed value and fire path add captured bindings here.
                    leaving.extend(f.leaving());
                }
            }
            share_a_binding(&leaving, &arm.kept)
        });
        if shared {
            return self.merge_as_tuple(arms, &before, &changed, kept, value_ty);
        }
        for arm in &arms {
            self.close_feeds(arm, false);
        }
        let mut values: Vec<Expr> = Vec::new();
        let mut merged_arms: Vec<(Expr, HashMap<Name, Expr>, HashSet<Name>)> =
            Vec::with_capacity(arms.len());
        #[cfg(debug_assertions)]
        let mut arm_writes = Vec::new();
        for arm in arms {
            let Arm {
                guard,
                pi,
                mut env,
                held_as_taps,
                kept: arm_kept,
                written,
                end,
                feeds: _,
            } = arm;
            if let Some(end) = end {
                values.push(close_over(end, &arm_kept));
            }
            #[cfg(debug_assertions)]
            let branch_writes: HashSet<_> = written.iter().map(|(name, _)| name.clone()).collect();
            for (name, path) in written {
                let path = close_over(path, &arm_kept);
                self.written.push((name, conjoin_path(&pi, &path)));
            }
            for (name, value) in env.iter_mut() {
                if before.get(name) != Some(value) {
                    *value = close_over(std::mem::take(value), &arm_kept);
                }
            }
            merged_arms.push((guard, env, held_as_taps));
            #[cfg(debug_assertions)]
            arm_writes.push(branch_writes);
        }
        for name in &changed {
            let as_tap = self.merges_as_tap(name, &before);
            let branches: Vec<Branch> = merged_arms
                .iter()
                .map(|(guard, env, taps)| Branch {
                    pattern: None,
                    guard: guard.duplicate(),
                    body: self.leaving_value(name, env, taps, as_tap),
                })
                .collect();
            let mut merged = Expr::new(TypedExprNode::Case {
                scrutinee: None,
                branches,
                refuted: Default::default(),
            });
            #[cfg(debug_assertions)]
            if as_tap && let TypedExprNode::Case { branches, .. } = &merged.node {
                for ((branch, (_, env, taps)), writes) in
                    branches.iter().zip(&merged_arms).zip(&arm_writes)
                {
                    check_write_tap(
                        &branch.body,
                        writes.contains(name),
                        taps.contains(name).then(|| &env[name]),
                    );
                }
            }
            // The variable's value type, as the write set states it: a refinement every value
            // of the variable carries holds of the merge, where the join of the arms' own
            // types would drop it. A merge held as a tap carries it under `` `fired ``.
            merged.ty = if as_tap {
                crate::ccl::ccl_utils::tap_variant_ty(self.written_ty(name))
            } else {
                self.declared.value_ty(name).clone()
            };
            let occurrence = self
                .named_at
                .get(name)
                .map_or_else(Occurrence::mint, |&id| Occurrence::copied_from(id));
            let merged = bind_value(kept, name, occurrence, merged);
            self.env.insert(name.clone(), merged);
            if as_tap {
                self.held_as_taps.insert(name.clone());
            }
        }
        let ty = value_ty?;
        let branches = merged_arms
            .into_iter()
            .zip(values)
            .map(|((guard, _, _), body)| Branch {
                pattern: None,
                guard,
                body,
            })
            .collect();
        Some(
            Expr::new(TypedExprNode::Case {
                scrutinee: None,
                branches,
                refuted: Default::default(),
            })
            .with_ty(ty),
        )
    }

    /// Whether the merge of `name` over a `Case` holds its tap ([`Self::held_as_taps`]): it
    /// did before the `Case`, or only a branch writes it, with no value before the `Case` for
    /// the other branches to keep.
    fn merges_as_tap(&self, name: &Name, before: &HashMap<Name, Expr>) -> bool {
        self.held_as_taps.contains(name) || !before.contains_key(name)
    }

    /// What `name` holds as it leaves a branch whose variables hold `env`, of which `taps`
    /// hold their taps, for a merge that holds `name`'s tap where `as_tap`: a branch that
    /// leaves it unwritten leaves `` `idle ``, and one that writes it on its spine leaves
    /// `` `fired `` of the value.
    fn leaving_value(
        &self,
        name: &Name,
        env: &HashMap<Name, Expr>,
        taps: &HashSet<Name>,
        as_tap: bool,
    ) -> Expr {
        match env.get(name) {
            Some(value) if !as_tap || taps.contains(name) => placed_copy(value),
            Some(value) => {
                crate::ccl::ccl_utils::tap_fired(placed_copy(value), self.written_ty(name))
            }
            None => {
                debug_assert!(
                    as_tap,
                    "a variable before a `Case` holds a value in each branch"
                );
                crate::ccl::ccl_utils::tap_idle(self.written_ty(name))
            }
        }
    }

    /// The value type of a variable the writer writes.
    fn written_ty(&self, name: &Name) -> Type {
        self.writes
            .iter()
            .find(|(w, _)| w == name)
            .map(|(_, ty)| ty.clone())
            .or_else(|| self.edit_slots.get(name).map(|(_, ty)| ty.clone()))
            .unwrap_or_else(|| panic!("writer walk: `{name}` is not a variable the writer writes"))
    }

    /// The merge of a `Case` some branch of which has a binding two of the values leaving
    /// it read, as one value: `__merge = Case[𝑔ᵢ → (𝑣ᵢ₁, …, 𝑣ᵢₙ, 𝑟ᵢ, 𝑒ᵢ)]`, each arm's
    /// tuple closed over the arm's bindings once. `𝑣ᵢⱼ` is what branch `𝑖` leaves the `𝑗`-th
    /// changed variable holding, `𝑟ᵢ` the path within the branch on which it commits, and
    /// `𝑒ᵢ`, in value position, the value it ends in. Each variable, the commit path and
    /// the returned value read their slot of `__merge`. Merged one variable at a time, each
    /// variable would take its own copy of the binding: of an inner loop, a recurrence per
    /// variable it writes.
    ///
    /// A feed in a branch leaves it the same way ([`Self::leaves_in_a_slot`]): its slot holds
    /// the branch's tap, `` `fired(𝑣) `` where the feed fires within the branch, and
    /// `` `idle `` in the other arms, which hold no value of its type. The feed's value reads
    /// the slot through ``variant_project(`fired)``, and, where it fires on a condition of its
    /// own within the branch, its fire path reads a second slot holding that condition, `false`
    /// in the other arms. Copied into the feed instead, a binding the feed and a variable both
    /// read would be evaluated twice, once for each.
    fn merge_as_tuple(
        &mut self,
        arms: Vec<Arm>,
        before: &HashMap<Name, Expr>,
        changed: &[Name],
        kept: &mut Vec<Kept>,
        value_ty: Option<Type>,
    ) -> Option<Expr> {
        // The variables some branch writes, each with a slot for the path it is written on.
        let written: Vec<Name> = changed
            .iter()
            .filter(|name| {
                arms.iter()
                    .any(|arm| arm.written.iter().any(|(w, _)| w == *name))
            })
            .cloned()
            .collect();
        let as_tap: Vec<bool> = changed
            .iter()
            .map(|name| self.merges_as_tap(name, before))
            .collect();
        let mut slots = changed.len() + written.len() + usize::from(value_ty.is_some());
        // Each feed leaving in a slot: its arm, its index in `feeds`, and its tap's slot.
        let mut feed_slots: Vec<(usize, usize, usize)> = Vec::new();
        for (a, arm) in arms.iter().enumerate() {
            self.close_feeds(arm, true);
            for i in arm.feeds.clone() {
                let f = &self.feeds[i];
                if !self.leaves_in_a_slot(f, arm) {
                    continue;
                }
                feed_slots.push((a, i, slots));
                slots += 1;
            }
        }
        // A feed's slot holds its tap at the type the decision gives it ([`Self::body`]): the
        // slot is the tap every level above reads, so a refinement of the row that reads a name
        // of the writer would otherwise reach the decision's type.
        let feed_slot_tys: HashMap<usize, Type> = feed_slots
            .iter()
            .map(|&(_, i, slot)| (slot, decision_tap_ty(&self.feeds[i])))
            .collect();
        let pis: Vec<Expr> = arms.iter().map(|arm| arm.pi.duplicate()).collect();
        let branches: Vec<Branch> = arms
            .into_iter()
            .enumerate()
            .map(|(a, arm)| {
                let mut slots: Vec<Expr> = changed
                    .iter()
                    .zip(&as_tap)
                    .map(|(name, &as_tap)| {
                        self.leaving_value(name, &arm.env, &arm.held_as_taps, as_tap)
                    })
                    .collect();
                slots.extend(written.iter().map(|name| {
                    arm.written
                        .iter()
                        .find(|(w, _)| w == name)
                        .map_or_else(|| bool_lit(false), |(_, path)| path.duplicate())
                }));
                slots.extend(arm.end);
                for &(owner, i, _) in &feed_slots {
                    let f = &self.feeds[i];
                    slots.push(if owner == a {
                        f.tap()
                    } else {
                        crate::ccl::ccl_utils::tap_idle(f.value.row.clone())
                    });
                }
                // A variable's slot holds it at its value type, as the write set does: a
                // refinement every value of the variable carries holds of the merge, where the
                // join of the arms' own types would drop it. A slot held as a tap carries it
                // under `` `fired ``.
                let ty = Type::Tuple(
                    slots
                        .iter()
                        .enumerate()
                        .map(|(j, s)| match changed.get(j) {
                            Some(name) if as_tap[j] => {
                                crate::ccl::ccl_utils::tap_variant_ty(self.written_ty(name))
                            }
                            Some(name) => self.declared.value_ty(name).clone(),
                            None => feed_slot_tys
                                .get(&j)
                                .cloned()
                                .unwrap_or_else(|| s.ty.clone()),
                        })
                        .collect(),
                );
                #[cfg(debug_assertions)]
                for ((name, is_tap), slot) in changed.iter().zip(&as_tap).zip(&slots) {
                    if *is_tap {
                        check_write_tap(
                            slot,
                            arm.written.iter().any(|(w, _)| w == name),
                            arm.held_as_taps.contains(name).then(|| &arm.env[name]),
                        );
                    }
                }
                Branch {
                    pattern: None,
                    guard: arm.guard,
                    body: close_over(Expr::tuple(slots).with_ty(ty), &arm.kept),
                }
            })
            .collect();
        let tuple_ty = joined_ty(branches.iter().map(|b| &b.body.ty));
        let Type::Tuple(slot_tys) = tuple_ty.peel_refinements() else {
            panic!("the join of the tuples a merge's arms hold is a tuple, not `{tuple_ty}`")
        };
        let slot_tys = slot_tys.clone();
        debug_assert_eq!(slot_tys.len(), slots, "a merge's arms hold one tuple width");
        let merged = Expr::new(TypedExprNode::Case {
            scrutinee: None,
            branches,
            refuted: Default::default(),
        })
        .with_ty(tuple_ty.clone());
        let merge = binding(Name::fresh("__merge"), tuple_ty.clone());
        let name = merge.name.clone();
        kept.push(Kept::Let(None, merge, merged));
        for (j, var) in changed.iter().enumerate() {
            let read = proj_of(&name, &tuple_ty, j, &slot_tys[j]);
            self.env.insert(var.clone(), read);
            if as_tap[j] {
                self.held_as_taps.insert(var.clone());
            }
        }
        for (j, var) in written.iter().enumerate() {
            let slot = changed.len() + j;
            let path = proj_of(&name, &tuple_ty, slot, &slot_tys[slot]);
            self.written.push((var.clone(), path));
        }
        // The slot is the feed's tap: `` `fired `` exactly where the feed fires, in its own arm,
        // and `` `idle `` in the others. The feed's value and path are reads of the slot, and
        // the tap is the slot itself, so no level above gates it again.
        for (owner, i, tap) in feed_slots {
            let f = &mut self.feeds[i];
            let value_ty = f.value.row.clone();
            let slot = proj_of(&name, &tuple_ty, tap, &slot_tys[tap]);
            f.value.value = Expr::apply(
                slot.duplicate(),
                crate::ccl::ccl_utils::fired_project(value_ty.clone()),
            )
            .with_ty(value_ty);
            f.fire = if is_true_lit(&f.fire) {
                conjoin_path(&pis[owner], &bool_lit(true))
            } else {
                crate::ccl::ccl_utils::tag_test(&slot, crate::ccl::V_FIRED.clone())
            };
            f.tap = Some(slot);
        }
        value_ty.map(|_| {
            let slot = changed.len() + written.len();
            proj_of(&name, &tuple_ty, slot, &slot_tys[slot])
        })
    }

    /// Whether the feed `f` the branch `arm` makes leaves it in a slot of the merged tuple
    /// ([`Self::merge_as_tuple`]) rather than taking the branch's bindings with it. A feed into
    /// a feed the block declares stays in that feed's binding ([`Self::walk_channel`]), so it
    /// leaves the branch closed over its bindings. So does a feed whose tap type names a
    /// binding of the branch, which a slot outside the branch could not state.
    fn leaves_in_a_slot(&self, f: &FeedSite, arm: &Arm) -> bool {
        let names = crate::ccl::subst::type_free_vars(&f.value.row);
        !self.channels.contains(&f.defer)
            && !arm
                .kept
                .iter()
                .any(|entry| entry.binders().into_iter().any(|b| names.contains(b)))
    }

    /// Close each feed of `arm` over the branch's bindings, but for those leaving in a slot
    /// where `slotted` says the branch merges as a tuple, and put its fire path under the
    /// branch's first-match predicate ([`conjoin_path`]).
    fn close_feeds(&mut self, arm: &Arm, slotted: bool) {
        for i in arm.feeds.clone() {
            if slotted && self.leaves_in_a_slot(&self.feeds[i], arm) {
                continue;
            }
            let f = &mut self.feeds[i];
            f.close(&arm.kept);
            f.gate(&arm.pi);
        }
    }

    /// Abort the writer where the value fed to `defer` does not carry `tag`
    /// ([`TypedExprNode::Begin`]'s `commits_on`): there no write fires and no other feed does
    /// (`docs/chl-spec.md`, "Exceptions"). The value's own feed fires on every path, so the
    /// code after the block reads the outcome of every iteration.
    pub(crate) fn commit_only_on(&mut self, defer: &Name, tag: &Label, kept: &mut Vec<Kept>) {
        let value = &self
            .feeds
            .iter()
            .find(|f| f.defer == *defer)
            .expect("writer walk: a block whose transaction commits on a tag feeds its value")
            .value;
        let committed = crate::ccl::ccl_utils::tag_test(&value.value, tag.clone());
        let committed = bind_value(
            kept,
            &Name::fresh("__committed"),
            Occurrence::mint(),
            committed,
        );
        // A held tap bypasses the path in the decision. An abort must mask the tap itself.
        for name in &self.held_as_taps {
            let idle = crate::ccl::ccl_utils::tap_idle(self.written_ty(name));
            let tap = self.env.get_mut(name).expect("a held tap has a value");
            let ty = tap.ty.clone();
            *tap = guard_case(committed.duplicate(), std::mem::take(tap), idle, ty);
        }
        for (_, path) in &mut self.written {
            *path = conjoin_path(&committed, path);
        }
        for f in &mut self.feeds {
            if f.defer != *defer {
                f.gate(&committed);
            }
        }
    }

    /// The writer body `λ param → decision`, and the feeds whose taps the decision carries.
    ///
    /// The decision is the record [`writer_decision`](crate::ccl::ccl_utils::writer_decision)
    /// builds, under `kept` as [`sink_prefix`] places it. Each variable the writer writes
    /// fires on the disjunction of the paths it is written on, with what it holds where the
    /// walk ends, and is `` `idle `` elsewhere.
    pub(crate) fn body(
        mut self,
        kept: Vec<Kept>,
        param: WriterParam,
        entry_accesses: Option<EntryPlan>,
    ) -> (Expr, Vec<FeedSite>, Vec<Label>) {
        // A row fed here is stored outside the writer, where no name the block reads is bound,
        // so its type holds of every value the block's names take: a refinement of the value
        // that reads a name does not.
        for f in &mut self.feeds {
            if f.levels == 0 {
                f.value.row = without_value_refinements_reading_names(&f.value.row);
            }
        }
        // Each entry observation leaves in its slot's tuple, gated by its own path.
        let mut observations: HashMap<Name, Vec<Expr>> = HashMap::new();
        if !self.observations.slots.is_empty() {
            self.feeds.retain(|f| {
                if !self.observations.slots.contains(&f.defer) {
                    return true;
                }
                observations
                    .entry(f.defer.clone())
                    .or_default()
                    .push(f.tap());
                false
            });
        }
        // A key the walk did not reach has no observation, so its slot cannot stand for it.
        let missed = self
            .observations
            .lookups
            .values()
            .map(|observer| observer.slot.clone())
            .chain(self.observations.missed.iter().cloned())
            .collect::<HashSet<_>>();
        let paths = per_variable(self.written);
        let writes: Vec<(Label, Expr)> = self
            .writes
            .iter()
            .map(|(name, declared)| {
                if let Some((slot, _)) = self.edit_slots.get(name) {
                    let mut edits = Vec::new();
                    self.feeds.retain(|f| {
                        if f.defer != *slot {
                            return true;
                        }
                        edits.push(f.tap());
                        false
                    });
                    assert!(
                        !edits.is_empty(),
                        "a projected root has at least one assignment"
                    );
                    let packet = crate::ccl::lambda_elim::typed_tuple(edits);
                    // A root the block only assigns entries of has no snapshot
                    // ([`entry_assigned_roots`]), and the packet is the whole write.
                    let base = self
                        .env
                        .get(name)
                        .map_or_else(unit_expr, Duplicate::duplicate);
                    let input = crate::ccl::lambda_elim::typed_tuple(vec![base, packet]);
                    let ty = crate::ccl::ccl_utils::tap_variant_ty(declared.clone());
                    let apply = Expr::builtin(Builtin::PlaceWrites)
                        .with_ty(Type::fun(input.ty.clone(), ty.clone()));
                    return (name.field_key(), Expr::apply(input, apply).with_ty(ty));
                }
                // A variable no path writes, one the block's type declares a write of, holds
                // no value here and needs none: its write is `` `idle `` everywhere.
                let Some((_, fire)) = paths.iter().find(|(w, _)| w == name) else {
                    return (
                        name.field_key(),
                        crate::ccl::ccl_utils::tap_idle(declared.clone()),
                    );
                };
                let value = self
                    .env
                    .get(name)
                    .map(Duplicate::duplicate)
                    .unwrap_or_else(|| {
                        panic!("writer walk: `{name}`, which the writer writes, holds no value")
                    });
                // A variable held as its tap is `` `fired `` exactly on the paths that write it
                // ([`Self::held_as_taps`]), so the tap is the write as it stands.
                if self.held_as_taps.contains(name) {
                    return (name.field_key(), value);
                }
                (
                    name.field_key(),
                    crate::ccl::ccl_utils::tap_gated(fire.duplicate(), value, declared.clone()),
                )
            })
            .collect();
        let taps: Vec<(Label, Expr)> = self
            .feeds
            .iter()
            .map(|f| (f.field.clone(), f.tap()))
            .collect();
        let (entry_accesses, observed) = match entry_accesses {
            Some(plan) => plan.render(&missed, observations, |term| {
                Subst::discharge_env_in_place(term, &self.env, crate::ccl::Ids::Fresh)
            }),
            None => (None, HashSet::new()),
        };
        // A shareable projected root is shared where a read plan lists every entry the decision
        // observes. The plan is what validates such a root.
        let shared = self
            .writes
            .iter()
            .map(|(root, _)| root)
            .filter(|root| self.shareable.contains(*root) && observed.contains(&root.field_key()))
            .map(Name::field_key)
            .collect();
        let mut decision = crate::ccl::ccl_utils::writer_decision(writes, &taps, entry_accesses);
        for entry in kept.into_iter().rev() {
            decision = entry.wrap(decision);
        }
        let decision = sink_prefix(decision);
        // A fed row whose keys depend on the loop variable reads the parameter in its type.

        (
            Expr::lambda(param.name, Occurrence::mint(), param.ty, decision),
            self.feeds,
            shared,
        )
    }
}

/// The type of `f`'s tap in the decision: `` {`fired{𝑉} | `idle} `` at its row `𝑉`, without the
/// row's refinements that read a name where the feed is fed here ([`WriterWalk::body`]).
fn decision_tap_ty(f: &FeedSite) -> Type {
    let row = if f.levels == 0 {
        without_value_refinements_reading_names(&f.value.row)
    } else {
        f.value.row.clone()
    };
    crate::ccl::ccl_utils::tap_variant_ty(row)
}

/// `ty` without each refinement of a value that reads a name other than the value's own: the
/// type of the value at every value the names take. A refinement of a collection's domain is
/// kept, since a fed row's keys may depend on the loop variable.
fn without_value_refinements_reading_names(ty: &Type) -> Type {
    match ty {
        Type::Refinement(base, refinements) => {
            let kept: Vec<crate::ccl::Refinement> = refinements
                .iter()
                .filter(|r| {
                    crate::ccl::ccl_utils::free_names(&r.predicate)
                        .iter()
                        .all(Name::is_elem)
                })
                .cloned()
                .collect();
            Type::refined(
                without_value_refinements_reading_names(base),
                kept.into_iter().collect(),
            )
        }
        Type::Fun { .. } => ty.clone(),
        _ => {
            let mut ty = ty.clone();
            ty.walk_children_mut(|child| *child = without_value_refinements_reading_names(child));
            ty
        }
    }
}

/// The value of a feed a writer's block declares, `let 𝑐₀ = Defer in feed(𝑐₀, 𝑣₁); …; 𝑐₀`:
/// the feed with every feed `own` the block makes into it
/// ([`WriterWalk::walk_channel`]). `channelize` merges `𝑐₀` into the binder this value is
/// bound to (its defer-returning lift).
///
/// A feed that fires wherever the declaration is reached feeds the channel each run; one
/// under a condition of its own feeds it where that condition holds ([`gated_feed`]).
fn iteration_channel(channel: &TypedBinding, defer: Expr, own: Vec<FeedSite>) -> Expr {
    let inner = Name::fresh_like(&channel.name);
    let mut body = tvar(&inner, channel.ty.clone());
    for f in own.into_iter().rev() {
        let _g = f.site.enter(FEED_LABEL, provenance::Nature::Expansion);
        let conditional = !is_true_lit(&f.fire);
        let feed = if f.levels == 0 {
            let feed = f
                .value
                .into_feed(inner.clone(), Occurrence::mint(), f.fed_at);
            if conditional {
                gated_feed(f.fire, feed)
            } else {
                feed
            }
        } else {
            // An inner loop's whole tap collection, the only feed into this channel
            // ([`check_iteration_channel_feeds`]), so it is the channel's value outright,
            // with the condition the loop runs under, if any, restricting its domain.
            let mut view = f.value.flatten(f.levels).value;
            if conditional {
                crate::ccl::channelize::refine_source_domain(
                    &mut view,
                    crate::ccl::Refinement::born(Rc::new(f.fire)),
                );
            }
            let mut define = Expr::define(inner.clone(), Occurrence::mint(), view);
            define.ty = Type::Base(BaseType::Unit);
            define
        };
        body = Expr::expr_stmt(feed, body);
    }
    let ty = body.ty.clone();
    Expr::let_in(binding(inner, channel.ty.clone()), defer, body).with_ty(ty)
}

/// The type of a merge of `values`, the values a `Case` this pass builds leaves one variable
/// holding, each closed over its arm's bindings: the type the `Case` rule gives that `Case`
/// ([`crate::ccl::infer::join_resolved_types`]). A refinement one value carries does not hold of
/// the merge (`src/ccl/design/type-inference.md`, "An operator is refined by the operation it
/// computes").
fn joined_ty<'a>(values: impl IntoIterator<Item = &'a Type>) -> Type {
    crate::ccl::infer::join_resolved_types(values).unwrap_or_else(|e| {
        panic!("the values a merge joins are values of one mutable variable: {e:?}")
    })
}

/// `{ fire → feed; true → () }`: a feed that fires on a condition of its own within the
/// iteration, which `channelize` turns into a gated one-shot contribution.
fn gated_feed(fire: Expr, feed: Expr) -> Expr {
    let unit_ty = Type::Base(BaseType::Unit);
    let mut unit = Expr::lit(Lit::Unit);
    unit.ty = unit_ty.clone();
    let mut case = Expr::new(TypedExprNode::Case {
        scrutinee: None,
        branches: vec![
            Branch {
                pattern: None,
                guard: fire,
                body: feed,
            },
            Branch {
                pattern: None,
                guard: bool_lit(true),
                body: unit,
            },
        ],
        refuted: Default::default(),
    });
    case.ty = unit_ty;
    case
}

/// Place a writer decision's bindings: each stays a binding, read where it stands, except
/// that an inner loop's writer takes a copy of what it reads ([`copy_bindings_into`]). A
/// binding no read is left of is dropped.
///
/// Op-conversion compiles a `let`'s bound expression at the domain of the `let` and
/// shares that one producer with every read (`operator_conversion`'s `Let` arm). A read
/// after a step that drops keys, such as a value-`Case` arm's `filter_values(π̂)`, takes
/// the producer's values at the reader's keys only, and a read under a comprehension's map,
/// a level deeper than the binding, takes them paired with the keys beneath each of the
/// binding's rows (both in `operator_conversion`'s `Var` arm). So a `Case` arm, a lambda, an
/// aggregate and a cast read a binding where it stands.
pub(crate) fn sink_prefix(decision: Expr) -> Expr {
    let mut decision = decision;
    copy_into_inner_writers(&mut decision, &mut Vec::new(), false);
    drop_unread_lets(decision)
}

/// Whether `e` itself evaluates its body at a domain of its own: a lambda, or an
/// aggregate or a cast, which hold one.
fn has_own_domain(e: &Expr) -> bool {
    matches!(
        e.node,
        TypedExprNode::Lambda { .. } | TypedExprNode::Aggregate { .. } | TypedExprNode::Cast { .. }
    )
}

/// A loop's history stays at its position, including when a branch returns it inside a
/// larger definition. Copying that definition into the next writer repeats the entire loop.
fn contains_recurrence(e: &Expr) -> bool {
    matches!(e.node, TypedExprNode::LetRec { .. }) || e.any_child(contains_recurrence)
}

/// Bind, inside each [`has_own_domain`] node of an inner loop's history lambda in `e`, a copy of
/// each transparent binding in `scope` the node reads ([`copy_bindings_into`]). `in_history` says
/// whether `e` is inside one.
///
/// The writer lambda of the history (`λ __pos → let __prev = … ▷ get_prev_seq in (…) ▷ (λ __p
/// → …)`) takes the copy rather than reading the binding where it stands: a binding of the
/// enclosing writer that combines one of the writer around it with the enclosing loop's own
/// position (`v = t + j`), read in the inner loop, never completes when op-conversion lifts
/// it through both iterations. The history lambda itself takes no copy. Its seed is the
/// value entering the inner loop, at the enclosing position, which is where the binding
/// stands. A `let` copied into it is lifted by `lambda_elim` to a function of `__pos`, and
/// letrec recognition then refuses the seed for reading the inner position.
fn copy_into_inner_writers(e: &mut Expr, scope: &mut Vec<Kept>, in_history: bool) {
    if let TypedExprNode::LetRec { bindings, body } = &mut e.node {
        for (_, def) in bindings.iter_mut() {
            match &mut def.node {
                TypedExprNode::Lambda { body: history, .. } => {
                    history.walk_children_mut(|c| copy_into_inner_writers(c, scope, true));
                }
                _ => copy_into_inner_writers(def, scope, in_history),
            }
        }
        copy_into_inner_writers(body, scope, in_history);
        return;
    }
    if in_history && has_own_domain(e) {
        let inner = match &mut e.node {
            TypedExprNode::Lambda { body, .. } => body,
            TypedExprNode::Aggregate { input, .. } => input,
            TypedExprNode::Cast { value, .. } => value,
            _ => unreachable!("has_own_domain matched a lambda, an aggregate or a cast"),
        };
        copy_bindings_into(inner, scope, &e.ty);
        return;
    }
    if let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &mut e.node
        && binding.transparency == BindingTransparency::Transparent
    {
        copy_into_inner_writers(bound_expr, scope, in_history);
        if contains_recurrence(bound_expr) {
            copy_into_inner_writers(body, scope, in_history);
            return;
        }
        // The scope holds the value for copying, and the `let` itself stays in the tree.
        scope.push(Kept::Let(
            None,
            binding.duplicate(),
            bound_expr.as_ref().clone_preserving_ids(),
        ));
        copy_into_inner_writers(body, scope, in_history);
        scope.pop();
        return;
    }
    e.walk_children_mut(|c| copy_into_inner_writers(c, scope, in_history));
}

/// Bind, around `body`, a copy of each binding in `scope` that `body` reads as a value, and of
/// each binding those copies read in turn, and rename `body`'s reads of each binding to its copy
/// ([`copy_into_inner_writers`]). Each binding is copied once for all of `body`'s reads of it, so
/// the copies grow with the bindings `body` reaches rather than with its reads of them.
///
/// Only a read of the value is evaluated where op-conversion lifts it, so only such a read
/// selects a binding to copy. A binding read only in a type, or only as a feed's or a write's
/// target, is not copied, and `body` keeps reading it where the `let` stands. A type in `body` that
/// reads a copied binding names the copy, as the term beneath it does.
/// A binding read by the surrounding node's type stays in place. Its uses in the
/// body include the types of parameters that were bound outside the copy's scope.
fn copy_bindings_into(body: &mut Expr, scope: &[Kept], boundary: &Type) {
    const TERM_READS: crate::ccl::free_names::Reads = crate::ccl::free_names::Reads {
        types: false,
        writes: false,
    };
    let needed = needed_by_reads(scope, |name| {
        crate::ccl::free_names::count(name, body, TERM_READS) > 0
    });
    if !needed.contains(&true) {
        return;
    }
    let fixed = crate::ccl::subst::type_free_vars(boundary);
    let mut copies = crate::ccl::scope::Renames::new();
    let mut lets: Vec<Kept> = Vec::new();
    for (entry, _) in scope.iter().zip(&needed).filter(|(_, n)| **n) {
        match entry {
            Kept::Let(_, b, _) if fixed.contains(&b.name) => continue,
            Kept::Let(_, b, value) => {
                let mut value = placed_copy(value);
                crate::ccl::scope::rename_names_in_term(
                    &mut value,
                    &copies,
                    crate::ccl::Ids::Fresh,
                );
                let mut copy = b.duplicate();
                crate::ccl::scope::rename_names_in_type(
                    &mut copy.ty,
                    &copies,
                    crate::ccl::Ids::Fresh,
                );
                copy.name = Name::fresh_like(&b.name);
                copies.insert(b.name.clone(), copy.name.clone());
                lets.push(Kept::Let(None, copy, value));
            }
            Kept::Group(_) => unreachable!("only transparent lets enter the copy scope"),
        }
    }
    crate::ccl::scope::rename_names_in_term(body, &copies, crate::ccl::Ids::Fresh);
    let mut out = std::mem::take(body);
    for entry in lets.into_iter().rev() {
        out = entry.wrap(out);
    }
    *body = out;
}

/// The store applies projected changes to its committed base. Only the guarded
/// assignments travel in the decision slot. Observations travel separately.
pub(crate) fn lower_executable_writes(tree: &mut Expr) -> Result<(), String> {
    tree.fold_children_mut(Ok(()), |result, child| {
        result.and_then(|()| lower_executable_writes(child))
    })?;
    let TypedExprNode::Transact { writers, .. } = &mut tree.node else {
        return Ok(());
    };
    for writer in writers {
        if !has_places(&writer.body) {
            continue;
        }
        if select_writes(&mut writer.body, false).is_none() || has_places(&writer.body) {
            return Err(format!(
                "expected a projected assignment in the writer decision, got {}",
                symbolic(&writer.body)
            ));
        }
    }
    Ok(())
}

fn has_places(expr: &Expr) -> bool {
    matches!(expr.node, TypedExprNode::Builtin(Builtin::PlaceWrites)) || expr.any_child(has_places)
}
fn select_writes(expr: &mut Expr, writes: bool) -> Option<()> {
    use crate::ccl::F_WRITES;
    let domain = expr.ty.domain();
    match &mut expr.node {
        TypedExprNode::Let { body, .. } => {
            select_writes(body, writes)?;
            expr.ty = body.ty.clone();
        }
        TypedExprNode::Compose(steps) => {
            let last = steps.last_mut()?;
            select_writes(last, writes)?;
            expr.ty = Type::fun_like(&expr.ty, domain?, last.ty.codomain()?);
        }
        TypedExprNode::Apply { argument, function }
            if matches!(
                function.node,
                TypedExprNode::Builtin(Builtin::Zip | Builtin::Const)
            ) =>
        {
            select_writes(argument, writes)?;
            let result = if matches!(function.node, TypedExprNode::Builtin(Builtin::Zip)) {
                let Type::Record(fields) = &argument.ty else {
                    return None;
                };
                Type::record(
                    fields
                        .iter()
                        .map(|(k, t)| Some((k.clone(), t.codomain()?)))
                        .collect::<Option<_>>()?,
                )
            } else {
                argument.ty.clone()
            };
            expr.ty = Type::fun_like(&expr.ty, domain?, result);
            function.ty = Type::fun(argument.ty.clone(), expr.ty.clone());
        }
        TypedExprNode::Record(fields) => {
            for field in fields.iter_mut() {
                if !writes && field.label == F_WRITES {
                    select_writes(&mut field.value, true)?;
                } else if writes && has_places(&field.value) {
                    select_packet(&mut field.value)?;
                }
            }
            expr.ty = Type::record(
                fields
                    .iter()
                    .map(|f| (f.label.clone(), f.value.ty.clone()))
                    .collect(),
            );
        }
        _ => return None,
    }
    Some(())
}

// A constant slot applies the marker directly. A row-dependent slot
// composes the zipped snapshot and assignments with the same marker.
fn select_packet(slot: &mut Expr) -> Option<()> {
    let input = match &mut slot.node {
        TypedExprNode::Compose(steps) => {
            let [zip, marker] = steps.as_mut_slice() else {
                return None;
            };
            if !matches!(marker.node, TypedExprNode::Builtin(Builtin::PlaceWrites)) {
                return None;
            }
            zip
        }
        TypedExprNode::Apply { argument, function }
            if matches!(function.node, TypedExprNode::Builtin(Builtin::PlaceWrites)) =>
        {
            argument.as_mut()
        }
        _ => return None,
    };
    let pair = match &mut input.node {
        TypedExprNode::Apply { argument, function }
            if matches!(function.node, TypedExprNode::Builtin(Builtin::Zip)) =>
        {
            argument.as_mut()
        }
        _ => input,
    };
    let TypedExprNode::Tuple(pair) = &mut pair.node else {
        return None;
    };
    let [_, packet] = pair.as_mut_slice() else {
        return None;
    };
    *slot = std::mem::take(packet);
    Some(())
}

/// `e` with every transparent `let` whose binder nothing in its body reads, in a term or
/// in a type, replaced by its body.
fn drop_unread_lets(mut e: Expr) -> Expr {
    e.walk_children_mut(|c| *c = drop_unread_lets(std::mem::take(c)));
    match e.node {
        TypedExprNode::Let {
            ref binding,
            ref body,
            ..
        } if binding.transparency == BindingTransparency::Transparent
            && !reads(&binding.name, body) =>
        {
            let TypedExprNode::Let { body, .. } = e.node else {
                unreachable!("matched as a `let`")
            };
            *body
        }
        _ => e,
    }
}

/// Whether `e` reads `name` — in a term position or in a refinement predicate
/// riding one of its type slots, which is a read like any other for the purpose
/// of deciding whether a binding has to travel with it.
fn reads(name: &Name, e: &Expr) -> bool {
    let mut found = matches!(&e.node, TypedExprNode::Var(n) if n == name);
    e.walk_type_slots(|ty| found |= crate::ccl::subst::type_free_vars(ty).contains(name));
    found || e.any_child(|c| reads(name, c))
}

/// `pi ∧ path`: a path within a branch, `path`, put under the branch's first-match
/// predicate `pi`, collapsing a literal-`true` side to the other. A path reached on the
/// branch's own spine is `true`, so it becomes `pi`; a lone `true` arm's `pi` is `true`, so
/// the path stays `path`.
///
/// The conjunction is the value-`Case` `Case[pi → path; true → false]` rather than
/// `pi and path`, which evaluates `path` at every position: a nested guard may hold a partial
/// op its enclosing guard protects (`if i != 0: if 10 // i > 3: …`), and `path` holds the
/// branch's bindings it reads. `lambda_elim` compiles the `Case` to
/// `filter_values(pi) ≫ path ⧺ filter_values(¬pi) ≫ false`, so `path` is evaluated only
/// where `pi` holds, as the merged value's nested `Case` is.
fn conjoin_path(pi: &Expr, path: &Expr) -> Expr {
    if is_true_lit(pi) {
        return path.duplicate();
    }
    if is_true_lit(path) {
        return pi.duplicate();
    }
    Expr::new(TypedExprNode::Case {
        scrutinee: None,
        branches: vec![
            Branch {
                pattern: None,
                guard: pi.duplicate(),
                body: path.duplicate(),
            },
            Branch {
                pattern: None,
                guard: bool_lit(true),
                body: bool_lit(false),
            },
        ],
        refuted: Default::default(),
    })
    .with_ty(Type::Base(BaseType::Bool))
}

/// `written`'s paths gathered per variable, each the disjunction of the paths that variable
/// is written on, in the order each variable is first written.
fn per_variable(written: impl IntoIterator<Item = (Name, Expr)>) -> Vec<(Name, Expr)> {
    let mut grouped: Vec<(Name, Vec<Expr>)> = Vec::new();
    for (name, path) in written {
        match grouped.iter_mut().find(|(w, _)| *w == name) {
            Some((_, paths)) => paths.push(path),
            None => grouped.push((name, vec![path])),
        }
    }
    let bool_ty = Type::Base(BaseType::Bool);
    grouped
        .into_iter()
        .map(|(name, paths)| {
            let path = crate::ccl::ccl_utils::disjoin(paths, false, &bool_ty);
            (name, path)
        })
        .collect()
}

/// The literal `b`.
fn bool_lit(b: bool) -> Expr {
    Expr::new(TypedExprNode::Lit(Lit::Bool(b))).with_ty(Type::Base(BaseType::Bool))
}

/// Whether `e` is the literal `true`.
fn is_true_lit(e: &Expr) -> bool {
    matches!(&e.node, TypedExprNode::Lit(Lit::Bool(true)))
}

/// Rename every use of `from` (bare `Var`s and `MutWrite` targets) to `to`,
/// **preserving recorded types** — `Subst::rename` materializes renamed
/// variables with `Hole` types (it serves pre-inference transports), which
/// would strand residue on the fully-typed tree the phase rewrites. `from`
/// is a post-uniquify unique name, so nothing shadows it.
fn rename_uses(e: &mut Expr, from: &Name, to: &Name) {
    match &mut e.node {
        TypedExprNode::Var(n) if n == from => *n = to.clone(),
        TypedExprNode::MutWrite {
            place:
                Place {
                    root: PlaceRoot::Binding(name),
                    ..
                },
            ..
        } if name == from => *name = to.clone(),
        _ => {}
    }
    e.walk_children_mut(|c| rename_uses(c, from, to));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::BaseType;
    use crate::ccl::provenance::NodeId;

    /// The integer literal `n`, typed by inference.
    fn typed_literal(n: i64) -> Expr {
        let mut value = Expr::lit(Lit::int(n));
        crate::ccl::infer::infer(
            &mut value,
            &mut crate::ccl::infer::TypeInferenceContext::with_instances(
                crate::ccl::lower::std_instances(),
            ),
        )
        .expect("type a literal");
        value
    }

    /// `{Int | __elem > bound}`.
    fn row_above(bound: &Name) -> Type {
        let int = Type::Base(BaseType::Int);
        let predicate = Expr::binop(
            tvar(&Name::elem(), int.clone()),
            crate::ccl::BinOpKind::Compare(crate::ccl::CompareKind::Greater),
            tvar(bound, int.clone()),
        )
        .with_ty(Type::Base(BaseType::Bool));
        Type::refined_one(int, crate::ccl::Refinement::born(Rc::new(predicate)))
    }

    #[test]
    fn an_inner_writer_copies_a_binding_once_for_all_reads_and_renames_its_type() {
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let int = Type::Base(BaseType::Int);
        let row = row_above(&x);
        let scope = [
            Kept::Let(None, binding(x.clone(), int), typed_literal(1)),
            Kept::Let(
                None,
                binding(y.clone(), row.clone()),
                typed_literal(2).with_ty(row.clone()),
            ),
        ];
        let mut pair = Expr::tuple(vec![tvar(&y, row.clone()), tvar(&y, row)]);
        copy_bindings_into(&mut pair, &scope, &Type::Base(BaseType::Unit));
        let TypedExprNode::Let {
            binding: first,
            body,
            ..
        } = &pair.node
        else {
            panic!("missing x")
        };
        let TypedExprNode::Let {
            binding: second,
            body,
            ..
        } = &body.node
        else {
            panic!("missing y")
        };
        assert_ne!(first.name, x);
        assert_ne!(second.name, y);
        assert_eq!(second.ty, row_above(&first.name));
        assert_eq!(crate::ccl::ccl_utils::count_free(&second.name, body), 2);
        assert!(!reads(&x, &pair) && !reads(&y, &pair));
    }

    /// The parameter and every copy of its type in the writer's body must
    /// refer to the same bound, even when the writer also reads that bound.
    #[test]
    fn an_inner_writer_reads_its_domain_bound_where_it_was_defined() {
        let x = Name::fresh("x");
        let i = Name::fresh("i");
        let row = row_above(&x);
        let int = Type::Base(BaseType::Int);
        let scope = [Kept::Let(
            None,
            binding(x.clone(), int.clone()),
            typed_literal(1),
        )];
        let mut body = Expr::tuple(vec![tvar(&i, row.clone()), tvar(&x, int.clone())]);
        copy_bindings_into(
            &mut body,
            &scope,
            &Type::fun(row.clone(), Type::tuple(vec![row, int])),
        );
        assert!(matches!(body.node, TypedExprNode::Tuple(_)));
    }

    /// A writer copies the value whose refinement reads the earlier history. The refinement
    /// continues to name the enclosing binding, even when it is the only read of that binding.
    #[test]
    fn an_inner_writer_keeps_the_history_its_copied_type_reads_in_scope() {
        let history = Name::fresh("history");
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let int = Type::Base(BaseType::Int);
        let row = row_above(&x);
        let previous = Expr::letrec(
            vec![(binding(history.clone(), int.clone()), typed_literal(1))],
            tvar(&history, int.clone()),
        )
        .with_ty(int.clone());
        let writer = Expr::lambda(
            Name::fresh("position"),
            Occurrence::mint(),
            int.clone(),
            Expr::binop(
                tvar(&y, row.clone()),
                crate::ccl::BinOpKind::Compare(crate::ccl::CompareKind::Greater),
                typed_literal(0),
            )
            .with_ty(Type::Base(BaseType::Bool)),
        );
        let mut inner = Expr::let_in(
            binding(x.clone(), int),
            previous,
            Expr::let_in(
                binding(y.clone(), row.clone()),
                typed_literal(2).with_ty(row.clone()),
                writer,
            ),
        );
        copy_into_inner_writers(&mut inner, &mut Vec::new(), true);
        let inner = drop_unread_lets(inner);
        let TypedExprNode::Let {
            binding: outer,
            body,
            ..
        } = &inner.node
        else {
            panic!("missing earlier history")
        };
        assert_eq!(outer.name, x);
        let TypedExprNode::Lambda { body, .. } = &body.node else {
            panic!("missing writer")
        };
        let TypedExprNode::Let {
            binding: copy,
            body,
            ..
        } = &body.node
        else {
            panic!("missing copy")
        };
        assert_ne!(copy.name, y);
        assert_eq!(copy.ty, row);
        assert!(reads(&copy.name, body));
        assert!(reads(&x, body));
        assert!(!reads(&y, body));
    }

    #[test]
    fn closing_a_feed_transports_a_binding_read_only_by_its_row() {
        let name = Name::fresh("bound");
        let int = Type::Base(BaseType::Int);
        let fed_value = typed_literal(9);
        let fed_value_type = fed_value.ty.clone();
        let mut value = FeedValue::new(fed_value, row_above(&name));
        close_in_place(
            &mut value,
            &[Kept::Let(
                None,
                binding(name.clone(), int),
                typed_literal(0),
            )],
        );
        assert!(!crate::ccl::subst::type_free_vars(&value.row).contains(&name));
        assert!(!value.row.refinements().is_empty());
        assert_eq!(value.value.ty, fed_value_type);
        assert_ne!(value.value.ty, value.row);
    }

    /// A fed value reading the binding twice keeps it as a `let` under a fresh name, and the row
    /// is lifted past that `let`.
    #[test]
    fn closing_a_feed_keeps_a_binding_its_fed_value_reads_twice() {
        let name = Name::fresh("bound");
        let int = Type::Base(BaseType::Int);
        let read = tvar(&name, int.clone());
        let fed_value = Expr::binop(
            read.duplicate(),
            crate::ccl::BinOpKind::Arithmetic(crate::ccl::ArithmeticKind::Add),
            read,
        )
        .with_ty(int.clone());
        let mut value = FeedValue::new(fed_value, row_above(&name));
        close_in_place(
            &mut value,
            &[Kept::Let(
                None,
                binding(name.clone(), int),
                typed_literal(0),
            )],
        );
        let TypedExprNode::Let {
            binding: fresh,
            body,
            ..
        } = &value.value.node
        else {
            panic!(
                "the fed value stays under its `let`: {}",
                symbolic(&value.value)
            )
        };
        assert_ne!(fresh.name, name);
        assert_eq!(crate::ccl::ccl_utils::count_free(&fresh.name, body), 2);
        let row_reads = crate::ccl::subst::type_free_vars(&value.row);
        assert!(
            !row_reads.contains(&name) && !row_reads.contains(&fresh.name),
            "the row is lifted past the `let`: {}",
            value.row
        );
        assert!(!value.row.refinements().is_empty());
    }

    /// Whether any *binder slot* still carries a mutable history.
    ///
    /// Deliberately independent of [`contains_mut_type`]: the post-condition and
    /// the erasure share one walk, so a slot that walk misses is a slot the
    /// post-condition cannot report. A guard has to enumerate the slot itself or
    /// it inherits the same blind spot.
    fn binder_ty_has_mut(expr: &Expr) -> bool {
        let mut found = false;
        expr.walk_binders(|b| found |= ty_has_mut(&b.ty));
        found || expr.any_child(binder_ty_has_mut)
    }

    /// A mutable variable's history rides the **binder's `ty`** — that is what a `MutDecl`
    /// binder is bound at — so the phase's erasure has to reach that slot, not just
    /// the node `ty` slots a bottom-up walk visits.
    ///
    /// Checked on the slot rather than argued from the walk: a binder `ty` is
    /// unreachable by `walk_children`, which is exactly the shape of blind spot the
    /// erasure could acquire silently.
    #[test]
    fn phase_erases_mut_from_a_binder_ty() {
        let (tree, _, _) = direct_mirror_sum();
        assert!(
            binder_ty_has_mut(&tree),
            "sanity: the mutable variable introduction is bound at its history"
        );

        let out = run(tree, None);

        assert!(
            !binder_ty_has_mut(&out),
            "a history survived on a binder slot: {}",
            symbolic(&out)
        );
    }

    /// Build the typed direct-mirror tree for
    /// `x := 0; for i in [1,2,3]: x += i; x` as lowering + inference
    /// leave it: `let x = 0 in ExprStmt(For{i, [1,2,3], x := x+i}, x)`.
    fn direct_mirror_sum() -> (Expr, Name, Name) {
        mirror_sum_writing(1)
    }

    /// [`direct_mirror_sum`] with the body's `x += i` repeated `writes` times, so
    /// the loop has one accumulating variable holding several write statements.
    fn mirror_sum_writing(writes: usize) -> (Expr, Name, Name) {
        let int = Type::Base(BaseType::Int);
        let list_ty = Type::data_fun(Type::UIntRange(3), int.clone());
        let x = Name::fresh("x");
        let i = Name::fresh("i");

        let mut list = Expr::new(TypedExprNode::List(
            [1, 2, 3]
                .iter()
                .map(|n| {
                    let mut l = Expr::new(TypedExprNode::Lit(Lit::int(*n)));
                    l.ty = int.clone();
                    l
                })
                .collect(),
        ));
        list.ty = list_ty;

        let mut unit = Expr::new(TypedExprNode::Lit(Lit::Unit));
        unit.ty = Type::Base(BaseType::Unit);
        let mut body = unit;
        for _ in 0..writes {
            let mut sum = Expr::new(TypedExprNode::BinOp {
                left: Box::new(tvar(&x, int.clone())),
                op: crate::ccl::BinOpKind::Arithmetic(crate::ccl::ArithmeticKind::Add),
                right: Box::new(tvar(&i, int.clone())),
                obligation: Default::default(),
            });
            sum.ty = int.clone();
            let mut write = Expr::mut_write(x.clone(), Occurrence::mint(), sum);
            write.ty = Type::Base(BaseType::Unit);
            body = Expr::expr_stmt(write, body);
            body.ty = Type::Base(BaseType::Unit);
        }

        let mut for_node = Expr::new(TypedExprNode::For {
            position: Box::new(Name::fresh("pos")),
            target: TypedBinding {
                parameter_mode: Default::default(),
                name: i.clone(),
                occurrence: Occurrence::mint(),
                ty: int.clone(),
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                site: None,
            },
            iter: Box::new(list),
            body: Box::new(body),
        });
        for_node.ty = Type::Base(BaseType::Unit);

        let mut stmt = Expr::expr_stmt(for_node, tvar(&x, int.clone()));
        stmt.ty = int.clone();
        let mut init = Expr::new(TypedExprNode::Lit(Lit::int(0)));
        init.ty = int.clone();
        // The accumulator is a mutable variable *introduction*, so it is a `MutDecl` bound
        // at its history — the shape lowering produces. Building it as a plain
        // `let` would drive the phase from a tree inference cannot emit
        // (`debug_assert_no_mut_var_let`), and would leave the binder slot the
        // erasure has to reach carrying no history at all.
        let mut tree = Expr::mut_decl(
            x.clone(),
            Occurrence::mint(),
            Type::mutable(Type::Hole, int.clone()),
            init,
            stmt,
        );
        tree.ty = int;
        (tree, x, i)
    }

    /// The phase turns the loop into a causal letrec: the history binding
    /// causal by `get_prev_seq`, the trailing read a `final_read` of the history,
    /// and no marker residue.
    #[test]
    fn phase_emits_causal_letrec() {
        let (tree, _, _) = direct_mirror_sum();
        let out = run(tree, None);
        let s = symbolic(&out);
        assert!(s.contains("letrec"), "should emit a letrec: {s}");
        assert!(s.contains("get_prev_seq"), "recursion must be causal: {s}");
        assert!(
            s.contains("▷ final_read") && !s.contains("final_or_default"),
            "trailing read must sample the final value: {s}"
        );
        assert!(!contains_marker(&out), "no For/MutWrite residue: {s}");
    }

    /// Recognition lowers the group onto the domain-parameterized `Transact`
    /// node: `let __hist = transact (x = x) { [x]⇒[x] over … do λ __p → …
    /// (writes: (x: `fired(…))) } in __hist.x ▷ final_read``, with
    /// the key `init` read from the pre-loop binding and each accumulator read
    /// rewritten to a history-record projection.
    #[test]
    fn recognition_builds_the_transact() {
        let (tree, _, _) = direct_mirror_sum();
        // Recognition consumes the point-free normal form, so run the elim
        // (+simplify) pass between the phase and the recognizer, as the
        // pipeline does.
        let elim = crate::ccl::lambda_elim::run(run(tree, None)).expect("lambda elimination");
        let out = crate::ccl::planning::plan_loops(elim);
        let s = symbolic(&out);
        assert!(!s.contains("letrec"), "letrec must be consumed: {s}");
        assert!(!s.contains("get_prev_seq"), "guard must be consumed: {s}");
        assert!(!s.contains("loop"), "the Loop node is retired: {s}");
        assert!(s.contains("transact"), "should build a Transact: {s}");
        assert!(
            s.contains("variant_wrap(`fired)") && s.contains("writes:") && !s.contains("`abort"),
            "writer body must terminate in a `(writes: (x: `fired(…)))` decision: {s}"
        );
        assert!(
            s.contains("__hist.x ▷ final_read"),
            "trailing read must sample the history record's key: {s}"
        );
    }

    /// RT-4b: the `flatten_spine` bare-writer arm — `Let(x, MutWrite(..), k)` (a
    /// value-position writer whose body is a bare write, e.g. an inlined
    /// `y = bump(c)`) — carries the input write's NodeId onto the repositioned
    /// write rather than minting a fresh one. This is the preserve-id fix: a mint
    /// would sever the write's source span and could duplicate the id.
    ///
    /// Unit-test form at the letrec boundary (the plan's RT-4b fallback): the
    /// bare-writer `MutWrite` is consumed by the loop rewrite and does not survive
    /// into `post_channelize_ir` as a span-indexable `MutWrite`, so id preservation
    /// through the phase is asserted directly here.
    #[test]
    fn flatten_spine_bare_writer_preserves_id() {
        let int = Type::Base(BaseType::Int);
        let c = Name::fresh("c");
        let x = Name::fresh("x");

        // The bare write `c := 1`.
        let mut one = Expr::new(TypedExprNode::Lit(Lit::int(1)));
        one.ty = int.clone();
        let mut write = Expr::mut_write(c, Occurrence::mint(), one);
        write.ty = Type::Base(BaseType::Unit);
        let write_id = write.node_id();

        // `let x = (c := 1) in x` — the value-position bare-writer shape.
        let tree = Expr::let_bind(
            x.clone(),
            Occurrence::mint(),
            write,
            tvar(&x, Type::Base(BaseType::Unit)),
        );

        let out = flatten_spine(tree, Spine::OutsideLoops);

        // Find the (single) MutWrite in the output and assert its id is preserved.
        fn find_mut_write(e: &Expr) -> Option<NodeId> {
            if matches!(e.node, TypedExprNode::MutWrite { .. }) {
                return Some(e.node_id());
            }
            let mut found = None;
            e.walk_children(|c| found = found.or_else(|| find_mut_write(c)));
            found
        }
        let out_id = find_mut_write(&out).expect("the write survives flatten_spine");
        assert_eq!(
            out_id, write_id,
            "flatten_spine must carry the bare writer's NodeId (preserve, not mint)"
        );
        // Assert through the real checker rather than a local copy of its walk:
        // uniqueness within a tree is one invariant with one implementation.
        crate::ccl::context::check_unique_node_ids(&out, "flatten_spine");
    }

    /// **An accumulator's cross-domain view is recorded against the statement
    /// that writes it, not against the recording its caller holds.**
    /// [`InductionFold::acc_view`] is called from
    /// `transact_phase::fold_cross_domain_loops`, which has
    /// `transact.cross_domain_fold` open on the *loop* statement — so a view
    /// minted with no recording of its own resolves to the loop, and the write
    /// that produced the accumulator answers with nothing about the stream a
    /// transaction reads it through. The nested recording is what splits it, the
    /// same rule the slot machinery follows (`src/ccl/design/provenance.md`,
    /// "Where to open a recording").
    ///
    /// Asserted here rather than through a compiled program because the products
    /// are five nodes of a shape the fold also builds for the trailing final read
    /// — reachable in a pane pair, indistinguishable from their neighbours once
    /// there. The parent of a mint is what changed, so the parent is what this
    /// reads.
    #[test]
    fn a_cross_domain_view_is_recorded_against_the_write_statement() {
        use crate::ccl::context::Phase;
        use crate::ccl::provenance::{PhaseScope, TableSession};

        let (tree, ..) = direct_mirror_sum();
        let declared = Declared::of(&tree, None);
        let TypedExprNode::MutDecl { body: stmt, .. } = tree.node else {
            unreachable!("`direct_mirror_sum` is a `MutDecl`")
        };
        let loop_stmt_id = stmt.node_id();
        let TypedExprNode::ExprStmt { expr: effect, .. } = stmt.node else {
            unreachable!("the introduction's body is the loop statement")
        };
        let TypedExprNode::For {
            position,
            target,
            iter,
            body,
        } = effect.node
        else {
            unreachable!("the statement's effect is the loop")
        };
        // The write statement inside the loop body, and the marker that is its
        // effect — the two nodes the recording names and blames.
        let write_stmt_id = body.node_id();
        let TypedExprNode::ExprStmt { expr: write, .. } = &body.node else {
            unreachable!("the loop body is one write statement")
        };
        let write_id = write.node_id();

        let session = TableSession::install();
        let view_ids = {
            let _scope = PhaseScope::enter(Phase::Transact);
            // The recording the transaction phase holds across the call, named on
            // the loop statement. Without one the mints would land nowhere and the
            // assertion below would pass for the wrong reason.
            let _enclosing = provenance::enter(
                loop_stmt_id,
                "transact.cross_domain_fold",
                provenance::Nature::Expansion,
            );
            let fold = fold_induction_loop(&position, &target, &iter, *body, &declared);
            let view = fold.acc_view(0);
            let mut ids = Vec::new();
            fn collect(e: &Expr, out: &mut Vec<NodeId>) {
                out.push(e.node_id());
                e.walk_children(|c| collect(c, out));
            }
            collect(&view, &mut ids);
            ids
        };
        let table = session.into_table();

        assert!(!view_ids.is_empty(), "the view is a tree of minted nodes");
        for id in view_ids {
            assert_eq!(
                table.parents(id),
                [write_stmt_id],
                "a view node descends from the write statement, not from {loop_stmt_id:?}",
            );
            assert_eq!(
                table.blame(id),
                [write_id],
                "and blames the `MutWrite`, so either node answers with it",
            );
            assert_eq!(
                table.tag(id).map(|t| t.label),
                Some(ACCUMULATOR_LABEL),
                "under the accumulator's own label",
            );
        }
    }
    /// **Every write to an accumulating variable answers with its slot's
    /// products.** The slot belongs to the variable, so a body that writes it
    /// twice records the products against the first write and blames the second.
    /// Only the first is ancestry: a later write's value becomes a binding of the
    /// writer body ([`WriterWalk`]) rather than a product of the slot. Blame is the
    /// relation for a node a product is about rather than descended from
    /// (`src/ccl/design/provenance.md`, "Where to open a recording").
    #[test]
    fn a_repeat_write_blames_the_slot_it_shares() {
        use crate::ccl::context::Phase;
        use crate::ccl::provenance::{PhaseScope, TableSession};

        let (tree, ..) = mirror_sum_writing(2);
        let declared = Declared::of(&tree, None);
        let TypedExprNode::MutDecl { body: stmt, .. } = tree.node else {
            unreachable!("`mirror_sum_writing` is a `MutDecl`")
        };
        let loop_stmt_id = stmt.node_id();
        let TypedExprNode::ExprStmt { expr: effect, .. } = stmt.node else {
            unreachable!("the introduction's body is the loop statement")
        };
        let TypedExprNode::For {
            position,
            target,
            iter,
            body,
        } = effect.node
        else {
            unreachable!("the statement's effect is the loop")
        };
        // Both write statements, in spine order — the order `collect_writes`
        // walks, so the first is the one the recording names.
        let TypedExprNode::ExprStmt {
            expr: first_write,
            body: rest,
        } = &body.node
        else {
            unreachable!("the loop body is a write statement")
        };
        let (first_stmt_id, first_write_id) = (body.node_id(), first_write.node_id());
        let TypedExprNode::ExprStmt {
            expr: second_write, ..
        } = &rest.node
        else {
            unreachable!("the loop body's second statement is the repeat write")
        };
        let (second_stmt_id, second_write_id) = (rest.node_id(), second_write.node_id());

        let session = TableSession::install();
        let view_ids = {
            let _scope = PhaseScope::enter(Phase::Transact);
            let _enclosing = provenance::enter(
                loop_stmt_id,
                "transact.cross_domain_fold",
                provenance::Nature::Expansion,
            );
            let fold = fold_induction_loop(&position, &target, &iter, *body, &declared);
            assert_eq!(fold.accs.len(), 1, "two writes to one variable is one slot");
            assert_eq!(
                fold.accs[0].writes.len(),
                2,
                "and the variable holds both write statements"
            );
            let view = fold.acc_view(0);
            let mut ids = Vec::new();
            fn collect(e: &Expr, out: &mut Vec<NodeId>) {
                out.push(e.node_id());
                e.walk_children(|c| collect(c, out));
            }
            collect(&view, &mut ids);
            ids
        };
        let table = session.into_table();

        assert!(!view_ids.is_empty(), "the view is a tree of minted nodes");
        for id in view_ids {
            assert_eq!(
                table.parents(id),
                [first_stmt_id],
                "a view node descends from the first write statement alone",
            );
            assert_eq!(
                table.blame(id),
                [first_write_id, second_stmt_id, second_write_id],
                "and blames the first write's marker and both of the second's nodes",
            );
        }
    }

    /// A literal-`true` side of `pi ∧ path` collapses to the other side, and two guards
    /// conjoin as a `Case` that reads the second only where the first holds.
    #[test]
    #[should_panic(expected = "a held tap fires exactly on the paths that write the variable")]
    fn an_idle_tap_on_a_writing_path_is_invalid() {
        check_write_tap(
            &crate::ccl::ccl_utils::tap_idle(Type::Base(BaseType::Int)),
            true,
            None,
        );
    }

    #[test]
    fn conjoin_path_collapses_true_side() {
        let bool_ty = Type::Base(BaseType::Bool);
        let t = Expr::lit(Lit::Bool(true)).with_ty(bool_ty.clone());
        let (g_name, h_name) = (Name::fresh("g"), Name::fresh("h"));
        let g = tvar(&g_name, bool_ty.clone());
        let h = tvar(&h_name, bool_ty);
        let is_var = |e: &Expr, name: &Name| matches!(&e.node, TypedExprNode::Var(n) if n == name);
        assert!(is_var(&conjoin_path(&t, &g), &g_name));
        assert!(is_var(&conjoin_path(&h, &t), &h_name));
        let both = conjoin_path(&g, &h);
        assert!(matches!(
            &both.node,
            TypedExprNode::Case { scrutinee: None, branches , .. }
                if matches!(branches.as_slice(), [first, rest]
                    if is_var(&first.guard, &g_name)
                        && is_var(&first.body, &h_name)
                        && is_true_lit(&rest.guard)
                        && matches!(rest.body.node, TypedExprNode::Lit(Lit::Bool(false))))
        ));
    }

    /// `{Int | 𝑝}` for a predicate standing for `tag`. Only which tags two types share matters.
    fn int_refined(tag: &str) -> Type {
        Type::refined_one(
            Type::Base(BaseType::Int),
            crate::ccl::Refinement::born(Rc::new(
                Expr::var(Name::from(tag)).with_ty(Type::Base(BaseType::Bool)),
            )),
        )
    }

    /// The join keeps a refinement every incoming value carries at a component, at whatever depth
    /// of tuple or record it stands, and drops one the values disagree on.
    #[test]
    fn joined_ty_keeps_the_refinements_shared_at_each_component() {
        let value = |first: &str, field: &str| {
            Type::refined_one(
                Type::Tuple(vec![
                    Type::Tuple(vec![int_refined(first), int_refined("shared")]),
                    Type::Record(vec![
                        ("a".into(), int_refined(field)),
                        ("b".into(), int_refined("shared")),
                    ]),
                ]),
                crate::ccl::Refinement::born(Rc::new(
                    Expr::var(Name::from("outer")).with_ty(Type::Base(BaseType::Bool)),
                )),
            )
        };
        let expected = Type::refined_one(
            Type::Tuple(vec![
                Type::Tuple(vec![Type::Base(BaseType::Int), int_refined("shared")]),
                Type::Record(vec![
                    ("a".into(), Type::Base(BaseType::Int)),
                    ("b".into(), int_refined("shared")),
                ]),
            ]),
            crate::ccl::Refinement::born(Rc::new(
                Expr::var(Name::from("outer")).with_ty(Type::Base(BaseType::Bool)),
            )),
        );
        assert_eq!(
            joined_ty([&value("one", "one"), &value("two", "two")]),
            expected
        );
    }
}
