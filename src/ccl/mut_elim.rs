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

mod cut;

use crate::ccl::Label;
use crate::ccl::Occurrence;
use crate::ccl::RecordEntry;
use crate::ccl::feed_nest::FeedValue;
use crate::ccl::infer::solver::Closed;
use crate::ccl::place::{Place, PlaceRoot};
use std::cell::RefCell;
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
    provenance::{self, Located, NodeId, RecordingGuard, RewriteLabel},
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

    /// The statement's marker: the `Feed` of a feed, the loop of an inner loop's feed.
    pub(crate) fn effect(self) -> NodeId {
        self.effect
    }

    /// Open a recording over what this statement became.
    ///
    /// The marker is blamed only when it is a node beside the named one. A site
    /// that fell back to the marker for both (see [`collect_writes_in`]) would
    /// otherwise put one pair in both the ancestry and the blame relation,
    /// which says nothing the ancestry edge does not already say.
    pub(crate) fn enter(self, label: RewriteLabel, nature: provenance::Nature) -> RecordingGuard {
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
    /// A variable's later writes use this: the slot belongs to the variable, and its first
    /// write's recording names it ([`AccumulatorVariable::enter`]).
    fn blamed_in(self, g: &RecordingGuard) {
        g.blame(&[self.expr_stmt, self.effect]);
    }
}

/// Rewrite every direct-mirror loop in `expr` into a causal `LetRec`.
/// Trees without `For` nodes pass through untouched. Panics on malformed
/// marker shapes — lowering guarantees them, so a violation is a compiler
/// bug, not a user error.
///
/// # Errors
///
/// A loop the rewrite does not compile yet ([`Declared::gaps`]), which is a gap in the compiler
/// rather than a refusal of the program.
pub fn run(expr: Expr) -> Result<Expr, Located<String>> {
    let expr = put_writes_on_spines(expr);
    assert_writes_on_spines(&expr, Spine::OutsideLoops);
    let mut declared = Declared::of(&expr);
    let mut out = rewrite(expr, &mut declared);
    // The program is refused at a dropped loop, so no later pass reads the tree.
    if let Some(gap) = declared.gaps.borrow_mut().drain(..).next() {
        return Err(gap);
    }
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
    Ok(out)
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

/// Whether `e` holds a loop or a mutable variable's declaration, which this phase eliminates
/// whatever they do.
fn holds_state(e: &Expr) -> bool {
    matches!(
        e.node,
        TypedExprNode::For { .. } | TypedExprNode::MutDecl { .. }
    ) || e.any_child(holds_state)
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
/// which slots exist, and over the same refinement predicates. A `Feed` history is *not*
/// the phase's concern (it is erased later by `channelize`), so only
/// [`HistoryKind::Overwrite`] counts here.
fn contains_mut_type(expr: &Expr) -> bool {
    contains_mut_type_in(expr, &mut HashSet::new())
}

fn contains_mut_type_in(expr: &Expr, visited: &mut HashSet<crate::ccl::ty::PredicateId>) -> bool {
    let mut here = false;
    expr.walk_type_slots(|t| here |= here || slot_has_mut(t, visited));
    expr.walk_children(|c| here |= here || contains_mut_type_in(c, visited));
    here
}

/// Whether one type slot holds a history, in its structure or in a refinement predicate
/// [`erase_mut`] erases.
fn slot_has_mut(ty: &Type, visited: &mut HashSet<crate::ccl::ty::PredicateId>) -> bool {
    let mut found = ty_has_mut(ty);
    crate::ccl::ccl_utils::walk_refined_predicates(ty, visited, &mut |pred, visited| {
        found |= !found && erases_histories(pred) && contains_mut_type_in(pred, visited);
    });
    found
}

/// Whether [`erase_mut`] erases the histories in `pred`, a refinement predicate: it holds no loop
/// or mutable variable, and every mutable variable it reads, it binds. A predicate in source form
/// keeps its histories until the lift runs this phase on it. A read of a mutable variable bound
/// outside the predicate is a mutable reference inside a type, which no recurrence this phase
/// builds rewrites, so it keeps its history for the strict check to report.
fn erases_histories(pred: &Expr) -> bool {
    fn reads_outside(e: &Expr, free: &std::collections::BTreeSet<Name>) -> bool {
        let mut found =
            matches!(&e.node, TypedExprNode::Var(n) if free.contains(n) && ty_has_mut(&e.ty));
        e.walk_children(|c| found |= !found && reads_outside(c, free));
        found
    }
    !holds_mutation(pred) && !reads_outside(pred, &crate::ccl::ccl_utils::free_names(pred))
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
///
/// A slot's refinement predicates are part of it, where the histories they hold are their own
/// ([`erases_histories`]). The writer walk discharges a binder's value whole into the types that
/// read it, and a value whose loop folded under a lambda binds that loop's seed at the history
/// ([`fold_loops_under_lambdas`]).
fn erase_mut(expr: &mut Expr) {
    erase_mut_in(expr, &crate::ccl::ccl_utils::PredMemo::default());
}

fn erase_mut_in(expr: &mut Expr, predicates: &crate::ccl::ccl_utils::PredMemo<()>) {
    expr.walk_type_slots_mut(|ty| {
        erase_mut_in_type(ty);
        crate::ccl::ccl_utils::walk_refined_predicates_mut(
            ty,
            predicates,
            &(),
            &mut |pred, memo| {
                if !erases_histories(pred) || !contains_mut_type(pred) {
                    return false;
                }
                erase_mut_in(pred, memo);
                true
            },
        );
    });
    expr.walk_children_mut(|c| erase_mut_in(c, predicates));
}

/// Whether `e`'s term holds a form this phase eliminates: a `For`, a `MutDecl` or a `MutWrite`.
/// Refinement predicates in type slots are not searched.
pub(crate) fn holds_mutation(e: &Expr) -> bool {
    matches!(
        e.node,
        TypedExprNode::For { .. } | TypedExprNode::MutWrite { .. } | TypedExprNode::MutDecl { .. }
    ) || e.any_child(holds_mutation)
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
/// A lambda's body is not a loop body's spine even inside one: a loop with no accumulator nested
/// in a loop body is a lambda whose feeds `channelize` takes, and [`step_feeds`] flattens that step's
/// spine as a loop body's when `channelize` reads it.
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

/// Whether evaluating `e` declares a mutable variable or runs a loop off every spine: a `MutDecl`
/// or a `For` that no lambda and no `with begin():` block in `e` holds, or a `Case` holding one
/// ([`is_writing_case`]). A lambda's body and a block are spines of their own, and the phase
/// merges a writing `Case` where it is bound. A value holding one is a block whose state the
/// phase eliminates only on a spine, so [`flatten_spine`] binds it there, as it lifts a write.
///
/// Kept apart from [`Spine::performs`], which a branch's test reads ([`some_branch_writes`]): a
/// branch that declares a variable and writes only it writes nothing outside it.
fn declares_state(e: &Expr) -> bool {
    match &e.node {
        TypedExprNode::MutDecl { .. } | TypedExprNode::For { .. } => true,
        TypedExprNode::Lambda { .. } | TypedExprNode::Begin { .. } => false,
        TypedExprNode::Case { .. } if holds_state(e) => true,
        _ => e.any_child(declares_state),
    }
}

/// Whether `e` binds a name or sequences statements, which [`take_declaring_operand`] does not
/// descend through.
fn sequences(e: &Expr) -> bool {
    matches!(
        e.node,
        TypedExprNode::MutDecl { .. }
            | TypedExprNode::For { .. }
            | TypedExprNode::Let { .. }
            | TypedExprNode::LetRec { .. }
            | TypedExprNode::ExprStmt { .. }
            | TypedExprNode::Case { .. }
            | TypedExprNode::Lambda { .. }
            | TypedExprNode::Begin { .. }
    )
}

/// Bind the first operand of the value `e` that declares state ([`declares_state`]) to a fresh
/// name, put the name in its place, and return the binding with the operand. The walk descends
/// through operands only: it stops at every node that binds a name or sequences statements, so
/// the operand reads no binder of `e` and the binding can stand ahead of `e`. `e` does nothing
/// but compute ([`Spine::performs`]), so evaluating the operand first changes nothing it denotes.
///
/// Inlining moves an A-normalization temp's definiens into the operand that reads it once
/// (`crate::ccl::inline`, "inline.anf_temp"), and a callee's body that declares a variable of
/// its own does nothing outside it, so `total += g(k)` reaches this phase as
/// `total := total + (n := 0 in …)`. [`flatten_spine`] lifts the bound operand onto the spine.
/// `None` where no operand declares state.
fn take_declaring_operand(e: &mut Expr) -> Option<(TypedBinding, Expr)> {
    if sequences(e) {
        return None;
    }
    let mut taken = None;
    e.map_children(|mut child| {
        if taken.is_some() || !declares_state(&child) {
            return child;
        }
        if !sequences(&child) {
            taken = take_declaring_operand(&mut child);
            return child;
        }
        let name = Name::fresh("__slot");
        let ty = child.ty.clone();
        taken = Some((binding(name.clone(), ty.clone()), child));
        tvar(&name, ty)
    });
    // The operand moved out from under `e`, and what it did with it.
    if taken.is_some() {
        e.absorb_children_capabilities();
    }
    taken
}

/// Whether some branch of a `Case` writes a mutable variable: the test for the rewrites of a
/// writing `Case` outside a writer body ([`push_binding_into_case`],
/// [`put_case_in_top_position`], [`splice_branch_value`]).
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
                br.body = splice_branch_value(name, body, placed_copy(&cont));
            }
            let ty = branches
                .first()
                .map_or_else(|| branch.ty.clone(), |b| b.body.ty.clone());
            // The branches now do what the continuation does as well.
            Expr {
                node: TypedExprNode::Case {
                    scrutinee,
                    branches,
                    refuted,
                },
                ty,
                ..branch
            }
            .absorbing_children_capabilities()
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
        // The declaration now holds the continuation, and does what it does.
        decl.absorb_children_capabilities();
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
            let mut writer_body = writer_body;
            if let Some((slot, value)) = take_declaring_operand(&mut writer_body) {
                return Expr::let_in(slot, value, Expr::let_in(binding, writer_body, body));
            }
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
/// **Not applied inside a writer body**, as [`put_case_in_top_position`] is not:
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

/// A copy of the continuation `cont` for one branch, binding names of its own: each branch is a
/// second place for every binder `cont` holds (`src/ccl/design/type-inference.md`, "Every binder
/// is bound in one place").
fn placed_copy(cont: &Expr) -> Expr {
    let mut copy = cont.duplicate();
    crate::ccl::scope::freshen_bound_names(&mut copy, crate::ccl::Ids::Fresh);
    copy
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
        br.body = splice_branch_value(name, branch_body, placed_copy(&cont));
    }
    case.ty = cont.ty.clone();
    // The branches now do what the continuation does as well.
    case.absorb_children_capabilities();
    if matches!(case.ty, Type::Base(BaseType::Unit)) {
        Expr::expr_stmt(case, unit_expr())
    } else {
        case
    }
}

/// Put a statement-position `Case` whose branches write in the top position
/// ([`in_top_position`]; `src/ccl/design/mutability.md`, "The top position"), with the
/// statements after it outside.
///
/// `if p: acc += e else: acc += f` lowers to `Case[…]; rest`. In the top position the `Case` is
/// a loop body, where [`WriterWalk`] merges its branches' writes into one decision and the
/// writes leave the loop before `rest` reads them. A branch's feeds are the loop's, keyed by the
/// loops around them alone.
///
/// **Not applied inside a writer body** — a for-loop body or a `with begin():` block — where
/// the `Case` already stands at the positions of the loop around it. The rewrite is for the
/// positions no writer walks, the top level and a function body, and there only for a `Case`
/// that does not merge in place ([`merges_in_place`]).
fn put_case_in_top_position(e: &mut Expr) -> Option<Expr> {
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
    let _g = provenance::enter(
        stmt_id,
        "letrec.top_position_scope",
        provenance::Nature::Machinery,
    );
    Some(Expr::expr_stmt(in_top_position(*effect), *body))
}

/// The statement `case` run at the top position, the one position of the scope it stands in:
/// `for _ in top_position(): case` (`src/ccl/design/mutability.md`, "The top position").
///
/// A loop body is a scope over its loop's positions, and a branch in it runs at the positions its
/// guard keeps. Stating the top position puts a branch there in the same place: [`WriterWalk`]
/// merges it as it merges a loop body's, its writes leave it as a loop's do, and the statements
/// after it run once. A loop in it is nested in that position, and a feed in it is keyed by the
/// loops around it alone ([`keyed_by_loops`]).
fn in_top_position(case: Expr) -> Expr {
    let unit_ty = Type::Base(BaseType::Unit);
    let body = Expr::expr_stmt(case, unit_expr());
    Expr::new(TypedExprNode::For {
        position: Box::new(Name::fresh("__position")),
        target: binding(Name::fresh("__top"), unit_ty.clone()),
        iter: Box::new(top_position()),
        body: Box::new(body),
    })
    .with_ty(unit_ty)
}

/// The top position as a collection, `λ __top : Unit ⤇ ()`, whose binder marks it
/// ([`Name::top_position`]; `src/ccl/design/mutability.md`, "The top position").
pub(crate) fn top_position() -> Expr {
    let unit_ty = Type::Base(BaseType::Unit);
    Expr::lambda(
        Name::top_position(),
        Occurrence::mint(),
        unit_ty.clone(),
        unit_expr(),
    )
    .with_ty(Type::data_fun(unit_ty.clone(), unit_ty))
}

/// Whether `iter` is the top position's collection ([`top_position`]), read off its binder
/// ([`Name::top_position`]; `src/ccl/design/mutability.md`, "The top position").
pub(crate) fn is_top_position(iter: &Expr) -> bool {
    let TypedExprNode::Lambda { params, body } = &iter.node else {
        return false;
    };
    let [param] = params.as_slice() else {
        return false;
    };
    if !param.name.is_top_position() {
        return false;
    }
    debug_assert!(
        param.ty == Type::Base(BaseType::Unit)
            && matches!(body.node, TypedExprNode::Lit(Lit::Unit)),
        "the top position's collection is `λ __top : Unit ⤇ ()`: {}",
        symbolic(iter)
    );
    true
}

/// `value`, a contribution of the loop over `sources` keyed by `levels` levels, keyed by the
/// positions of the loops around its feed (`src/ccl/design/mutability.md`, "The top position").
/// A feed in a loop nested in the top position is keyed by that loop's positions alone, without
/// the `()` level ([`FeedValue::without_unit_level`]). A feed in the top position itself is keyed
/// by `()`, as a feed outside every loop is.
pub(crate) fn keyed_by_loops(
    value: FeedValue,
    levels: usize,
    sources: &[Expr],
) -> (FeedValue, usize) {
    match sources {
        [source] if levels >= 2 && is_top_position(source) => {
            (value.without_unit_level(), levels - 1)
        }
        _ => (value, levels),
    }
}

/// Lift a statement's leading bindings and declarations out of **effect** position:
/// `ExprStmt(Let(𝑥, 𝑒, rest), 𝑐)` becomes `Let(𝑥, 𝑒, ExprStmt(rest, 𝑐))`, and a
/// `MutDecl` the same way, everywhere in `expr`.
///
/// Inlining a multi-statement function body at a bare call statement
/// (`transfer(a, b, 30)`) splices the whole body into the effect slot
/// (`crate::ccl::context`'s `discard_value`). The body starts with a binding
/// where A-normalization binds a compound operand (`let __anf = [unit] in for … do …`),
/// and with a declaration where the function declares a variable first. The binding's
/// scope then ends at the statement, so anything later in the spine that reads it — a
/// store's `Transact`, which `transact_phase` places at the tail, a write the letrec phase
/// moves — names a binder it sits outside of, and a loop's writer walk meets a declaration
/// as a statement. The inlining phase lifts them once, right after it splices the bodies.
///
/// [`flatten_spine`] performs the same reassociation gated on the statement
/// performing a mutable write, which is the letrec phase's own need. This is
/// the ungated form.
pub(crate) fn lift_bindings_out_of_effect_position(mut expr: Expr) -> Expr {
    expr.map_children(lift_bindings_out_of_effect_position);
    let TypedExprNode::ExprStmt { expr: effect, .. } = &expr.node else {
        return expr;
    };
    if !matches!(
        effect.node,
        TypedExprNode::Let { .. } | TypedExprNode::MutDecl { .. }
    ) {
        return expr;
    }
    // A 1:1 reparent, as in `flatten_spine`: the binding and the `ExprStmt` both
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
    let lifted = match effect.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            body: rest,
        } => {
            let inner = Expr::expr_stmt_preserving(stmt_id, *rest, *cont);
            Expr::let_in_preserving(let_id, binding, *bound_expr, inner)
        }
        // A declaration's variable is unique, so the statements after it do not name it, and
        // its type is theirs.
        TypedExprNode::MutDecl {
            storage,
            binding,
            init,
            body: rest,
        } => {
            let inner = Expr::expr_stmt_preserving(stmt_id, *rest, *cont);
            let ty = inner.ty.clone();
            Expr {
                node: TypedExprNode::MutDecl {
                    storage,
                    binding,
                    init,
                    body: Box::new(inner),
                },
                ty,
                ..*effect
            }
            .absorbing_children_capabilities()
        }
        _ => unreachable!("guarded above"),
    };
    lift_bindings_out_of_effect_position(lifted)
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

/// Apply [`push_binding_into_case`] and [`put_case_in_top_position`]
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
    // A block's or a lambda's body is a body of its own, not a statement of the scope around it: a
    // comprehension's element, for one, runs once per position as a `For`'s body does.
    if let TypedExprNode::Begin { body, .. } | TypedExprNode::Lambda { body, .. } = &mut expr.node {
        let taken_body = std::mem::take(&mut **body);
        **body = push_writing_cases(taken_body, true);
        return expr;
    }
    // This node before its children: a `Case` put in the top position takes the `Case`s in its
    // branches with it, and they filter that position rather than standing in one of their own.
    if !in_writer_body && let Some(placed) = put_case_in_top_position(&mut expr) {
        return push_writing_cases(placed, in_writer_body);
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
    // intermediate first — never for a pure `Let`. A value that declares state of its own
    // (`declares_state`) is hoisted too, except a `Case`, which merges where it is bound.
    // A `with begin():` block in value position
    // stays bound: its writes commit together with its value, and `crate::ccl::transact_phase`
    // compiles it where it stands.
    if let TypedExprNode::Let { bound_expr, .. } = &e.node
        && (spine.performs(bound_expr)
            || (declares_state(bound_expr)
                && !matches!(bound_expr.node, TypedExprNode::Case { .. })))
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
    // A value on a loop body's spine that no `Let` binds, a branch's terminal for one, whose
    // operand declares state: the operand is bound ahead of it, where the hoist above lifts
    // its statements onto the spine, as [`hoist_writer_body`] binds a bound value's.
    if spine == Spine::LoopBody && !sequences(&e) && declares_state(&e) {
        // The recursion is outside the recording, so a nested hoist attributes to its own node.
        let bound = {
            let _g = provenance::enter(
                e.node_id(),
                "letrec.bind_declaring_operand",
                provenance::Nature::Machinery,
            );
            let (slot, operand) = take_declaring_operand(&mut e)
                .expect("a value that declares state has an operand that does");
            Expr::let_in(slot, operand, e)
        };
        return flatten_spine(bound, spine);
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
    if !spine.performs(slot) && !declares_state(slot) {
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

/// Panic on a write or a declaration `flatten_spine` left off a spine, which the phase would
/// scope to the expression holding it and drop, or leave uneliminated. `e` stands on a spine of
/// kind `spine`: each statement there is a write, a feed, a loop, a `Case` or a block, whose own
/// bodies are spines, and every other expression is a value, which performs no write of a
/// variable bound outside it ([`Spine::performs`]). In a loop body a value also declares no
/// state ([`declares_state`]): [`WriterWalk`] eliminates a mutable variable only on a spine,
/// where outside every loop [`rewrite`] eliminates one in the value that declares it. A lambda's
/// body and a `with begin():` block are spines of their own.
fn assert_writes_on_spines(e: &Expr, spine: Spine) {
    fn value(v: &Expr, spine: Spine) {
        assert!(
            !spine.performs(v),
            "a write off the statement spine, which `flatten_spine` puts every write on: {}",
            symbolic(v)
        );
        assert!(
            spine != Spine::LoopBody || !declares_state(v),
            "a mutable variable or a loop declared in a value, off the statement spine, which \
             `flatten_spine` puts every declaration on: {}",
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
        && declared.eliminates_writes_of(bound_expr)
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
        && declared.eliminates_writes_of(effect)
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
        let loop_id = effect.node_id();
        let site = StmtSite::new(stmt_id, loop_id);
        if declared.loops
            && let TypedExprNode::For {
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
            return transform_loop(
                loop_id, *position, target, *iter, *loop_body, *body, declared,
            );
        }
        // A `MutWrite` outside any `For` is a *sequential* mutation — a
        // top-level `cnt += 1`, or an inlined borrowing writer
        // (`bump(&cnt)`) spliced between statements. There is no recurrence to
        // build; normalize it to a shadowing `let` (see `normalize_bare_write`).
        if matches!(&effect.node, TypedExprNode::MutWrite { place, .. }
                if place.is_whole() && place.binding().is_some_and(|n| declared.declares(n)))
            && let TypedExprNode::MutWrite { place, value } = effect.node
        {
            let Place {
                root: PlaceRoot::Binding(name),
                occurrence: name_occurrence,
                ..
            } = place
            else {
                unreachable!("reference places are resolved before induction lowering")
            };
            // The shadowing `let` this mints is captured against the statement
            // node it replaces, with the `MutWrite` blamed. Neither is claimed
            // dead: both are absent from the output tree, so the boundary
            // difference reports them.
            let _g = site.enter(BARE_WRITE_LABEL, provenance::Nature::Machinery);
            return normalize_bare_write(name, name_occurrence, *value, *body, declared);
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
    if let TypedExprNode::MutDecl { binding, .. } = &expr.node
        && declared.declares(&binding.name)
        && let TypedExprNode::MutDecl {
            mut binding,
            init,
            body,
            ..
        } = expr.node
    {
        // Ahead of the letrec phase the binder sheds its history here, since `erase_mut` runs
        // only at that phase's end.
        if !declared.loops {
            binding.ty = declared.value_ty(&binding.name).clone();
        }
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
        !matches!(&expr.node, TypedExprNode::MutWrite { place, .. }
            if place.binding().is_none_or(|n| declared.declares(n))),
        "letrec phase: bare MutWrite in value position — flat-spine invariant violated"
    );
    // A binding's value is rewritten before its body, so a loop in the body knows which names
    // in scope hold a value a recursive group computes ([`Declared::bind`]).
    if let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = expr.node
    {
        let bound_expr = rewrite(*bound_expr, declared);
        declared.bind(&binding.name, &bound_expr);
        expr.node = TypedExprNode::Let {
            binding,
            bound_expr: Box::new(bound_expr),
            body: Box::new(rewrite(*body, declared)),
        };
        return expr;
    }
    if let TypedExprNode::LetRec { bindings, .. } = &expr.node {
        declared.bind_group(bindings.iter().map(|(b, _)| &b.name));
    }
    expr.map_children(|c| rewrite(c, declared));
    expr
}

/// Whether a writing `Case` outside a writer body merges where it stands
/// ([`merge_writing_case`]) rather than taking the statements after it into each branch
/// ([`push_binding_into_case`]) or running at its scope's one position
/// ([`put_case_in_top_position`]). A branch that feeds, defines, runs a loop or a
/// transaction, or writes a key is not merged: the merge puts the branch in value position,
/// where those statements have no reading. Nor is a `Case` whose value or a written value
/// holds a sum ([`holds_a_sum`]): the merge's tuple would carry the sum in a slot, and the
/// `Case`'s value does not tile as one there.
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
    name: Name,
    name_occurrence: Occurrence,
    value: Expr,
    cont: Expr,
    declared: &mut Declared,
) -> Expr {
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

/// Eliminate each mutable variable that no loop carries, as the letrec phase eliminates every
/// variable ([`run`]). The declaration binds the seed. A write binds the value it writes under a
/// fresh binder that the code after it reads ([`normalize_bare_write`]). A `Case` whose branches
/// write merges into one value where it stands ([`merge_writing_case`]). Every loop stays, and so
/// does every variable a loop writes ([`sequential_variables`]).
///
/// Runs after inlining, ahead of the transaction phase. That phase copies the bindings ahead of a
/// `with begin():` block in a loop's body into the block's site, and it has no copy for a
/// declaration (`crate::ccl::transact_phase`). Only an inlined call declares a variable in a
/// loop's body: lowering refuses a declaration the program writes there.
pub(crate) fn eliminate_sequential_variables(expr: Expr) -> Expr {
    let mut expr = put_writes_on_spines(expr);
    let names = sequential_variables(&expr);
    if names.is_empty() {
        return expr;
    }
    let mut value_tys = HashMap::new();
    collect_mut_value_types(&expr, &mut value_tys);
    value_tys.retain(|name, _| names.contains(name));
    let histories = histories_of(&expr, &names);
    // The rewrite reads whole writes at the variable's type, as the letrec phase does after the
    // transaction phase prepares every other variable ([`prepare_mutable_writes`]).
    view_values_at(&mut expr, &value_tys);
    rewrite_projected_writes(&mut expr, &|name| value_tys.get(name).cloned());
    let mut declared = Declared::sequential(value_tys);
    let mut out = rewrite(expr, &mut declared);
    // Nothing reads or writes an eliminated variable now, under any of its names, and no type
    // states it: inference settles the tree again after inlining, and an eliminated variable's
    // domain has nothing left to determine it.
    crate::ccl::capabilities::discharge(&mut out, &|c| {
        c.variable().is_some_and(|n| declared.declares(n))
    });
    // A variable the rewrite keeps may share its history type with an eliminated one: that type
    // still states it.
    let mut kept = Vec::new();
    histories_of_kept(&out, &mut kept);
    let histories: Vec<Type> = histories
        .into_iter()
        .filter(|h| !kept.contains(h))
        .collect();
    erase_histories(&mut out, &histories);
    out
}

/// The types of the variables declared in `expr` that are not cells.
fn histories_of_kept(e: &Expr, out: &mut Vec<Type>) {
    if let TypedExprNode::MutDecl {
        storage, binding, ..
    } = &e.node
        && !storage.is_cell()
        && !out.contains(&binding.ty)
    {
        out.push(binding.ty.clone());
    }
    e.walk_children(|c| histories_of_kept(c, out));
}

/// The types of the variables `names` declared in `expr`: each a history ([`Type::History`]).
fn histories_of(expr: &Expr, names: &HashSet<Name>) -> Vec<Type> {
    fn walk(e: &Expr, names: &HashSet<Name>, out: &mut Vec<Type>) {
        e.walk_binders(|binding| {
            if names.contains(&binding.name) && !out.contains(&binding.ty) {
                out.push(binding.ty.clone());
            }
        });
        e.walk_children(|c| walk(c, names, out));
    }
    let mut out = Vec::new();
    walk(expr, names, &mut out);
    out
}

/// Replace each of `histories` by its value type, in every type slot of `expr`.
fn erase_histories(expr: &mut Expr, histories: &[Type]) {
    fn in_type(ty: &mut Type, histories: &[Type]) {
        if histories.contains(ty) {
            erase_mut_in_type(ty);
            return;
        }
        ty.walk_children_mut(|c| in_type(c, histories));
    }
    expr.walk_type_slots_mut(|ty| in_type(ty, histories));
    expr.walk_binders_mut(|binding| in_type(&mut binding.ty, histories));
    expr.walk_children_mut(&mut |c| erase_histories(c, histories));
}

/// The variables that [`rewrite`] eliminates without compiling a loop. Such a variable is not a
/// cell, and each of its writes stands on its declaration's statement spine, or in a `Case` there
/// that merges in place and writes only such variables ([`sequential_writes_of`]).
/// `await_final` reads none of them: a variable's final value is not its value at the read.
fn sequential_variables(expr: &Expr) -> HashSet<Name> {
    fn declarations<'e>(e: &'e Expr, out: &mut Vec<(&'e Name, &'e Expr)>) {
        if let TypedExprNode::MutDecl {
            storage,
            binding,
            body,
            ..
        } = &e.node
            && !storage.is_cell()
            && binding.ty.mut_value_type().is_some()
            && !reads_final_value(&binding.name, body)
        {
            out.push((&binding.name, body));
        }
        e.walk_children(|c| declarations(c, out));
    }
    let mut decls = Vec::new();
    declarations(expr, &mut decls);
    let mut names: HashSet<Name> = decls.iter().map(|(n, _)| (*n).clone()).collect();
    // A variable leaves the set when a `Case` that writes it also writes one outside the set,
    // which can make another variable that `Case` writes leave in turn.
    loop {
        let leaving: Vec<Name> = decls
            .iter()
            .filter(|(n, body)| {
                names.contains(*n) && writes_of(n, body) != sequential_writes_of(n, body, &names)
            })
            .map(|(n, _)| (*n).clone())
            .collect();
        if leaving.is_empty() {
            return names;
        }
        for n in &leaving {
            names.remove(n);
        }
    }
}

/// How many writes of `name` the sequential arms of [`rewrite`] reach on the statement spine `e`
/// starts: writes standing as statements of their own, a projected one included once it is
/// rewritten whole ([`rewrite_projected_writes`]), and the writes in the branches of a `Case`
/// there that [`merges_among`] `names`.
fn sequential_writes_of(name: &Name, e: &Expr, names: &HashSet<Name>) -> usize {
    match &e.node {
        TypedExprNode::ExprStmt { expr: effect, body } => {
            let own = if writes_of_at(effect, name) {
                1
            } else {
                merged_writes_of(name, effect, names)
            };
            own + sequential_writes_of(name, body, names)
        }
        TypedExprNode::Let {
            bound_expr, body, ..
        } => merged_writes_of(name, bound_expr, names) + sequential_writes_of(name, body, names),
        TypedExprNode::MutDecl { body, .. } => sequential_writes_of(name, body, names),
        _ => 0,
    }
}

/// How many writes of `name` [`merge_writing_case`] reaches in `case` when it [`merges_among`]
/// `names`: those on each branch's spine, and those of the `Case` a branch ends in, an `elif`
/// ([`end_with`]).
fn merged_writes_of(name: &Name, case: &Expr, names: &HashSet<Name>) -> usize {
    fn in_branch(name: &Name, e: &Expr, names: &HashSet<Name>) -> usize {
        let mut end = e;
        while let TypedExprNode::ExprStmt { body, .. }
        | TypedExprNode::Let { body, .. }
        | TypedExprNode::MutDecl { body, .. } = &end.node
        {
            end = body;
        }
        let elif = match &end.node {
            TypedExprNode::Case { branches, .. } => branches
                .iter()
                .map(|b| in_branch(name, &b.body, names))
                .sum(),
            _ => 0,
        };
        sequential_writes_of(name, e, names) + elif
    }
    if !merges_among(case, names) {
        return 0;
    }
    let TypedExprNode::Case { branches, .. } = &case.node else {
        unreachable!("a merging `Case`")
    };
    branches
        .iter()
        .map(|b| in_branch(name, &b.body, names))
        .sum()
}

/// Whether `case` is a writing `Case` that [`rewrite`] merges where it stands when it
/// eliminates `names`: one that [`merges_in_place`], every variable of which it writes is in
/// `names`.
fn merges_among(case: &Expr, names: &HashSet<Name>) -> bool {
    is_writing_case(case)
        && merges_in_place(case)
        && written_past(case).is_some_and(|written| written.iter().all(|n| names.contains(n)))
}

/// The variables `e` writes that it does not declare, or `None` where `e` writes through a
/// reference, which names no variable.
fn written_past(e: &Expr) -> Option<HashSet<Name>> {
    fn walk(e: &Expr, introduced: &mut Vec<Name>, out: &mut Option<HashSet<Name>>) {
        match &e.node {
            TypedExprNode::MutDecl {
                binding,
                init,
                body,
                ..
            } => {
                walk(init, introduced, out);
                introduced.push(binding.name.clone());
                walk(body, introduced, out);
                introduced.pop();
                return;
            }
            TypedExprNode::MutWrite { place, .. } => match place.binding() {
                Some(name) if introduced.contains(name) => {}
                Some(name) => {
                    if let Some(written) = out {
                        written.insert(name.clone());
                    }
                }
                None => *out = None,
            },
            _ => {}
        }
        e.walk_children(|c| walk(c, introduced, out));
    }
    let mut out = Some(HashSet::new());
    walk(e, &mut Vec::new(), &mut out);
    out
}

/// Whether `e` is a write of the variable `name`.
fn writes_of_at(e: &Expr, name: &Name) -> bool {
    matches!(&e.node, TypedExprNode::MutWrite { place, .. } if place.binding() == Some(name))
}

/// How many writes of `name` `e` holds, anywhere.
fn writes_of(name: &Name, e: &Expr) -> usize {
    let own = usize::from(writes_of_at(e, name));
    let mut n = own;
    e.walk_children(|c| n += writes_of(name, c));
    n
}

/// Whether `e` reads the final value of `name` through `await_final`.
fn reads_final_value(name: &Name, e: &Expr) -> bool {
    if let TypedExprNode::Apply { function, argument } = &e.node
        && matches!(&function.node, TypedExprNode::Builtin(Builtin::AwaitFinal))
        && matches!(&argument.node, TypedExprNode::Var(n) if n == name)
    {
        return true;
    }
    e.any_child(|c| reads_final_value(name, c))
}

/// View each value a mutable variable takes — its seed and every whole-variable write — at
/// the value type its binder declares, and rebuild induction writes as whole-value writes.
/// Cell paths remain until transaction planning captures their evaluated entries.
///
/// A concrete collection is a value of an abstract collection type only through an
/// introduction: entering a sum is a term and not a subtyping edge
/// (`src/ccl/design/type-inference.md`, "Only a term builds a sum"). A mutable variable annotated
/// `Mut(Map(𝐾, 𝑉), _)` holds the abstract map, whose key domain grows with every write,
/// while its seed names one key domain — so the seed reaches the mutable variable's type through
/// [`Builtin::Box`]. A write `m := box(…)` names one key domain the same way. A keyed write
/// needs no whole-value restatement: `rewrite_projected_writes` builds its `insert` at the
/// variable's type. The history phases consume only whole-value writes.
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
pub fn prepare_mutable_writes(expr: &mut Expr, cells: &HashSet<Name>) {
    let mut value_tys: HashMap<Name, Type> = HashMap::new();
    collect_mut_value_types(expr, &mut value_tys);
    view_values_at(expr, &value_tys);
    // The transaction planner consumes cell paths before expanding the writes.
    rewrite_projected_writes(expr, &|name| {
        (!cells.contains(name)).then(|| value_tys[name].clone())
    });
}

fn view_values_at(expr: &mut Expr, value_tys: &HashMap<Name, Type>) {
    let (value, value_ty) = match &mut expr.node {
        // A declaration `value_tys` leaves out is one the caller does not prepare
        // ([`eliminate_sequential_variables`]).
        TypedExprNode::MutDecl { binding, init, .. } => {
            (Some(&mut **init), value_tys.get(&binding.name).cloned())
        }
        TypedExprNode::MutWrite {
            place:
                Place {
                    root: PlaceRoot::Binding(name),
                    path,
                    ..
                },
            value,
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

/// `match 𝑒 { `𝑡₁(𝑥₁) → 𝑥₁ ▷ variant_wrap(`𝑡₁); … }`: `e`, a value of variant type, rebuilt arm
/// by arm, so that each arm's payload can be restated on its own.
pub(crate) fn spell_out_variant(e: &mut Expr) {
    let value = std::mem::take(e);
    let ty = value.ty.clone();
    let Type::Variant(arms, _) = ty.peel_refinements() else {
        panic!("a value to spell out by its arms has a variant type, got {ty}")
    };
    let branches = arms
        .iter()
        .map(|(tag, payload_ty)| {
            let crate::ccl::FieldKey::Name(label) = tag else {
                panic!("a variant's arm is named by a tag, got {tag:?} in {ty}")
            };
            let payload = Name::fresh("__arm");
            let wrap = Expr::builtin(Builtin::VariantWrap(tag.clone()))
                .with_ty(Type::fun(payload_ty.clone(), ty.clone()));
            Branch {
                pattern: Some(crate::ccl::Pattern {
                    head: crate::ccl::PatternHead::Tag(label.clone()),
                    head_occurrence: Occurrence::mint(),
                    binding: binding(payload.clone(), payload_ty.clone()),
                    empty_payload: false,
                }),
                guard: Expr::lit(Lit::Bool(true)).with_ty(Type::Base(BaseType::Bool)),
                body: Expr::apply(tvar(&payload, payload_ty.clone()), wrap).with_ty(ty.clone()),
            }
        })
        .collect();
    *e = Expr::new(TypedExprNode::Case {
        scrutinee: Some(Box::new(value)),
        branches,
        refuted: Default::default(),
    })
    .with_ty(ty);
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

/// Rebuild the value of each projected write from the current value of its root.
pub(crate) fn rewrite_projected_writes(expr: &mut Expr, value_ty: &impl Fn(&Name) -> Option<Type>) {
    expr.walk_children_mut(&mut |c| rewrite_projected_writes(c, value_ty));
    let write_id = expr.node_id();
    let TypedExprNode::MutWrite { place, value } = &mut expr.node else {
        return;
    };
    if place.is_whole() {
        return;
    }
    let Some(root_ty) = value_ty(place.binding_name()) else {
        return;
    };
    let _g = provenance::enter(
        write_id,
        "transact.projected_write",
        provenance::Nature::Expansion,
    );
    let root = tvar(place.binding_name(), root_ty);
    // Inlining can expose a place reference where ANF had named a value read.
    // Name such operands at their read types before building the value algebra:
    // neither an insert argument nor a reconstructed product can contain a place.
    let mut reads = Vec::new();
    for index in place.indices_mut() {
        name_projection_operand(index, &mut reads);
    }
    name_projection_operand(value, &mut reads);
    let path = std::mem::take(&mut place.path);
    place.root_ty = None;
    let written = std::mem::take(value.as_mut());
    let mut updated = update_at_path(root, path.into_iter(), written);
    for (binding, init) in reads.into_iter().rev() {
        let ty = updated.ty.clone();
        updated = Expr::let_in(binding, init, updated).with_ty(ty);
    }
    **value = updated;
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
/// value once before projecting its siblings.
fn update_at_path(
    root: Expr,
    mut path: std::vec::IntoIter<crate::ccl::place::Projection>,
    written: Expr,
) -> Expr {
    use crate::ccl::place::{Projection, select_entry, select_field};
    let ty = root.ty.clone();
    let step = path.next().expect("a projected update has a nonempty path");
    match step {
        Projection::Index(key) if path.as_slice().is_empty() => insert_at_key(root, *key, written),
        Projection::Index(key) => {
            let collection = Name::fresh("__place");
            let index = Name::fresh("__place_key");
            let key_ty = key.ty.clone();
            let read = select_entry(tvar(&collection, ty.clone()), tvar(&index, key_ty.clone()));
            let value = update_at_path(read, path, written);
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
                                    update_component(field, rest, value, || {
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
                                update_component(field, rest, value, || project(ProjKey::Index(i)))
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
    read: impl FnOnce() -> Expr,
) -> Expr {
    if rest.as_slice().is_empty() {
        if holds_a_sum(field) {
            view_at_value_type(&mut value, field);
        }
        value
    } else {
        update_at_path(read(), rest, value)
    }
}

fn insert_at_key(collection: Expr, key: Expr, written: Expr) -> Expr {
    let ty = collection.ty.clone();
    let arg_ty = Type::tuple(vec![ty.clone(), key.ty.clone(), written.ty.clone()]);
    let arg = Expr::tuple(vec![collection, key, written]).with_ty(arg_ty.clone());
    let insert = Expr::builtin(Builtin::Insert).with_ty(Type::fun(arg_ty, ty.clone()));
    Expr::apply(arg, insert).with_ty(ty)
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
/// under a condition or in an inner loop. A loop's iteration is a `For`'s body. Runs on the
/// inlined tree ahead of [`run`], so a feed a called function makes stands where the call does.
pub(crate) fn check_iteration_channel_feeds(expr: &Expr) -> Result<(), Located<String>> {
    if let TypedExprNode::For { body, .. } = &expr.node {
        let mut declared = Vec::new();
        declared_channels(body, &mut declared);
        for channel in &declared {
            let mut feeds = Vec::new();
            feeds_into(body, channel, &mut feeds);
            if let [_, second, ..] = feeds.as_slice() {
                return Err(Located::new(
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
    pub(crate) site: StmtSite,
    /// The control-flow path under which this feed fires — `true` for a feed on
    /// the loop spine, the enclosing guards conjoined ([`conjoin_path`]) for a feed
    /// inside an `if`. A conditional feed (`fire != true`) rides the decision as a tap that
    /// is `` `fired `` on its own route and `` `idle `` elsewhere, so the engine
    /// emits the reply only there; its path also joins the commit gate so the
    /// firing position appends a change carrying the tap.
    pub(crate) fire: Expr,
    /// How many loop levels `value` already holds, curried outermost first: 0 for a
    /// value fed here, one per loop for an inner loop's whole tap collection.
    pub(crate) levels: usize,
    /// The site of the feed the values came from ([`crate::ccl::site`]).
    pub(crate) fed_at: Option<Rc<crate::ccl::site::Site>>,
    /// `fire` closed over the bindings of the writer it reads, a term over the writer's
    /// parameter, once [`WriterWalk::body`] has built the writer; `None` for a feed that fires
    /// on every path. The fold states it at the loop's position where the channel's type can
    /// ([`restriction_at_position`]).
    pub(crate) condition: Option<Expr>,
}

/// A writer body's parameter `p`. A store hands its writer the tuple of the snapshot of each
/// variable the writer reads, one slot each, then the item of the source it runs over: a
/// mutation loop's recurrence and a transaction's commit engine both do. A loop with no
/// accumulator has no store and reads no snapshot, so its writer's parameter is the item
/// alone, and the source drives the loop as it drives a comprehension's map.
pub(crate) struct WriterParam {
    pub(crate) name: Name,
    pub(crate) ty: Type,
    /// Whether `ty` is the tuple a store hands its writer, rather than the item alone.
    tupled: bool,
    /// The occurrence of the loop variable a parameter that is that variable stands for
    /// ([`the_variable`](Self::the_variable)), which its binder copies.
    variable: Option<NodeId>,
}

impl WriterParam {
    pub(crate) fn new(name: Name, snapshot_tys: Vec<Type>, item_ty: Type) -> Self {
        let mut tys = snapshot_tys;
        tys.push(item_ty);
        WriterParam {
            name,
            ty: Type::Tuple(tys),
            tupled: true,
            variable: None,
        }
    }

    /// The parameter of a writer that no store drives: the item alone.
    pub(crate) fn item_alone(name: Name, item_ty: Type) -> Self {
        WriterParam {
            name,
            ty: item_ty,
            tupled: false,
            variable: None,
        }
    }

    /// The parameter of a writer that no store drives that is the loop's variable `target`,
    /// bound at the item's type.
    pub(crate) fn the_variable(target: &TypedBinding) -> Self {
        WriterParam {
            name: target.name.clone(),
            ty: target.ty.clone(),
            tupled: false,
            variable: Some(target.occurrence.id()),
        }
    }

    /// `p.i`: the snapshot in slot `i`.
    pub(crate) fn snapshot(&self, i: usize) -> Expr {
        let Type::Tuple(tys) = &self.ty else {
            unreachable!("a writer parameter is a tuple")
        };
        assert!(self.tupled, "a writer of the item alone reads no snapshot");
        proj_of(&self.name, &self.ty, i, &tys[i])
    }

    /// The item: the last slot of a store's tuple, or the whole parameter.
    pub(crate) fn item(&self) -> Expr {
        if !self.tupled {
            return tvar(&self.name, self.ty.clone());
        }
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
/// `__prev`, the write set the history holds before the position, so a fed row whose keys
/// depend on the accumulator reads `__prev`. A type outside `__prev`'s scope, the history's own
/// type among them, states such rows as a collection over some subset of their domain's base
/// ([`crate::ccl::mut_read::reveal`]).
fn read_at_position(ty: &Type, p: &Name, components: &[Expr], whole: &Expr) -> Type {
    if !crate::ccl::subst::type_free_vars(ty).contains(p) {
        return ty.clone();
    }
    let mut ty = ty.clone();
    if !components.is_empty() {
        crate::ccl::subst::rewrite_pairing_projections(p, components, &mut ty);
    }
    if crate::ccl::subst::type_free_vars(&ty).contains(p) {
        ty = Subst::discharge(p.clone(), whole.duplicate()).apply_type(&ty);
    }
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
///   invariant this preserves by hoisting *outside* the reads);
/// - `steps` — the step values after the group's, which the feeds read
///   ([`cut::cut_at_completions`]).
///
/// The nesting order is load-bearing and shared: steps outermost, then feeds, then reads,
/// then the continuation. A read may not be hoisted over a feed — `channelize` collects
/// feeds outermost-first — and a feed's view names only group bindings and steps, never a
/// read.
pub(crate) fn close_recurrence_group(
    bindings: Vec<(TypedBinding, Expr)>,
    steps: Vec<(TypedBinding, Expr)>,
    reads: Vec<(TypedBinding, Expr)>,
    feeds: Vec<LoopFeed>,
    cont: Expr,
) -> Expr {
    let mut body = cont;
    for (b, def) in reads.into_iter().rev() {
        body = Expr::let_in(b, def, body);
    }
    let mut body = hoist_feeds(body, feeds);
    for (b, def) in steps.into_iter().rev() {
        body = Expr::let_in(b, def, body);
    }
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
    let fed = feed.capabilities.clone();
    let mut lambda = Expr::lambda(x, Occurrence::mint(), item_ty.clone(), feed);
    lambda.ty = Type::fun(item_ty.clone(), Type::Base(BaseType::Unit));
    let read = Expr::apply(at, collection.value).with_ty(item_ty);
    let step = Expr::apply(read, lambda).with_ty(Type::Base(BaseType::Unit));
    // A loop over the collection is a read of it, so it is whatever the collection is.
    // The loop is a collection, whose body runs where it is built, so the loop does of its own
    // what feeding each value does, as inference states a loop's
    // (`src/ccl/design/type-inference.md`, "Capability variables"). A node built over it, the
    // statement holding it or a `Case` around that, then states the feed too.
    Expr::lambda(position, Occurrence::mint(), domain_ty.clone(), step)
        .with_ty(Type::fun_like(
            &collection_ty,
            domain_ty,
            Type::Base(BaseType::Unit),
        ))
        .with_own_capabilities(fed)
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
    loop_id: NodeId,
    position: Name,
    target: TypedBinding,
    iter: Expr,
    loop_body: Expr,
    cont: Expr,
    declared: &mut Declared,
) -> Expr {
    let (target, iter, loop_body) = carry_position(&position, target, iter, loop_body);
    // Every loop folds the same way: the writer walk merges its body into one decision per
    // position. A loop with no accumulator reads no earlier position, so its history is a map
    // over its source (`fold_induction_loop`), and its iterations stay independent.
    //
    // A conditional write (`if p: total += x`) lowers to a statement-position guard-`Case`;
    // `WriterWalk` merges its branches into one decision with a per-variable value-`Case`
    // write set (see its `Case` arm), so a conditional write folds through the same
    // single-writer path as a plain loop: one writer over the full source.
    let mut fold = match fold_induction_loop(&position, &target, &iter, loop_body, declared) {
        Ok(fold) => fold,
        Err(gap) => {
            declared.gap(gap, loop_id);
            return rewrite(cont, declared);
        }
    };
    // A loop that writes no variable outside it and feeds nothing does nothing observable:
    // its calls inlined to neither, or its `with begin():` block mentions no root cell and
    // was unwrapped onto it.
    if fold.accs.is_empty() && fold.feed_views.is_empty() {
        return rewrite(cont, declared);
    }
    // A map's feed states its condition in its channel's type where the type can. A store's feed
    // reads the store's history, which conversion reads whole, so its tap gates its values; a
    // loop at the top position states none, as `channelize` states a feed outside every loop.
    let restrictions = std::mem::take(&mut fold.restrictions);
    if fold.accs.is_empty() && !is_top_position(&iter) {
        for (feed, restriction) in fold.feed_views.iter_mut().zip(restrictions) {
            if let Some(restriction) = restriction {
                state_restriction(feed, restriction, declared);
            }
        }
    }
    for feed in &mut fold.feed_views {
        let view = std::mem::replace(
            &mut feed.view,
            FeedValue::new(Expr::default(), Type::Base(BaseType::Unit)),
        );
        (feed.view, feed.levels) = keyed_by_loops(view, feed.levels, std::slice::from_ref(&iter));
    }
    let mut cont = cont;
    for (acc, x_final) in &fold.renames {
        rename_uses(&mut cont, acc, x_final);
        declared.advance(acc, x_final);
    }
    if fold.accs.is_empty() {
        declared.bind(&fold.binding.0.name, &fold.binding.1);
    } else {
        declared.bind_group(fold.steps.iter().map(|(b, _)| &b.name).chain([&fold.hist]));
        declared.bind_group(fold.reads.iter().map(|(b, _)| &b.name));
    }
    for (b, step) in fold.before.iter().chain(&fold.after) {
        declared.bind(&b.name, step);
    }
    let cont = rewrite(cont, declared);
    // A loop with no accumulator reads no earlier position, so its history is no recurrence: it
    // binds as a `let`, and the fields its feeds read by projection are reduced away
    // (`src/ccl/design/optimization.md`, "A map's decision record").
    if fold.accs.is_empty() {
        debug_assert!(
            fold.reads.is_empty(),
            "a loop with no accumulator has no final value"
        );
        debug_assert!(
            fold.before.is_empty() && fold.steps.is_empty(),
            "a map writes no variable"
        );
        let (binding, history) = fold.binding;
        let body = fold
            .after
            .into_iter()
            .rev()
            .fold(hoist_feeds(cont, fold.feed_views), |body, (b, step)| {
                Expr::let_in(b, step, body)
            });
        return Expr::let_in(binding, history, body);
    }
    let mut bindings = fold.steps;
    bindings.push(fold.binding);
    let group = close_recurrence_group(bindings, fold.after, fold.reads, fold.feed_views, cont);
    fold.before
        .into_iter()
        .rev()
        .fold(group, |body, (b, step)| Expr::let_in(b, step, body))
}

/// Refine the domain of `feed`, a loop's feed, by `restriction`, the condition it fires under
/// at the loop's position ([`restriction_at_position`]), where its channel's type can state the
/// condition: by the rule `channelize` states a feed's condition by
/// (`src/ccl/design/mutability.md`, "A condition the channel's type cannot state"). A condition
/// reading a mutable variable or a value a recursive group computes, or holding a recurrence, is
/// not stated, nor is one computing an aggregate where the fed row reads no position. The tap's
/// `variant_project` keeps the positions where the condition holds either way.
fn state_restriction(feed: &mut LoopFeed, restriction: Expr, declared: &Declared) {
    let reads_mutable = crate::ccl::ccl_utils::free_names(&restriction)
        .iter()
        .any(|n| declared.declares(n));
    let row_reads_position = match &feed.view.row {
        Type::Fun {
            binder: crate::ccl::FunBinder::Whole(position),
            codomain,
            ..
        } => crate::ccl::subst::type_free_vars(codomain).contains(position),
        _ => false,
    };
    if reads_mutable
        || declared.reads_recursive(&restriction)
        || crate::ccl::channelize::holds_recurrence(&restriction)
        || (!row_reads_position && crate::ccl::channelize::has_aggregate(&restriction))
    {
        return;
    }
    let refinement = crate::ccl::Refinement::born(Rc::new(restriction));
    if let Type::Fun {
        domain, codomain, ..
    } = &feed.view.row
    {
        let domain =
            crate::ccl::ccl_utils::refine_with_bare((**domain).clone(), &refinement.predicate);
        feed.view.row = Type::fun_like(&feed.view.row, domain, (**codomain).clone());
    }
    crate::ccl::channelize::refine_source_domain(&mut feed.view.value, refinement);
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

/// An induction loop folded into a single decision-factored history binding, without touching
/// the continuation. The caller applies `renames` to its continuation, recurses, prepends `reads`,
/// and hoists `feed_views`.
pub(crate) struct InductionFold {
    /// `(__hist, λ r → …)` — the guarded induction history binding.
    pub binding: (TypedBinding, Expr),
    /// The step values before the history's and after it, maps over the loop's positions, in
    /// order ([`cut::cut_at_completions`]). Those before are bound before the history, and those
    /// after it between it and the feeds.
    pub before: Vec<(TypedBinding, Expr)>,
    pub after: Vec<(TypedBinding, Expr)>,
    /// The step values before the history's that read the variables' values at the end of the
    /// previous position through the history's guard, in order ([`cut::Cut::recurrence`]). They
    /// bind in the history's group.
    pub steps: Vec<(TypedBinding, Expr)>,
    /// Trailing final-value lets (`let x_final = final_read(…)`) to prepend
    /// to the continuation, in accumulator order.
    pub reads: Vec<(TypedBinding, Expr)>,
    /// `(acc, x_final)` renames to apply to the continuation before recursing.
    pub renames: Vec<(Name, Name)>,
    /// Feeds to hoist over the continuation, in source order.
    pub feed_views: Vec<LoopFeed>,
    /// For each of `feed_views`, the element predicate stating the condition the feed fires
    /// under at the loop's position, where one states it ([`restriction_at_position`]).
    pub restrictions: Vec<Option<Expr>>,
    /// The history binder.
    pub hist: Name,
    /// Accumulating variables in first-write order. The order is the layout; a
    /// variable's slot in the write set is named by its `field_key`
    /// (`writes.acc`), not by its position here.
    pub accs: Vec<AccumulatorVariable>,
}

/// See [`InductionFold`]. A loop with no accumulator folds to a map over its source.
///
/// `declared` supplies each accumulator's value type.
///
/// # Errors
///
/// [`cut::UNORDERED_STEP`], where the loop's step has no order of step values
/// ([`cut::cut_at_completions`]).
pub(crate) fn fold_induction_loop(
    position: &Name,
    target: &TypedBinding,
    iter: &Expr,
    mut loop_body: Expr,
    declared: &Declared,
) -> Result<InductionFold, &'static str> {
    fold_loops_under_lambdas(&mut loop_body, declared);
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
    let writes_ty = Type::record(
        accs.iter()
            .map(|a| (a.name.field_key(), a.ty.clone()))
            .collect(),
    );

    let h = Name::fresh("__hist");

    let prev = Name::fresh("__prev");

    // The writer body reads and writes the accumulators: each reads its snapshot slot
    // `__p ▷ .i`, and the loop binder the item.
    // A parameter that is the loop's variable alone is that variable, so the body's reads of it
    // stay the reads the program wrote, which a diagnostic about a value varying with it names
    // and points at. One typed otherwise than the variable is named after it.
    let binds_the_variable = accs.is_empty() && !reads_position && target.ty == item_ty;
    let param = if binds_the_variable {
        WriterParam::the_variable(target)
    } else if accs.is_empty() {
        let name = match reads_position {
            false => Name::fresh_like(&target.name),
            true => Name::fresh("__p"),
        };
        WriterParam::item_alone(name, item_ty.clone())
    } else {
        WriterParam::new(Name::fresh("__p"), acc_tys, item_ty.clone())
    };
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
    } else if !binds_the_variable {
        env.insert(target.name.clone(), param.item());
    }
    let p = param.name.clone();
    let p_variable = param.variable;

    // A position writes the accumulators a write reaches, and the changelog records nothing
    // for the rest, so it stays sparse.
    let mut feed_counter = 0;
    let writes = accs
        .iter()
        .map(|a| (a.name.clone(), a.ty.clone()))
        .collect();
    let mut walk = WriterWalk::new(env, &mut feed_counter, None, writes, declared);
    let mut kept = Vec::new();
    walk.walk(loop_body, &mut kept);
    // The opaque writer body: `λ __p → ⟨chain⟩ ending in the decision`.
    let (body_lam, feeds) = walk.body(kept, param, None);
    // A step reading the completion of a request it feeds is cut there into step values over the
    // loop's positions (`src/ccl/design/mutability.md`, "A loop step cut at its completions").
    // The one that writes the variables is the history. Those from the first that reads the
    // variables up to it read the history's previous position, so they are recurrences of its
    // group; the others are maps.
    let cut::Cut {
        steps,
        writer,
        recurrence,
    } = cut::cut_at_completions(body_lam, feeds, accs.len(), &declared.completions)?;

    // The loop's item at a position: `𝑟 ▷ iter`, or `(𝑟, 𝑟 ▷ iter)` for a body that reads the
    // position.
    let item_read_at = |position: &Name| {
        let mut item_read = Expr::apply(tvar(position, domain_ty.clone()), unboxed_source(iter));
        item_read.ty = element_ty.clone();
        if reads_position {
            item_read = Expr::tuple(vec![tvar(position, domain_ty.clone()), item_read]);
            item_read.ty = item_ty.clone();
        }
        item_read
    };
    // The item the writer's parameter holds at the element of the loop's domain, which a
    // feed's condition is stated at ([`restriction_at_position`]).
    let item_at_elem = item_read_at(&Name::elem());

    // The recurrence guard reads each accumulator's own writes:
    // `(acc₀: get_prev_seq((__hist ≫ .writes ≫ .acc₀ ≫ fired, r, init₀)), …)` — a view of
    // the history is a causal reference (see `check_letrec_causal`), and an accumulator a
    // position leaves alone keeps the value of its latest earlier write. The defaults are the
    // accumulators' pre-loop bindings, under the labels of the write set they default.
    let guard = |position: &Name, hist_ty: &Type, decision_ty: &Type| {
        let fields: Vec<(Label, Expr)> = accs
            .iter()
            .map(|a| {
                let _g = a.enter(ACCUMULATOR_LABEL, provenance::Nature::Expansion);
                let label = a.name.field_key();
                let view = writes_key_view(&h, hist_ty, decision_ty, &label, &a.ty);
                let arg_ty = Type::Tuple(vec![
                    crate::ccl::ccl_utils::history_ty(&domain_ty, &a.ty),
                    domain_ty.clone(),
                    a.ty.clone(),
                ]);
                let arg = Expr::tuple(vec![
                    view,
                    tvar(position, domain_ty.clone()),
                    tvar(&a.name, a.ty.clone()),
                ])
                .with_ty(arg_ty.clone());
                let f = Expr::builtin(Builtin::GetPrevSeq).with_ty(Type::fun(arg_ty, a.ty.clone()));
                (label, Expr::apply(arg, f).with_ty(a.ty.clone()))
            })
            .collect();
        Expr::new(TypedExprNode::Record(RecordEntry::minted(fields))).with_ty(writes_ty.clone())
    };

    // The condition each feed fires under, stated at the loop's position.
    let item_slot = (!accs.is_empty()).then_some(accs.len());
    let restriction = |f: &FeedSite| {
        let condition = f.condition.as_ref()?;
        restriction_at_position(
            condition,
            &p,
            p_variable,
            item_slot,
            &item_ty,
            &item_at_elem,
        )
    };
    // Each in-loop feed as a hoistable `(defer, __hist ▷ .__to_<feed>)` view of the step value
    // whose decision carries its tap, at the type `value_ty` its row has at the position
    // `position` that value is a collection over.
    let feed_view =
        |f: &FeedSite, step: Expr, decision_ty: &Type, value_ty: Type, position: &Name| {
            let _g = f.site.enter(FEED_LABEL, provenance::Nature::Expansion);
            // The decision carries the tap as `` {`fired{𝑉} | `idle} ``, so the
            // view reads the field at that type and eliminates `` `fired ``:
            // the channel is the fired positions with their values
            // ([`fired_project`](crate::ccl::ccl_utils::fired_project)).
            let tap_ty = crate::ccl::ccl_utils::tap_variant_ty(value_ty.clone());
            let steps = vec![
                Expr::proj_field(f.field.clone()).with_ty(Type::fun(decision_ty.clone(), tap_ty)),
                crate::ccl::ccl_utils::fired_project(value_ty.clone()),
            ];
            let row = Type::fun_over(
                position.clone(),
                domain_ty.clone(),
                value_ty,
                crate::ccl::FunKind::Data(None),
            );
            let view = crate::ccl::ccl_utils::pointwise_view(&mut Closed::default(), step, steps);
            // This loop's positions are one more level over what the feed held.
            LoopFeed {
                defer: f.defer.clone(),
                view: FeedValue::new(view, row),
                levels: 1 + f.levels,
                site: f.fed_at.clone(),
            }
        };

    // Each step value: `λ 𝑟 → 𝑎 ▷ body`, where `𝑎` is the loop's item for the first and, for
    // each after it, `𝑟 ▷ 𝑠 ▷ .__cross ▷ fired`, its item off the tap of the step value `𝑠`
    // before it. The writer's is the history: `λ r → let __prev = ⟨guard⟩ in (__prev.acc₀, …,
    // 𝑎) ▷ body`, and a step value of the recurrence before it reads the history's guard the same
    // way. A loop with no accumulator reads no earlier position, so its writer is a map too,
    // which [`transform_loop`] binds as a `let`.
    let mut views: Vec<(usize, LoopFeed, Option<Expr>)> = Vec::new();
    let mut before = Vec::new();
    let mut after = Vec::new();
    let mut history = None;
    // The step values of the recurrence before the writer, each closed by the guard once the
    // history's type is known.
    let mut recurrence_steps: Vec<(TypedBinding, Name, Name, Expr)> = Vec::new();
    let mut previous: Option<(Name, Type, Type)> = None;
    for (k, step) in steps.into_iter().enumerate() {
        let _g = (k > 0 || writer > 0).then(|| {
            provenance::enter(iter.node_id(), "letrec.cut", provenance::Nature::Expansion)
        });
        let is_writer = k == writer;
        let position = match is_writer {
            true => r.clone(),
            false => Name::fresh_like(&r),
        };
        let item = match (&step.crossing, &previous) {
            (None, _) => item_read_at(&position),
            (Some((cross, item_ty)), Some((before_name, before_ty, before_decision_ty))) => {
                let tap_ty = crate::ccl::ccl_utils::tap_variant_ty(item_ty.clone());
                let crossing = crate::ccl::ccl_utils::pointwise_view(
                    &mut Closed::default(),
                    tvar(before_name, before_ty.clone()),
                    vec![
                        Expr::proj_field(cross.clone())
                            .with_ty(Type::fun(before_decision_ty.clone(), tap_ty)),
                        crate::ccl::ccl_utils::fired_project(item_ty.clone()),
                    ],
                );
                Expr::apply(tvar(&position, domain_ty.clone()), crossing).with_ty(item_ty.clone())
            }
            (Some(_), None) => unreachable!("a step value after the first has one before it"),
        };
        let TypedExprNode::Lambda { params, .. } = &step.body.node else {
            panic!("letrec phase: a step value's body is a lambda")
        };
        let (step_param, step_param_ty) = (params[0].name.clone(), params[0].ty.clone());
        // The writer's argument at position `r`: each accumulator's previous value, read by
        // name out of the write set, then the item. The body's parameter stays a positional
        // tuple (`WriterParam`), which is what the drive builds. The type rewrites read the
        // argument without placing it, so they take copies that keep its identity; the term
        // places the argument itself. The item alone has no components.
        let in_recurrence = !accs.is_empty() && (recurrence..=writer).contains(&k);
        let prev = match is_writer {
            true => prev.clone(),
            false => Name::fresh("__prev"),
        };
        let (components, arg) = if in_recurrence {
            let mut elts: Vec<Expr> = accs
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
            elts.push(item);
            let components: Vec<Expr> = elts.iter().map(Expr::clone_preserving_ids).collect();
            (components, Expr::tuple(elts).with_ty(step_param_ty.clone()))
        } else {
            (Vec::new(), item)
        };
        let whole = arg.clone_preserving_ids();
        // The decision at the position is the body's codomain at that argument. A feed keyed by
        // the loop's position reads the item there, so the decision, and the history of
        // decisions, depend on the position
        // (`src/ccl/design/type-inference.md`, "A history's value may depend on its position").
        // A body whose decision reads its parameter is a Pi, closed over it, so the codomain is
        // opened at the parameter for the rewrite to read it by name.
        let at_position = |ty: &Type| read_at_position(ty, &step_param, &components, &whole);
        let decision_ty = at_position(&crate::ccl::subst::open_codomain(
            &step.body.ty,
            &step
                .body
                .ty
                .codomain()
                .expect("a writer body is a function to its decision"),
        ));
        // A step value is a collection over the loop's positions — and a `Type::fun` here
        // rode down into everything lambda elimination mints out of the position binder, the
        // loop's own iteration source among them.
        let ty = Type::fun_over(
            position.clone(),
            domain_ty.clone(),
            decision_ty.clone(),
            crate::ccl::ty::FunKind::Data(None),
        );
        let name = match is_writer {
            true => h.clone(),
            false => Name::fresh("__step"),
        };
        for (i, f) in &step.feeds {
            let view = feed_view(
                f,
                tvar(&name, ty.clone()),
                &decision_ty,
                at_position(&f.value.row),
                &position,
            );
            let restriction = match k {
                0 => restriction(f),
                _ => None,
            };
            views.push((*i, view, restriction));
        }
        let decision = Expr::apply(arg, step.body).with_ty(decision_ty.clone());
        if in_recurrence && !is_writer {
            recurrence_steps.push((
                binding(name.clone(), ty.clone()),
                position.clone(),
                prev,
                decision,
            ));
            previous = Some((name, ty, decision_ty));
            continue;
        }
        let lambda_body = match in_recurrence {
            true => Expr::let_in(
                binding(prev.clone(), writes_ty.clone()),
                guard(&position, &ty, &decision_ty),
                decision,
            ),
            false => decision,
        };
        let mut lambda = Expr::lambda(
            position.clone(),
            Occurrence::mint(),
            domain_ty.clone(),
            lambda_body,
        );
        lambda.ty = ty.clone();
        match k.cmp(&writer) {
            std::cmp::Ordering::Less => before.push((binding(name.clone(), ty.clone()), lambda)),
            std::cmp::Ordering::Equal => history = Some((lambda, ty.clone(), decision_ty.clone())),
            std::cmp::Ordering::Greater => after.push((binding(name.clone(), ty.clone()), lambda)),
        }
        previous = Some((name, ty, decision_ty));
    }
    let (lambda, hist_ty, decision_ty) = history.expect("the writer is one of the step values");
    let steps = recurrence_steps
        .into_iter()
        .map(|(b, position, prev, decision)| {
            let _g = provenance::enter(iter.node_id(), "letrec.cut", provenance::Nature::Expansion);
            let ty = b.ty.clone();
            let body = Expr::let_in(
                binding(prev, writes_ty.clone()),
                guard(&position, &hist_ty, &decision_ty),
                decision,
            );
            let mut lambda = Expr::lambda(position, Occurrence::mint(), domain_ty.clone(), body);
            lambda.ty = ty;
            (b, lambda)
        })
        .collect();
    views.sort_by_key(|(i, _, _)| *i);
    let (feed_views, restrictions) = views.into_iter().map(|(_, v, r)| (v, r)).unzip();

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

    Ok(InductionFold {
        // The loop's site names the store this history becomes (`src/ccl/design/sites.md`,
        // "Stores").
        binding: (
            TypedBinding {
                site: target.site.clone(),
                ..binding(h.clone(), hist_ty.clone())
            },
            lambda,
        ),
        before,
        after,
        steps,
        reads,
        renames,
        feed_views,
        restrictions,
        hist: h,
        accs,
    })
}

/// Fold each loop and mutable variable inside a function value that `body`, a loop's body,
/// holds, where it stands, as [`rewrite`] folds one outside every loop. The writer walk takes
/// the body's statements, a nested loop's included, and keeps each value it meets whole. A
/// function value's body is a scope of its own: a loop in it writes no variable outside it, so it
/// folds independently of the walk. A nested loop is skipped, since its own fold runs this on its
/// body.
fn fold_loops_under_lambdas(e: &mut Expr, declared: &Declared) {
    match &mut e.node {
        TypedExprNode::For { .. } => {}
        TypedExprNode::Lambda { body, .. } => {
            if holds_mutation(body) {
                let inner = std::mem::take(body.as_mut());
                **body = rewrite(inner, &mut declared.clone());
            }
        }
        _ => e.walk_children_mut(|c| fold_loops_under_lambdas(c, declared)),
    }
}

/// The element predicate stating `condition`, a feed's path over the writer's parameter `p`, at
/// the loop's position: `__elem ▷ 𝑖 ▷ (λ 𝑞 → condition)`, the form a filtered comprehension
/// builds (`crate::ccl::comprehension`), where `𝑖` is `item_at_elem`, the item at the element.
/// A tupled parameter holds the item in slot `item_slot`, beside the snapshots; a condition
/// reading a snapshot reads the history, which no position states, so it has no predicate.
fn restriction_at_position(
    condition: &Expr,
    p: &Name,
    p_variable: Option<NodeId>,
    item_slot: Option<usize>,
    item_ty: &Type,
    item_at_elem: &Expr,
) -> Option<Expr> {
    let (q, occurrence, body) = match item_slot {
        None => (
            p.clone(),
            variable_binder(p_variable),
            condition.duplicate(),
        ),
        Some(slot) => {
            let q = Name::fresh("__item");
            let mut body = condition.duplicate();
            replace_slot_reads(&mut body, p, slot, &tvar(&q, item_ty.clone()));
            if reads(p, &body) {
                return None;
            }
            (q, Occurrence::mint(), body)
        }
    };
    let predicate = Expr::lambda(q, occurrence, item_ty.clone(), body);
    Some(Expr::apply(item_at_elem.duplicate(), predicate).with_ty(Type::Base(BaseType::Bool)))
}

/// The occurrence a binder of a writer's parameter carries: a copy of the loop variable's
/// occurrence `variable` where the parameter is that variable
/// ([`WriterParam::the_variable`]), so the binder resolves to the variable's spelling.
fn variable_binder(variable: Option<NodeId>) -> Occurrence {
    variable.map_or_else(Occurrence::mint, Occurrence::copied_from)
}

/// `e` with each read `p ▷ .slot` of the tuple `p` replaced by `item`.
fn replace_slot_reads(e: &mut Expr, p: &Name, slot: usize, item: &Expr) {
    let is_slot_read = matches!(
        &e.node,
        TypedExprNode::Apply { function, argument }
            if matches!(&argument.node, TypedExprNode::Var(n) if n == p)
                && matches!(&function.node, TypedExprNode::Proj(ProjKey::Index(i)) if *i == slot)
    );
    if is_slot_read {
        *e = item.duplicate();
        return;
    }
    e.walk_children_mut(|c| replace_slot_reads(c, p, slot, item));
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
/// It also holds the names the rewrite has passed that are bound to a value a recursive group
/// computes ([`Declared::bind`]), which no channel's type states.
///
/// [`rewrite`] eliminates the variables it holds. Ahead of the transaction phase it holds only
/// those that no loop carries, and the rewrite leaves every loop ([`Declared::sequential`]).
#[derive(Clone)]
pub(crate) struct Declared {
    tys: HashMap<Name, Type>,
    recursive: HashSet<Name>,
    loops: bool,
    /// The request channels each name's value is computed from ([`cut::completions_of`]), which
    /// a loop's step is cut at ([`cut::cut_at_completions`]).
    completions: Rc<cut::Completions>,
    /// The loops the rewrite does not compile yet, each of which it drops. [`run`] refuses the
    /// program at the first. Every copy of the context records into the same list, so a loop
    /// folded under a function value reports to the program.
    gaps: Rc<RefCell<Vec<Located<String>>>>,
}

impl Declared {
    pub(crate) fn of(expr: &Expr) -> Self {
        let mut tys = HashMap::new();
        collect_mut_value_types(expr, &mut tys);
        Declared {
            tys,
            recursive: HashSet::new(),
            loops: true,
            completions: Rc::new(cut::completions_of(expr)),
            gaps: Rc::default(),
        }
    }

    /// The variables `tys` names, at their value types, for a rewrite that compiles no loop
    /// ([`eliminate_sequential_variables`]).
    fn sequential(tys: HashMap<Name, Type>) -> Self {
        Declared {
            tys,
            recursive: HashSet::new(),
            loops: false,
            completions: Rc::default(),
            gaps: Rc::default(),
        }
    }

    /// Record `gap` at the loop `at`, which the rewrite drops ([`Declared::gaps`]).
    fn gap(&self, gap: &str, at: NodeId) {
        self.gaps
            .borrow_mut()
            .push(Located::new(gap.to_string(), at));
    }

    /// Whether the rewrite eliminates every variable `case` writes, which it merges where it
    /// stands ([`merge_writing_case`]).
    fn eliminates_writes_of(&self, case: &Expr) -> bool {
        written_past(case).is_some_and(|written| written.iter().all(|n| self.declares(n)))
    }

    /// Record `to` as the variable `from` advanced to, which later writes name.
    pub(crate) fn advance(&mut self, from: &Name, to: &Name) {
        let ty = self.value_ty(from).clone();
        self.tys.insert(to.clone(), ty);
    }

    /// Record `name`, bound to `value`, as a value a recursive group computes where `value`
    /// declares a channel, holds a recurrence or reads such a value: what `channelize` counts as
    /// one (`channelize::recursive_values`).
    fn bind(&mut self, name: &Name, value: &Expr) {
        if matches!(value.node, TypedExprNode::Defer)
            || crate::ccl::channelize::holds_recurrence(value)
            || self.reads_recursive(value)
        {
            self.recursive.insert(name.clone());
        }
    }

    /// Record `names`, the bindings of a recursive group, as values the group computes.
    fn bind_group<'n>(&mut self, names: impl IntoIterator<Item = &'n Name>) {
        self.recursive.extend(names.into_iter().cloned());
    }

    /// Whether `e` reads a value a recursive group computes.
    fn reads_recursive(&self, e: &Expr) -> bool {
        !self.recursive.is_empty()
            && crate::ccl::ccl_utils::free_names(e)
                .iter()
                .any(|n| self.recursive.contains(n))
    }

    /// Whether `name` is a mutable variable.
    fn declares(&self, name: &Name) -> bool {
        self.tys.contains_key(name)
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

    /// Whether the binding is a recurrence or a `let` whose value holds one, such as a `try`'s
    /// outcome over a raising loop.
    fn holds_recurrence(&self) -> bool {
        match self {
            Kept::Group(_) => true,
            Kept::Let(_, _, value) => crate::ccl::channelize::holds_recurrence(value),
        }
    }

    /// `body` under this binding. A moved `let` keeps its node.
    fn wrap(self, body: Expr) -> Expr {
        match self {
            Kept::Let(Some(id), b, value) => Expr::let_in_preserving(id, b, value, body),
            Kept::Let(None, b, value) => Expr::let_in(b, value, body),
            Kept::Group(bs) => close_recurrence_group(bs, Vec::new(), Vec::new(), Vec::new(), body),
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
    /// `name` at most once, outside every lambda ([`read_in_a_lambda`]), and no type in the
    /// value reads it.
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
        in_term <= 1 && count(name, self, EVERY_READ) == in_term && !read_in_a_lambda(name, self)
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
        *self = close_recurrence_group(
            bindings,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            std::mem::take(self),
        );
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

/// Whether `e` reads `name` inside a lambda. A read there is computed at each of the lambda's
/// positions, such as each position of a loop's history, so a definition substituted for it
/// moves from where its `let` stands into every application of the lambda.
fn read_in_a_lambda(name: &Name, e: &Expr) -> bool {
    match &e.node {
        TypedExprNode::Lambda { .. } => reads(name, e),
        _ => e.any_child(|c| read_in_a_lambda(name, c)),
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

/// Whether one of `values` reads an entry of `kept` that holds a recurrence
/// ([`Kept::holds_recurrence`]), so that closing it over `kept` would take the recurrence along.
fn reads_a_recurrence(values: &[&Expr], kept: &[Kept]) -> bool {
    values.iter().any(|v| {
        needed_by(v, kept)
            .into_iter()
            .zip(kept)
            .any(|(needed, entry)| needed && entry.holds_recurrence())
    })
}

/// Whether `e` is an `if` or a `match` some branch of which writes, feeds, runs a loop or
/// declares a mutable variable. The write may sit in a binding of the branch
/// (`u = if …: x += 1; …`), off the branch's spine.
pub(crate) fn is_writing_case(e: &Expr) -> bool {
    matches!(e.node, TypedExprNode::Case { .. }) && (holds_state(e) || writes(e) || feeds(e))
}

/// The end of a chain of statements: `unit`, or an atom or an atom's payload of type `Unit`,
/// whose value the statement position discards. A `try` in statement position ends each of its
/// arms in the value its body or its clause takes, `__value` in the arm its body completes in
/// ([`crate::ccl::exceptions`]). A `match` on the `try`'s outcome reads that value as the
/// payload of its arm, `__outcome ▷ variant_project(`__value)`, once it is a guard `Case`
/// ([`crate::ccl::ccl_utils::tag_case_to_guard_case`]).
fn assert_statement_end(end: &Expr) {
    let unit_atom =
        |e: &Expr| matches!(e.ty, Type::Base(BaseType::Unit)) && crate::ccl::anf::is_atomic_term(e);
    let unit_payload = matches!(&end.node, TypedExprNode::Apply { argument, function }
        if matches!(end.ty, Type::Base(BaseType::Unit))
            && crate::ccl::anf::is_atomic_term(argument)
            && matches!(function.node, TypedExprNode::Builtin(Builtin::VariantProject(_))));
    assert!(
        matches!(end.node, TypedExprNode::Lit(Lit::Unit)) || unit_atom(end) || unit_payload,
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
    !matches!(
        value.node,
        TypedExprNode::Lambda { .. }
            | TypedExprNode::Cast { .. }
            | TypedExprNode::Lit(_)
            | TypedExprNode::List(_)
    ) && crate::ccl::subst::type_free_vars(&value.ty).is_empty()
        && !matches!(
            value.ty.peel_refinements(),
            Type::Fun { fun_kind, .. } if !fun_kind.witnesses().is_empty()
        )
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
    /// What each name the walk resolves holds where it stands.
    env: HashMap<Name, Expr>,
    /// The variables written on some paths that the block does not read, so no snapshot stands
    /// in for them on the others (`transact_phase::txn_keys`). Each holds its tap in `env`,
    /// `` `fired(𝑣) `` where a path wrote `𝑣` and `` `idle `` elsewhere, until a write on the
    /// spine gives it a value on every path. The decision reads the written value off the tap
    /// where the write fires ([`body`](Self::body)).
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
    /// What the walk's feeds become.
    collecting: Collecting,
    /// Every name free in the walked block ([`walk`](Self::walk)): each is bound outside it. A
    /// fed value whose type reads only such names, none of them a mutable variable, a name `env`
    /// resolves or the writer's parameter, has a type that holds where the feed's row is stored.
    outside: HashSet<Name>,
}

/// What a [`WriterWalk`] collects its feeds for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Collecting {
    /// A writer's decision ([`WriterWalk::body`]). It holds the feeds of an inner loop with no
    /// accumulator as
    /// one collection per position of the writer ([`FeedValue::indexed`]), and a branch's
    /// values that share a binding leave it in one tuple
    /// ([`merge_as_tuple`](WriterWalk::merge_as_tuple)).
    Decision,
    /// The channel contributions of the step of a loop with no accumulator ([`step_feeds`]). An inner loop's
    /// feeds stay chains over its source, which `channelize` keys by the tuple of the loops'
    /// positions ([`crate::ccl::feed_nest::key_by_positions`]). A branch's values leave it in one
    /// tuple where one of them reads a recurrence the branch binds, which a feed's own
    /// contribution cannot hold. Otherwise each feed takes the branch's bindings it reads along.
    /// Every `let` of the step is kept, none inlined: a contribution is a function of the loop's
    /// element, not of a writer's parameter, and a comprehension bound by a `let` keeps the type
    /// its binder generalized ([`keeps`] says why a decision inlines one).
    Contributions,
}

/// The feeds of `defer` that `step`, the body of a loop with no accumulator, makes, for `channelize` to
/// build its channels from. One walk collects every feed of the step, so a feed under a
/// conditional, in a nested loop or after another statement takes the same path through it as a
/// writer's feed does: its value, the path it fires on, and the number of loops inside the step
/// that it is fed under.
///
/// Each feed's value and path leave the step closed over the step's bindings they read. Where two
/// of them read one binding, closing each would copy it, so a feed whose value or path reads a
/// binding another value or path reads leaves in its slot of the step's shared value instead
/// ([`SharedFeeds`]), which binds each of the step's bindings once; its value and its path count
/// as two. This is the rule a branch of the walk leaves by
/// ([`merge_as_tuple`](WriterWalk::merge_as_tuple)). A feed that reads an inner loop's recurrence
/// leaves in its slot too, even alone: closed into the feed's contribution, the recurrence would
/// stand in a loop's step over the source or in a refinement stating the feed's condition, and
/// the shared value holds it as a value, as a comprehension's step does. A feed whose row names a
/// binding of the step closes over its bindings either way, since a slot outside them could not
/// state its row.
///
/// The step writes no mutable variable: `mut_elim` folds every loop that writes one.
pub(crate) fn step_feeds(step: Expr, defer: &Name) -> StepFeeds {
    let declared = Declared {
        tys: HashMap::new(),
        recursive: HashSet::new(),
        loops: true,
        completions: Rc::default(),
        gaps: Rc::default(),
    };
    let mut feed_counter = 0;
    let mut walk = WriterWalk::new(
        HashMap::new(),
        &mut feed_counter,
        None,
        Vec::new(),
        &declared,
    );
    walk.collecting = Collecting::Contributions;
    let mut kept = Vec::new();
    // The step is a statement of the loop. A step that ends in a feed, as a loop `mut_elim`
    // hoists does (`feed_each`), makes it the statement before the closing `unit`. The step is a
    // loop body, so its spine carries each feed as a statement, a feed in a binding's definition
    // included (`r = emit(&out, i)`, where `emit` feeds `out`): the walk meets only those.
    let step = flatten_spine(Expr::expr_stmt(step, unit_expr()), Spine::LoopBody);
    walk.walk(step, &mut kept);
    assert!(
        walk.written.is_empty(),
        "the step of a loop with no accumulator writes no mutable variable"
    );
    let binders: HashSet<Name> = kept
        .iter()
        .flat_map(|entry| entry.binders().into_iter().cloned())
        .collect();
    let feeds: Vec<FeedSite> = walk
        .feeds
        .into_iter()
        .filter(|f| &f.defer == defer)
        .collect();
    // The bindings each feed's value and path need, and how many of those read each binding.
    let needs: Vec<[Vec<bool>; 2]> = feeds
        .iter()
        .map(|f| {
            [
                needed_by_reads(&kept, |name| f.value.reads(name)),
                needed_by(&f.fire, &kept),
            ]
        })
        .collect();
    let mut readers = vec![0usize; kept.len()];
    for need in needs.iter().flatten() {
        for (n, needed) in readers.iter_mut().zip(need) {
            *n += usize::from(*needed);
        }
    }
    // A recurrence is never closed into one feed's contribution, which would hold it where a
    // value is iterated or a refinement states a condition.
    let recurrence: Vec<bool> = kept.iter().map(Kept::holds_recurrence).collect();
    let mut own = Vec::new();
    let mut slotted = Vec::new();
    for (mut f, need) in feeds.into_iter().zip(needs) {
        let shares = need.iter().any(|need| {
            need.iter()
                .zip(readers.iter().zip(&recurrence))
                .any(|(needed, (n, group))| *needed && (*n > 1 || *group))
        });
        let row_names_kept = crate::ccl::subst::type_free_vars(&f.value.row)
            .iter()
            .any(|n| binders.contains(n));
        if shares && !row_names_kept {
            slotted.push(f);
        } else {
            close_in_place(&mut f.value, &kept);
            f.fire = close_over(std::mem::take(&mut f.fire), &kept);
            own.push(f);
        }
    }
    let shared = (!slotted.is_empty()).then(|| SharedFeeds::new(slotted, &kept));
    StepFeeds { own, shared }
}

/// The feeds of one deferred collection that the step of a loop with no accumulator makes
/// ([`step_feeds`]).
pub(crate) struct StepFeeds {
    /// The feeds that read no binding of the step, each with its value and fire path.
    pub(crate) own: Vec<FeedSite>,
    /// The feeds that read one.
    pub(crate) shared: Option<SharedFeeds>,
}

/// The feeds of the step of a loop with no accumulator that read its bindings, as one value at
/// each position:
/// the tuple `(𝑠₀, …, 𝑠ₙ)` of their slots, closed over the step's bindings once. A feed on every
/// path holds its value `𝑣` in its slot, and a feed on a path `𝑐` holds its tap,
/// `` {𝑐 → `fired(𝑣); true → `idle} ``, which evaluates `𝑣` only where the feed fires. Each
/// feed's contribution reads its slot, so a binding two feeds read, the recurrence of an inner
/// loop among them, is evaluated once per position. See `src/ccl/design/mutability.md`, "A
/// loop step's shared value".
pub(crate) struct SharedFeeds {
    /// The tuple, at the tuple of the slots' rows: each feed's row, or its tap type.
    pub(crate) value: FeedValue,
    /// The feeds, the `𝑖`-th reading slot `𝑖`.
    pub(crate) slots: Vec<StepSlot>,
}

/// A feed that reads its slot of a step's shared value ([`SharedFeeds`]).
pub(crate) struct StepSlot {
    /// For a feed on a path, where the slot holds the feed's tap, the path, closed over the
    /// step's bindings it reads, which a refinement of the channel's domain restates
    /// (`channelize`'s `slot_contribution`).
    pub(crate) condition: Option<Expr>,
    /// The feed's row.
    pub(crate) row: Type,
    /// The feed statement.
    pub(crate) site: StmtSite,
    /// How many loop levels the fed value holds ([`FeedSite::levels`]).
    pub(crate) levels: usize,
    /// The site of the feed the values came from ([`crate::ccl::site`]).
    pub(crate) fed_at: Option<Rc<crate::ccl::site::Site>>,
}

impl SharedFeeds {
    fn new(feeds: Vec<FeedSite>, kept: &[Kept]) -> Self {
        let mut values = Vec::with_capacity(feeds.len());
        let mut rows = Vec::with_capacity(feeds.len());
        let mut slots = Vec::with_capacity(feeds.len());
        for f in feeds {
            // A slot under loops of the step holds a collection per position of the step, which
            // a recurrence around the step holds as one ([`FeedValue::indexed`]).
            let FeedValue { value, row } = f.value.indexed(f.levels);
            let condition = if is_true_lit(&f.fire) {
                rows.push(row.clone());
                values.push(value);
                None
            } else {
                let condition = close_over(f.fire.duplicate(), kept);
                let tap = crate::ccl::ccl_utils::tap_gated(f.fire, value, row.clone());
                rows.push(tap.ty.clone());
                values.push(tap);
                Some(condition)
            };
            slots.push(StepSlot {
                condition,
                row,
                site: f.site,
                levels: f.levels,
                fed_at: f.fed_at,
            });
        }
        let ty = Type::Tuple(values.iter().map(|v| v.ty.clone()).collect());
        // No row names a binding of the step ([`step_feeds`]), so the rows' tuple holds outside
        // them.
        let tuple = close_over(Expr::tuple(values).with_ty(ty), kept);
        SharedFeeds {
            value: FeedValue::new(tuple, Type::Tuple(rows)),
            slots,
        }
    }
}

impl<'a> WriterWalk<'a> {
    pub(crate) fn new(
        env: HashMap<Name, Expr>,
        feed_counter: &'a mut usize,
        allowed_writes: Option<&'a HashSet<Name>>,
        writes: Vec<(Name, Type)>,
        declared: &'a Declared,
    ) -> Self {
        WriterWalk {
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
            collecting: Collecting::Decision,
            outside: HashSet::new(),
        }
    }

    /// Walk `block`, a chain of statements, keeping its bindings in `kept`.
    pub(crate) fn walk(&mut self, block: Expr, kept: &mut Vec<Kept>) {
        self.outside
            .extend(crate::ccl::ccl_utils::free_names(&block));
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
                let bound = if is_writing_case(&bound_expr) {
                    self.walk_value_case(*bound_expr, kept)
                } else {
                    Subst::discharge_env_in_place(*bound_expr, &self.env, crate::ccl::Ids::Fresh)
                };
                if self.collecting == Collecting::Contributions
                    || binding.transparency == BindingTransparency::Transparent && keeps(&bound)
                {
                    // The binder's type too: a filter reading a snapshot puts the
                    // snapshot's binder in the type of the collection it filters.
                    Subst::discharge_env_in_binder(&mut binding, &self.env);
                    kept.push(Kept::Let(Some(stmt_id), binding, bound));
                } else {
                    self.env.insert(binding.name, bound);
                }
                self.walk_chain(*body, kept)
            }
            // The channel group `channelize` made of a feed a loop's step declares, which it
            // binds before the outer feeds are extracted, or a recurrence group. Its bindings
            // are mutually recursive, so there is no value to substitute for one: a value
            // leaving the walk that reads one takes the whole group with it.
            TypedExprNode::LetRec { bindings, body } => {
                let bindings = bindings
                    .into_iter()
                    .map(|(mut binding, definition)| {
                        Subst::discharge_env_in_binder(&mut binding, &self.env);
                        let definition = Subst::discharge_env_in_place(
                            definition,
                            &self.env,
                            crate::ccl::Ids::Fresh,
                        );
                        (binding, definition)
                    })
                    .collect();
                kept.push(Kept::Group(bindings));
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
                let seed = Subst::discharge_env_in_place(*init, &self.env, crate::ccl::Ids::Fresh);
                self.named_at.insert(b.name.clone(), b.occurrence.id());
                let seed = bind_value(kept, &b.name, b.occurrence, seed);
                self.env.insert(b.name, seed);
                self.walk_chain(*body, kept)
            }
            // A statement-position tag-`Case` (``match m: case `t(w): acc += e``),
            // rewritten into the guard-`Case` the arm below walks. The payload is
            // substituted into the arm rather than bound, so it carries no binder into
            // a value leaving the arm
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
                        self.walk_case(branches, kept, None);
                        self.walk_chain(*body, kept)
                    }
                    TypedExprNode::MutWrite {
                        place:
                            Place {
                                root: PlaceRoot::Binding(name),
                                occurrence: name_occurrence,
                                ..
                            },
                        value,
                    } => {
                        // A block's writes target the variables its caller recorded, the
                        // only ones its write set holds: a write to any other name would
                        // be dropped from the decision.
                        debug_assert!(
                            self.allowed_writes
                                .is_none_or(|allowed| allowed.contains(&name)),
                            "writer walk: a write to `{name}`, which the writer's write set \
                             does not hold, would be dropped from the decision"
                        );
                        let value = Subst::discharge_env_in_place(
                            *value,
                            &self.env,
                            crate::ccl::Ids::Fresh,
                        );
                        self.named_at.insert(name.clone(), name_occurrence.id());
                        let value = bind_value(kept, &name, name_occurrence, value);
                        self.env.insert(name.clone(), value);
                        self.held_as_taps.remove(&name);
                        self.written.push((name, bool_lit(true)));
                        self.walk_chain(*body, kept)
                    }
                    TypedExprNode::Feed {
                        name_occurrence: _,
                        name,
                        value,
                        row,
                        site: fed_at,
                    } => {
                        let value = FeedValue::new(*value, row).discharge_env(&self.env);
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
                    // A group heading a statement scopes over the continuation, as a binding
                    // does.
                    TypedExprNode::LetRec {
                        bindings,
                        body: rest,
                    } => {
                        let rest = Expr::expr_stmt(*rest, *body);
                        let ty = rest.ty.clone();
                        let spliced = Expr::new(TypedExprNode::LetRec {
                            bindings,
                            body: Box::new(rest),
                        })
                        .with_ty(ty);
                        self.walk_chain(spliced, kept)
                    }
                    // A loop that feeds the values of a history, as `hoist_feeds` builds one
                    // out of an inner loop already folded: `λ 𝑟 → (𝑟 ▷ 𝑠) ▷ (λ 𝑥 → body)`. It
                    // carries nothing, so there is no recurrence to fold. Each feed in it rides
                    // this decision as a tap: one collection per position of this level.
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
                        self.feed_loop(feed_loop, site, kept, true);
                        self.walk_chain(*body, kept)
                    }
                    // An inner loop, folded as any loop is: a recurrence nested in the
                    // writer, or a map where it has no accumulator. Folding it here is what
                    // makes nesting work at any depth: the fold walks the inner body with a
                    // walk of its own, so a third loop meets this arm again. The inner
                    // history binds inside the writer's decision, closing over the writer's
                    // parameter, which lets the inner source depend on it. A variable's value
                    // after the inner loop is that loop's final read.
                    TypedExprNode::For {
                        position,
                        target,
                        iter,
                        body: inner_body,
                    } => {
                        let fold = match fold_induction_loop(
                            &position,
                            &target,
                            &iter,
                            *inner_body,
                            self.declared,
                        ) {
                            Ok(fold) => fold,
                            Err(gap) => {
                                self.declared.gap(gap, effect_id);
                                return self.walk_chain(*body, kept);
                            }
                        };
                        // One that writes no variable outside it and feeds nothing is a
                        // no-op, as a flat one is ([`transform_loop`]).
                        if fold.accs.is_empty() && fold.feed_views.is_empty() {
                            return self.walk_chain(*body, kept);
                        }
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
                        // A map's history is no recurrence, and binds as a `let`, as a flat
                        // one does ([`transform_loop`]).
                        for (b, step) in fold.before {
                            let step = Subst::discharge_env_in_place(
                                step,
                                &self.env,
                                crate::ccl::Ids::Fresh,
                            );
                            kept.push(Kept::Let(None, b, step));
                        }
                        kept.push(if fold.accs.is_empty() {
                            Kept::Let(None, hist_binding, hist_def)
                        } else {
                            let mut group: Vec<(TypedBinding, Expr)> = fold
                                .steps
                                .into_iter()
                                .map(|(mut b, step)| {
                                    Subst::discharge_env_in_binder(&mut b, &self.env);
                                    let step = Subst::discharge_env_in_place(
                                        step,
                                        &self.env,
                                        crate::ccl::Ids::Fresh,
                                    );
                                    (b, step)
                                })
                                .collect();
                            group.push((hist_binding, hist_def));
                            Kept::Group(group)
                        });
                        for (b, step) in fold.after {
                            let step = Subst::discharge_env_in_place(
                                step,
                                &self.env,
                                crate::ccl::Ids::Fresh,
                            );
                            kept.push(Kept::Let(None, b, step));
                        }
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
                            let view = view.discharge_env(&self.env);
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
                if matches!(end.ty, Type::Base(BaseType::Unit))
                    && (matches!(end.node, TypedExprNode::Feed { .. }) || is_writing_case(&end))
                {
                    // A feed or an `if` or `match` a branch ends in, which lowering leaves
                    // unwrapped as the branch's last statement (`{𝑝 → out << 1; true → unit}`),
                    // is a statement of the chain. Its value is `unit` either way, and a
                    // `match` walked as a statement keeps the carry for the tags no arm names.
                    self.walk_chain(Expr::expr_stmt(end, unit_expr()), kept)
                } else if is_writing_case(&end) {
                    self.walk_value_case(end, kept)
                } else {
                    Subst::discharge_env_in_place(end, &self.env, crate::ccl::Ids::Fresh)
                }
            }
        }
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
            site,
            levels,
            fed_at,
            condition: None,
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
                close_in_place(&mut f.value, rest);
                f.fire = close_over(std::mem::take(&mut f.fire), rest);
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
        let mut arms: Vec<Arm> = Vec::with_capacity(branches.len());
        let mut priors: Vec<Expr> = Vec::new();
        for br in branches {
            let guard = Subst::discharge_env_in_place(br.guard, &before, crate::ccl::Ids::Fresh);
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
            let written = per_variable(self.written.drain(writes_before..));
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
        }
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
                    leaving.extend([&f.value.value, &f.fire]);
                }
            }
            match self.collecting {
                Collecting::Decision => share_a_binding(&leaving, &arm.kept),
                Collecting::Contributions => reads_a_recurrence(&leaving, &arm.kept),
            }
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
            Some(value) if !as_tap || taps.contains(name) => value.duplicate(),
            Some(value) => {
                crate::ccl::ccl_utils::tap_fired(value.duplicate(), self.written_ty(name))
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
        // Each feed leaving in a slot: its arm, its index in `feeds`, its tap's slot, and the
        // slot of its fire path within the arm, where that is not `true`.
        let mut feed_slots: Vec<(usize, usize, usize, Option<usize>)> = Vec::new();
        for (a, arm) in arms.iter().enumerate() {
            self.close_feeds(arm, true);
            for i in arm.feeds.clone() {
                let f = &self.feeds[i];
                if !self.leaves_in_a_slot(f, arm) {
                    continue;
                }
                let tap = slots;
                slots += 1;
                let fire = (!is_true_lit(&f.fire)).then(|| {
                    slots += 1;
                    tap + 1
                });
                feed_slots.push((a, i, tap, fire));
            }
        }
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
                for &(owner, i, _, fire) in &feed_slots {
                    let f = &self.feeds[i];
                    if owner == a {
                        slots.push(crate::ccl::ccl_utils::tap_gated(
                            f.fire.duplicate(),
                            self.as_slot_value(f),
                            f.value.row.clone(),
                        ));
                        slots.extend(fire.map(|_| f.fire.duplicate()));
                    } else {
                        slots.push(crate::ccl::ccl_utils::tap_idle(f.value.row.clone()));
                        slots.extend(fire.map(|_| bool_lit(false)));
                    }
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
                            None => s.ty.clone(),
                        })
                        .collect(),
                );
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
        let generators = self.collecting == Collecting::Contributions;
        for (owner, i, tap, fire) in feed_slots {
            let f = &mut self.feeds[i];
            let value_ty = f.value.row.clone();
            let read = FeedValue::new(
                Expr::apply(
                    proj_of(&name, &tuple_ty, tap, &slot_tys[tap]),
                    crate::ccl::ccl_utils::fired_project(value_ty.clone()),
                )
                .with_ty(value_ty.clone()),
                value_ty,
            );
            f.value = match generators {
                true => crate::ccl::feed_nest::as_generators(read, f.levels),
                false => read,
            };
            // The fire slot is the feed's own condition in its arm and `false` in the others,
            // so read off the first-match merge it already holds the arm's predicate.
            f.fire = match fire {
                Some(slot) => proj_of(&name, &tuple_ty, slot, &slot_tys[slot]),
                None => conjoin_path(&pis[owner], &bool_lit(true)),
            };
        }
        value_ty.map(|_| {
            let slot = changed.len() + written.len();
            proj_of(&name, &tuple_ty, slot, &slot_tys[slot])
        })
    }

    /// Feed what `feed_loop`, an inner loop with no accumulator at statement `site`, contributes:
    /// each of
    /// its feeds is a feed of this walk under the loop's levels
    /// ([`crate::ccl::channelize::loop_contributions`]). A decision holds each as one collection
    /// per position of the writer, indexed where `index` says so ([`FeedValue::indexed`]).
    ///
    /// The values the loop's steps share among their feeds ([`step_feeds`]) are bindings of its
    /// step, which the walk keeps as it keeps the step's own, so the step of a loop with no
    /// accumulator around the loop shares them in turn. A decision closes each feed over them
    /// instead.
    fn feed_loop(&mut self, feed_loop: Expr, site: StmtSite, kept: &mut Vec<Kept>, index: bool) {
        let (shared, loop_feeds) = crate::ccl::channelize::loop_contributions(feed_loop);
        let shared: Vec<Kept> = shared
            .into_iter()
            .map(|(mut binding, value)| {
                Subst::discharge_env_in_binder(&mut binding, &self.env);
                let value = Subst::discharge_env_in_place(value, &self.env, crate::ccl::Ids::Fresh);
                Kept::Let(None, binding, value)
            })
            .collect();
        for LoopFeed {
            defer,
            view,
            levels,
            site: fed_at,
        } in loop_feeds
        {
            let mut view = view.discharge_env(&self.env);
            if self.collecting == Collecting::Decision {
                close_in_place(&mut view, &shared);
                if index {
                    view = view.indexed(levels);
                }
            }
            self.feed(defer, view, site, levels, fed_at);
        }
        if self.collecting == Collecting::Contributions {
            kept.extend(shared);
        }
    }

    /// The value the feed `f` holds in its slot of a merged tuple ([`Self::merge_as_tuple`]).
    /// A step's feed under loops is a chain over their sources
    /// ([`Collecting::Contributions`]), and the slot holds the collection the chain describes
    /// ([`FeedValue::indexed`]), which the feed reads back as loops
    /// ([`crate::ccl::feed_nest::as_generators`]).
    fn as_slot_value(&self, f: &FeedSite) -> Expr {
        match self.collecting {
            Collecting::Decision => f.value.value.duplicate(),
            Collecting::Contributions => f.value.duplicate().indexed(f.levels).value,
        }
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
            close_in_place(&mut f.value, &arm.kept);
            let fire = close_over(std::mem::take(&mut f.fire), &arm.kept);
            f.fire = conjoin_path(&arm.pi, &fire);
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
        for (_, path) in &mut self.written {
            *path = conjoin_path(&committed, path);
        }
        for f in &mut self.feeds {
            if f.defer != *defer {
                f.fire = conjoin_path(&committed, &f.fire);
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
        entry_accesses: Option<Expr>,
    ) -> (Expr, Vec<FeedSite>) {
        // A row fed here is stored outside the writer, where no name the block reads is bound,
        // so its type holds of every value the block's names take: a refinement of the value
        // that reads a name does not.
        for f in &mut self.feeds {
            if f.levels == 0 {
                f.value.row = without_value_refinements_reading_names(&f.value.row);
            }
        }
        let paths = per_variable(self.written);
        let writes: Vec<(Label, Expr, Expr, Type)> = self
            .writes
            .iter()
            .map(|(name, declared)| {
                // A variable no path writes, one the block's type declares a write of, holds
                // no value here and needs none: its write is `` `idle `` everywhere.
                let Some((_, fire)) = paths.iter().find(|(w, _)| w == name) else {
                    let unit = unit_expr();
                    return (name.field_key(), unit, bool_lit(false), declared.clone());
                };
                let value = self
                    .env
                    .get(name)
                    .map(Duplicate::duplicate)
                    .unwrap_or_else(|| {
                        panic!("writer walk: `{name}`, which the writer writes, holds no value")
                    });
                // A tap holds the written value where the write fires, which is where its
                // projection is read.
                let value = if self.held_as_taps.contains(name) {
                    Expr::apply(
                        value,
                        crate::ccl::ccl_utils::fired_project(declared.clone()),
                    )
                    .with_ty(declared.clone())
                } else {
                    value
                };
                (name.field_key(), value, fire.duplicate(), declared.clone())
            })
            .collect();
        // The decision is the fed value's place: it moves there, and the feed keeps its row,
        // which is all the fold reads of it. A value whose type, lifted past the bindings the
        // writer keeps, is the row or reads only names bound outside the block has a type that
        // holds where the row is stored. The tap stores it at its own type, under the bindings,
        // and each binding's `let` lifts the decision's type as it wraps it (`Expr::let_in`). The
        // feed's row is then that type: a `let` outside the loop that it reads is discharged
        // where the feed crosses it into its target.
        let bound_outside = |n: &Name| {
            self.outside.contains(n)
                && *n != param.name
                && !self.env.contains_key(n)
                && !self.declared.declares(n)
        };
        let taps: Vec<(Label, FeedValue, Expr)> = self
            .feeds
            .iter_mut()
            .map(|f| {
                let value = std::mem::replace(&mut f.value.value, unit_expr());
                let lifted = lifted_past(&kept, value.ty.clone());
                let holds_outside = lifted == f.value.row
                    || crate::ccl::subst::type_free_vars(&lifted)
                        .iter()
                        .all(bound_outside);
                if holds_outside {
                    f.value.row = value.ty.clone();
                }
                (
                    f.field.clone(),
                    FeedValue::new(value, f.value.row.clone()),
                    f.fire.duplicate(),
                )
            })
            .collect();
        for f in &mut self.feeds {
            if !is_true_lit(&f.fire) {
                let mut condition = f.fire.duplicate();
                close_in_place(&mut condition, &kept);
                f.condition = Some(condition);
            }
        }
        let entry_accesses = entry_accesses
            .map(|term| Subst::discharge_env_in_place(term, &self.env, crate::ccl::Ids::Fresh));
        let mut decision = crate::ccl::ccl_utils::writer_decision(writes, taps, entry_accesses);
        // The decision holds each tap under `kept`, and its type is lifted past each entry as
        // the entry wraps it. The row a feed returns is stored outside the writer, so it is
        // lifted past the same entries; a row whose keys depend on the loop variable then reads
        // the parameter alone.
        for f in &mut self.feeds {
            f.value.row = lifted_past(&kept, f.value.row.clone());
        }
        for entry in kept.into_iter().rev() {
            decision = entry.wrap(decision);
        }
        let decision = sink_prefix(decision);

        let occurrence = variable_binder(param.variable);
        (
            Expr::lambda(param.name, occurrence, param.ty, decision),
            self.feeds,
        )
    }
}

/// `ty`, a type stated under `kept`, lifted past each of its entries, innermost first: the type
/// a `let` of each gives a body of type `ty` ([`closed_let_type`]). A recurrence group binds no
/// value to substitute, so a type reading one of its binders cannot be lifted past it.
///
/// [`closed_let_type`]: crate::ccl::ccl_utils::closed_let_type
fn lifted_past(kept: &[Kept], ty: Type) -> Type {
    kept.iter().rev().fold(ty, |ty, entry| match entry {
        Kept::Let(_, b, value) => {
            crate::ccl::ccl_utils::closed_let_type(&mut Closed::default(), b, value, ty)
        }
        Kept::Group(bs) => {
            let reads = crate::ccl::subst::type_free_vars(&ty);
            assert!(
                !bs.iter().any(|(b, _)| reads.contains(&b.name)),
                "a fed row reads a recursive binding of the writer, which no `let` can lift out \
                 of the row: {ty}"
            );
            ty
        }
    })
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
/// iteration, which `channelize` restricts to the positions where it fires.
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
/// that an inner loop's writer takes a copy of what it reads ([`close_over`]). A binding no
/// read is left of is dropped.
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

/// Replace each read, inside a [`has_own_domain`] node of an inner loop's history lambda in
/// `e`, of a transparent binding in `scope` with a copy of the bindings that read reaches
/// ([`close_over`]). `in_history` says whether `e` is inside one. A copy holds each binding
/// once, so it is linear in the length of `scope`.
///
/// Only the node's term takes the copy. Its types keep naming the binding, which stays bound
/// around the node, so they agree with the types outside it: the history's domain, and its
/// binder's type, read a filter on the inner loop's source as the source's own type does. A
/// filter read in a type completes where it stands, at the inner loop's positions.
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
        let copies: HashMap<Name, Expr> = scope
            .iter()
            .filter_map(|entry| match entry {
                Kept::Let(_, b, _)
                    if crate::ccl::free_names::count(
                        &b.name,
                        e,
                        crate::ccl::free_names::VALUE_READS,
                    ) > 0 =>
                {
                    Some((
                        b.name.clone(),
                        close_over(tvar(&b.name, b.ty.clone()), scope),
                    ))
                }
                _ => None,
            })
            .collect();
        if !copies.is_empty() {
            replace_term_reads(e, &copies);
        }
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

/// `e` with each read of a name in `copies`, in its term, replaced by a copy of that name's
/// value that binds names of its own ([`placed_copy`]). Its type slots are left as they are
/// ([`copy_into_inner_writers`]).
fn replace_term_reads(e: &mut Expr, copies: &HashMap<Name, Expr>) {
    if let TypedExprNode::Var(name) = &e.node
        && let Some(copy) = copies.get(name)
    {
        *e = placed_copy(copy);
        return;
    }
    e.walk_children_mut(|c| replace_term_reads(c, copies));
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

        let out = run(tree).expect("the loop compiles");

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
        let out = run(tree).expect("the loop compiles");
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
        let elim = crate::ccl::lambda_elim::run(run(tree).expect("the loop compiles"))
            .expect("lambda elimination");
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

    /// A literal-`true` side of `pi ∧ path` collapses to the other side, and two guards
    /// conjoin as a `Case` that reads the second only where the first holds.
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
