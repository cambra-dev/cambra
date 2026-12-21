//! The transactional slice of the unified phase: rewrite every `with begin():`
//! writer of a root cell into a **`get_prev_txn`-guarded `LetRec`** —
//! histories + commit records over the [`Type::Txn`] commit domain — which
//! [`crate::ccl::planning::plan_loops`] then destructures into the
//! `Transact{keys, writers, domain: Txn}` node the commit engine consumes.
//! This unifies the transaction path with the induction path (`For`/`MutWrite`
//! → a `get_prev_seq` `LetRec` → recognition → `Transact` → engine).
//!
//! **A program gets one store per set of mutable variables a transaction relates**, not one for
//! the whole program — the same shape the induction path has, where
//! `mut_elim::transform_loop` emits one letrec per loop. [`partition_keys`] states
//! the rule and why; [`plan_store`] plans each partition, and [`splice_stores`]
//! nests them into the continuation. Mutable variables nothing relates keep their own
//! commit clocks and their own completion.
//!
//! Runs post-inline (cross-function writers already landed at their call sites)
//! and *before* [`crate::ccl::mut_elim`], so the induction phase never sees a
//! transaction loop. Lowering emits each `with begin():` block — standalone or
//! as a `for` body — as a direct-mirror `ExprStmt(For{target, iter, block}, cont)`
//! whose block writes root cells (recognized by their α-unique binder
//! [`Name`] — the cell declarations [`crate::ccl::place::root_cells`] gathers from the
//! typed tree). This phase:
//!
//! 1. **strips** every such `For` site, building one [`WriterSite`] per site
//!    (its read/write footprint, its loop source, and a `{writes, __to_<defer>*}`
//!    decision lambda built from the block by threading read-your-writes ([`WriterWalk`])
//!    — each `<<` feed inside the transaction rides the decision as a `__to_<defer>` tap).
//!    This is the **same** writer/key building the direct fold used; only the assembly below
//!    differs.
//! 2. **partitions** the keys into commit stores ([`partition_keys`]) and
//!    **assembles** one `LetRec` per store (see [`plan_store`]): one **history** binding
//!    `hist_k : Txn ⇒ V = λ t → get_prev_txn(view, t, init)` per key — reading
//!    its writing site's commit stream (or self-guarded for a read-only key) —
//!    and one **commit-record** binding `commits_j : 𝐼 ⇒ {time, write_targets,
//!    decision}` per site, whose `decision` is the writer body applied to the
//!    snapshot `(hist_rk(begin(r)) …, source(r))` of the variables it reads, at commit
//!    time `begin(r)` (the [`Builtin::BeginTxn`] oracle). The `hist_k ↔
//!    commits_j` cycle crosses `get_prev_txn` once, so it is guarded.
//! 3. **places** the stores ([`splice_stores`]) and **hoists** each feed inside a
//!    transaction to `Feed(defer, tap)` over its tap binding, for `channelize` to route as
//!    an ordinary channel contribution.
//!
//! Recognition rebuilds the `Transact{domain: Txn}` node that op-conversion's
//! `build_commit_store` compiles to the commit engine (`CommitOperator` + fused
//! `TransactWriter`s in a cyclic `FanOut`). Every block that mentions a root
//! cell is a site, a block that only reads included, so every read of one is a
//! transaction's snapshot read. The one read outside a transaction is the surface
//! [`Builtin::AwaitFinal`] marker, which [`resolve_await_finals`] replaces with a
//! [`Builtin::FinalRead`] over the key's history binding. Each
//! `__to_<defer>` tap compiles to a value-stream keyed by the item its transaction ran for
//! (`body_tap_fields`).
//! A feed inside a transaction mirrors the induction phase's in-loop feeds
//! ([`crate::ccl::mut_elim`]).
//!
//! **A root cell is a declaration whose storage is [`crate::ccl::StorageKind::Cell`]; its
//! identity is its α-unique binder [`Name`].** Lowering sets the storage kind and types the
//! binder `Mut(V, Txn)`, whose domain is the commit order.
//! [`crate::ccl::place::root_cells`] collects the binders of the cell declarations on the
//! inlined, typed tree; every membership test here (footprint collection, `writes_any`) is
//! exact-`Name`. This is immune to shadowing — an unrelated local spelled the same has a
//! distinct binder identity — and sees cross-function variables whose writers were inlined
//! to their call site (see `src/ccl/design/mutability.md`, "`Mut` is a CCL type").

pub(crate) mod entry_accesses;
mod product_cells;
mod references;
pub(crate) use product_cells::split as split_product_cells;
pub(crate) use references::materialize_ref_accesses;

use crate::ccl::Label;
use crate::ccl::Occurrence;
use crate::ccl::RecordEntry;
use crate::ccl::infer::solver::Closed;
use crate::ccl::place::{Place, PlaceRoot};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use crate::ccl::Duplicate;
use crate::ccl::{
    BaseType, BinOpKind, Builtin, Expr, F_DECISION, F_TIME, F_WRITE, F_WRITE_TARGETS, FieldKey,
    Lit, LogicKind, Name, ProjKey, Type, TypedBinding, TypedExprNode, WriterSite,
    ccl_utils::{
        free_names_in_value, free_reads, history_ty, is_free, is_free_in_value, refresh_let_binder,
    },
    feed_nest::LoopFeed,
    mut_elim::{
        Declared, FeedSite, WriterParam, WriterWalk, binding, close_recurrence_group,
        fold_induction_loop, fun_parts, hoist_feeds, is_writing_case, tvar,
    },
    provenance,
    provenance::{Located, NodeId},
    subst::Subst,
};

/// Replace each root cell's address ([`Builtin::CellAddress`], what inference leaves of `ref(x)`)
/// with its opaque value of the compiler's `Ref`: the variant of the cell's declaration site with
/// a `Unit` key.
pub(crate) fn materialize_root_refs(mut expr: Expr) -> Expr {
    use crate::ccl::ccl_utils::{PredMemo, walk_held_terms_mut};
    fn materialize(expr: &mut Expr, memo: &PredMemo) -> bool {
        use TypedExprNode as Node;
        let mut changed = false;
        if let Node::Apply { function, .. } = &expr.node
            && let Node::Builtin(Builtin::CellAddress(cell)) = &function.node
        {
            let cell = Rc::clone(cell);
            let _recording = provenance::enter(
                expr.node_id(),
                "transact.root_ref",
                provenance::Nature::Machinery,
            );
            let key = crate::ccl::ccl_utils::unit_expr();
            let address = Expr::variant_ctor(cell.site.clone(), Occurrence::mint(), key).with_ty(
                crate::ccl::place::address_type(&cell.site, Type::Base(BaseType::Unit)),
            );
            expr.node = Node::NominalCtor {
                decl: cell.decl.clone(),
                ctor: "address".into(),
                payload: Box::new(address),
            };
            changed = true;
        }
        debug_assert!(
            !matches!(&expr.node, Node::Apply { function, .. }
                if matches!(function.node, Node::Builtin(Builtin::CellRef(_)))),
            "inference leaves every `ref(x)` as its cell's address"
        );
        expr.walk_children_mut(|child| changed |= materialize(child, memo));
        expr.walk_type_slots_mut(|ty| {
            changed |=
                walk_held_terms_mut(ty, memo, &(), &mut |term, memo| materialize(term, memo));
        });
        changed
    }

    if !crate::ccl::place::root_cells(&expr).is_empty() {
        materialize(&mut expr, &PredMemo::new());
    }
    expr
}

/// The value type `V` of a mutable variable reference. A root cell's binding and
/// its references inside a transaction are `Mut(V, Txn)`-typed after inference, but the
/// histories and commit records this phase emits — and the `final_or_default`
/// reads it rebinds — are over `V`. Peel a `Mut` wrapper (through transparent
/// outer refinements) to its value type; leave a non-`Mut` type untouched.
///
/// Mirrors [`crate::ccl::mut_elim`]'s `erase_mut`, the whole-tree backstop
/// that sweeps any residual `Mut` after this phase — but applied here, at the
/// value-type reads, so the emitted `LetRec` (and the `Transact` recognition
/// derives from it) is `Mut`-free by construction, never feeding a `Mut` type
/// into the commit engine.
///
/// Untouched includes a non-`Mut` type's refinements. A mutable variable holds a different value at
/// each position of its domain, so inference stamps the binder's value type without the
/// refinements any one contribution carries: a mutable variable seeded at `Int@100` binds
/// `Mut(Int, _)`, and a keyed one seeded at a concrete map binds
/// `Mut(Σ (σ : LosslessSubtypesOf(𝐾)). (σ ⤇ 𝑉), _)`.
fn mut_var_value_ty(mut ty: &Type) -> Type {
    while let Some(value) = ty.mut_value_type() {
        ty = value;
    }
    ty.clone()
}

/// A stripped `with begin():` writer site, before its decision body is built.
struct RawSite {
    /// The statement node the `with begin():` block was stripped from — the node
    /// every node built for this site parents on. Carried on the
    /// site rather than re-derived because the block is *disassembled* on the way
    /// to a writer: by [`build_writer`] the `Begin` and its `ExprStmt` are gone,
    /// and the decision body is the only surviving piece.
    parent: NodeId,
    /// The loop item binder (`for r in xs`); the synthetic singleton binder for a
    /// standalone transaction.
    target: TypedBinding,
    /// The loop's position, which the block reads where a reading in it takes its operand
    /// (`src/ccl/observe_world.rs`). In nested loops, the tuple of their positions.
    position: Name,
    /// How many loops stand around the site.
    loops: usize,
    /// The writer's iteration source (the loop's `iter`, or the synthesized `[unit]` for a
    /// standalone transaction), restricted to the positions where the branches around the
    /// block run ([`restrict_to_path`]). Its read view is `Fun(D, item)`. A loop over a feed
    /// holds the channel itself, typed `Feed` until `channelize`, so the phase reads the
    /// source's domain and item type through [`fun_parts`].
    source: Expr,
    /// The `with begin():` block body — a `Let`/`MutWrite`/`Case`/`Feed` chain
    /// ending in `Unit`, from which the decision lambda is built (feeds become
    /// `__to_<defer>` taps).
    block: Expr,
    /// Variable keys read (snapshot) in the block, first-read order — the body's
    /// snapshot parameters.
    read_keys: Vec<Name>,
    /// Variable keys written in the block, first-write order — the `writes` tuple.
    write_keys: Vec<Name>,
    footprint: crate::ccl::capabilities::Capabilities,
    additional_accesses: crate::ccl::capabilities::Capabilities,
    /// Induction accumulators written by this site's **enclosing loop** (siblings
    /// of the block, and induction writes lifted out of it). An accumulator the
    /// block reads that is in this set is *co-indexed* — written per request by
    /// the same loop, so it threads through the writer source (a request-indexed
    /// `zip`). One *not* in this set is written by a different, already-completed
    /// loop, so the read is that accumulator's final value, broadcast into every
    /// transaction (see [`build_writer`]).
    enclosing_writes: HashSet<Name>,
    /// For a block in value position, the feed its value rides and the binding it is read
    /// back through ([`BlockValue`]).
    value: Option<BlockValue>,
    /// The condition of the branches around the block where it reads an induction accumulator
    /// of the site's own loop. Such a value is the loop's, at each position, so
    /// [`build_writer`] gates the source on it once it has zipped the accumulators in, and
    /// not [`restrict_to_path`]. It reads the site's item binder and those accumulators.
    gate: Option<Expr>,
}

/// How the value of a `with begin():` block in value position (`x = with begin(): …`) leaves
/// the commit (`docs/chl-spec.md`, "A block is also the value it computes").
///
/// The block feeds its value to `defer` on its spine, which no channel declares: the feed makes
/// the value a tap of the decision, and every path feeds it, so every path commits, a path that
/// writes nothing committing its reads. [`plan_store`] binds the tap keyed by the item of the
/// site's source, as every tap, `commits_j ≫ .decision ≫ … ≫ .field : 𝐼 ⤇ …`, and `values` to
/// the value at each item. A standalone block's source is the singleton, and the
/// code after it reads its one value; a loop iterates `values` beside its source.
#[derive(Clone)]
struct BlockValue {
    /// The defer the block's value is fed to.
    defer: Name,
    /// The binding the code after the block reads the values through, `𝐼 ⤇ 𝑉`.
    values: Name,
    /// The tag the value carries where the transaction commits ([`TypedExprNode::Begin`]). Where it
    /// carries another, the writer writes nothing and sends no output.
    commits_on: Option<Label>,
}

/// One commit store's writer sites and the feeds inside their transactions, as [`run`] collects
/// them before the store is planned.
///
/// Each writer travels with the [`NodeId`] of the `with begin():` statement its
/// block was stripped from — the node its products parent on, which rides beside
/// [`WriterSite`] rather than on it because that type is shared IR that planning
/// rebuilds from a `Transact`. `site_feeds[j]` holds site `j`'s feeds, so
/// the two vectors stay index-parallel. The phase hoists each as
/// `Feed(defer, __hist ▷ .__to_<defer>)` for `channelize` to route, and a tap commits
/// with its transaction: an aborted decision appends nothing, so it contributes no reply.
type StoreWriters = (
    Vec<(NodeId, WriterSite)>,
    Vec<Vec<FeedSite>>,
    Vec<Option<BlockValue>>,
);

/// Compile transaction blocks and their cells into guarded histories and commit records.
/// The components of a product cell have separate histories in their cell's store.
///
/// `root_cells` holds the storage keys: the cells' binders, with each product cell replaced by
/// its component keys (`product_cells::split`).
pub fn run(expr: Expr, root_cells: &HashSet<Name>) -> Result<Expr, Located<String>> {
    let mut out = compile_blocks(expr, root_cells)?;
    // Every block is a commit site and every root cell a store's history, so
    // nothing runs a transaction, needs one, or reads or writes a root cell.
    crate::ccl::capabilities::discharge(&mut out, &|item| {
        use crate::ccl::capabilities::{Capability, Effect};
        use crate::ccl::infer::solver::traits::Trait;
        match item {
            Capability::Causes(e) => matches!(e, Effect::WriteCell(_) | Effect::RunTransaction),
            Capability::Requires(r) => {
                let t = r.trait_();
                *t == Trait::transaction() || *t == Trait::read_cell()
            }
            Capability::Every(top) => matches!(
                top.family,
                Some(
                    crate::ccl::capabilities::Family::WriteCell
                        | crate::ccl::capabilities::Family::ReadCell
                )
            ),
            Capability::Param(_) => false,
        }
    });
    Ok(out)
}

/// [`run`] up to its discharge: each block compiled to a commit site and each root
/// cell to a store's history.
fn compile_blocks(expr: Expr, root_cells: &HashSet<Name>) -> Result<Expr, Located<String>> {
    // Strip whenever a `with begin():` block is present. A block need not mention a
    // root cell — one that mentions none (`out << r`) must still be
    // unwrapped off the loop spine — so we cannot short-circuit on `root_cells` alone;
    // but with neither a mutable variable nor a block there is nothing to do.
    if root_cells.is_empty() && !contains_begin(&expr) {
        return Ok(expr);
    }
    // This phase finds a loop's writes on its statement spine. A write an inlined call makes sits
    // in the value of the binding that holds the call's result (`y = bump(&c)`), so a block in the
    // loop that reads `c` would read it as if the loop never wrote it. The letrec phase's
    // normalization moves the write onto the spine.
    let expr = flatten_begin_bodies(expr);
    let expr = crate::ccl::mut_elim::put_writes_on_spines(expr);
    // A function ending in a write leaves it bound to its output binder where it is inlined.
    let expr = crate::ccl::mut_elim::sequence_bound_writes(expr);
    if let Some((write, statement)) = write_off_a_spine(&expr) {
        return Err(Located::new(
            "this write or feed, reached through a call in a `with begin():` block, stands \
             where the block cannot order it among its own, such as a later `elif`'s condition, \
             a function value or a comprehension; that is not supported yet"
                .to_string(),
            write,
        )
        .with_related(statement, "the block reaches it through this"));
    }
    let (expr, fed) = snapshot_accumulator_reads(expr, root_cells);
    // Over the tree before its blocks are stripped, which leaves each block's body outside it.
    let mut declared = Declared::of(&expr);
    // Keys are ordered as their variables are declared: a store's keys, and each site's.
    let order = declaration_order(&expr, root_cells);
    let mut harvest = Stripped {
        domains: CellDomains::of(&expr, root_cells),
        fed: fed
            .iter()
            .map(|snapshot| {
                let values = Name::fresh(format!("__{}_values", snapshot.base()));
                (snapshot.clone(), values)
            })
            .collect(),
        ..Stripped::default()
    };
    let stripped = strip(expr, root_cells, None, &mut Path::default(), &mut harvest);
    // Post-strip invariants (release asserts, like the letrec-phase
    // post-conditions): every `Begin` was consumed (stripped into a site or
    // unwrapped), and no transactional write survives outside a block — a
    // survivor is a write requiring a `Transaction` no block supplies, which inference
    // refuses (`InferError::TransactionOutsideBlock`), and must never silently become a
    // shadowing `let` that hides committed values.
    assert!(
        !contains_begin(&stripped),
        "transact_phase: a `with begin():` block (`Begin`) survived stripping"
    );
    assert!(
        !writes_any(&stripped, root_cells),
        "transact_phase: a `MutWrite` to a root cell survived stripping — a write outside any \
         transaction, which inference should have refused"
    );
    // Stripping has moved each snapshot a block takes onto its loop. Those of nested loops are
    // fed from there, and every site reads them from their values.
    let Stripped {
        mut sites,
        fed: fed_values,
        ..
    } = harvest;
    for site in &sites {
        for snapshot in fed_values.keys() {
            assert!(
                !mentions_var(&site.block, snapshot)
                    && !site
                        .gate
                        .as_ref()
                        .is_some_and(|g| mentions_var(g, snapshot)),
                "transact_phase: a site reads the snapshot `{snapshot}` of nested loops other \
                 than from its values"
            );
        }
    }
    let (stripped, read_feeds) = feed_snapshots(stripped, &fed);
    let snapshot_values: HashMap<Name, Name> = read_feeds
        .into_iter()
        .map(|(feed, snapshot)| (feed, fed_values[&snapshot].clone()))
        .collect();
    let position = |k: &Name| order.iter().position(|d| d == k);
    for s in &mut sites {
        s.read_keys.sort_by_key(|k| position(k));
        s.write_keys.sort_by_key(|k| position(k));
    }
    let mentioned: HashSet<_> = sites
        .iter()
        .flat_map(|s| s.read_keys.iter().chain(&s.write_keys))
        .collect();
    // Every field of a cell with a store contributes to the cell's state.
    let record_roots: HashSet<_> = mentioned
        .iter()
        .filter_map(|k| k.cell_part().map(|(root, _)| root))
        .collect();
    let key_names: Vec<_> = order
        .iter()
        .filter(|key| {
            mentioned.contains(key)
                || key
                    .cell_part()
                    .is_some_and(|(root, _)| record_roots.contains(root))
        })
        .cloned()
        .collect();
    // A mutable variable **no site touches** has no commit history to complete, so its final
    // value is its seed — the empty-history case of `final_or_default`, with the
    // history known empty statically. Resolving those awaits here (rather than at the
    // history bindings, which such a mutable variable has none of) is also what makes the
    // no-site early return below safe: `await_final(pool)` with no `with begin():`
    // anywhere is that same program with `sites` empty.
    let mut stripped = stripped;
    // Gated on the **write** footprints, not on `key_names`: a key some transaction
    // only reads is a footprint key (`{reads ∪ writes}` is one store) yet nothing can write
    // it, so its final value is statically its seed just as an untouched variable's is.
    let written_roots: HashSet<_> = sites
        .iter()
        .flat_map(|s| s.write_keys.iter().map(storage_root))
        .collect();
    let written_keys: Vec<Name> = key_names
        .iter()
        .filter(|key| written_roots.contains(storage_root(key)))
        .cloned()
        .collect();
    resolve_writer_free_awaits(&mut stripped, &written_keys);

    if sites.is_empty() {
        assert!(
            !contains_await_final(&stripped),
            "transact_phase: an `await_final` marker survived a writer-free program — every \
             mutable variable in it is writer-free, so every marker resolves to a seed"
        );
        return Ok(stripped);
    }

    // Each key's tick-0 `init`, located at its `let` binding (the value type is
    // the init's type — the snapshot/write element type of that mutable variable).
    let mut key_init: HashMap<Name, MutVarDecl> = HashMap::new();
    collect_key_inits(&stripped, &key_names, &mut key_init);
    for k in &key_names {
        assert!(
            key_init.contains_key(k),
            "transact_phase: mutable variable key `{k}` has no declaration to fold (a cell is \
             declared at the top level)"
        );
    }
    // One commit store per set of keys some transaction relates (see [`partition_keys`]). A
    // site's keys are all of its own realm ([`CellDomains::reachable_from`]), so so are a store's.
    let groups = partition_keys(&key_names, &sites);

    // A store's own bindings may not depend on the completion of that same store.
    // Checked here rather than before the phase because the rule is per store, and the
    // partition is what says which awaits a given writer or seed is forbidden.
    check_store_acyclicity(&stripped, &sites, &key_init, &groups)?;

    // Fold induction loops whose accumulator a commit decision reads out of the
    // continuation and into an *outer* induction letrec: `commits(r)` is bound
    // inside the transaction letrec, so an accumulator it reads must be in scope
    // there — i.e. bound further out. Recognition then nests the two `Transact`s in
    // dependency order (induction outer, transaction inner) with no cross-domain
    // group logic. Each read accumulator is threaded through the writer source (a
    // `zip` of the loop iter and the accumulator's per-position view), which the
    // commit engine co-iterates. A non-entangled induction loop is left for
    // `mut_elim`.
    let cross_reads = cross_domain_reads(&sites, root_cells);
    let mut cross = CrossDomain::default();
    let mut stripped = fold_cross_domain_loops(
        stripped,
        &cross_reads,
        &snapshot_values,
        &mut declared,
        &mut cross,
    );

    // Fresh history-binding name per key, distinct from the surface variable so a read
    // of the history is not a self-reference; recognition keys the `Transact` off these.
    // Minted for every key at once, before any store is planned, because resolving an
    // await needs the *awaited* key's history name and the awaited key may belong to a
    // store planned later.
    let hist: HashMap<Name, Name> = key_names
        .iter()
        .map(|k| (k.clone(), Name::fresh_like(k)))
        .collect();

    // Resolve every `await_final` marker to a terminal read over its mutable variable's
    // history binding, seeds first. A seed is resolved to a *fixpoint* because one seed
    // may await a mutable variable whose own seed is an await (phase separation, chained); that
    // terminates because a seed can only await a mutable variable declared above it, so the
    // await relation on seeds is acyclic. The continuation is then one pass — its
    // markers read the finished seeds.
    //
    // Doing this before placement is what keeps placement await-blind: a resolved read
    // *names* a history binding, so [`StorePlan::is_read_by`] puts the statement inside
    // the right store with no await-specific logic.
    for _ in 0..=key_names.len() {
        if !key_init.values().any(|d| contains_await_final(&d.init)) {
            break;
        }
        for k in key_names.clone() {
            // The rewritten seed *replaces* the stash, so the copy Rust forces here
            // is a move rather than a duplication: preserve the ids, which the
            // stash already recorded against the key's `MutDecl`. The terminal
            // reads the rewrite mints are recorded inside `resolve_await_finals`.
            let mut init = key_init[&k].init.clone_preserving_ids();
            resolve_await_finals(&mut init, &hist, &key_init);
            key_init.get_mut(&k).expect("key seed present").init = init;
        }
    }
    assert!(
        !key_init.values().any(|d| contains_await_final(&d.init)),
        "transact_phase: a mutable variable seed still awaits after one resolution round per key — \
         the await relation on seeds must be acyclic"
    );
    resolve_await_finals(&mut stripped, &hist, &key_init);

    // Which store each site commits into: the one holding its footprint. Every key a
    // site touches is in one partition by construction, so any of them names it.
    let store_of = |s: &RawSite| {
        let k = s
            .write_keys
            .first()
            .or_else(|| s.read_keys.first())
            .expect("a writing site has a non-empty footprint");
        groups
            .iter()
            .position(|g| g.contains(k))
            .expect("a footprint key is in some partition")
    };

    // A monotone counter across **all** sites gives each tap field a name unique
    // within its mutable variable — two writers feeding the same defer contribute distinct
    // `__to_<defer>_k` keys, unioned by `channelize`. It stays global rather than
    // per-store so two stores' taps cannot collide either. Feeds are kept *per site*
    // (parallel to `writers`) so each tap binding reads its own commit-record stream.
    let mut feed_counter = 0usize;
    // Each writer travels with the statement node its block was stripped from, so
    // `plan_store` can parent that site's commit record on it. The parent rides
    // beside `WriterSite` rather than on it: `WriterSite` is shared IR that
    // planning rebuilds from a `Transact`, and what a recording names is
    // not a fact about the `Transact`.
    let mut per_store: Vec<StoreWriters> = (0..groups.len())
        .map(|_| (Vec::new(), Vec::new(), Vec::new()))
        .collect();
    for s in sites {
        let store = store_of(&s);
        let parent = s.parent;
        let g = provenance::enter(parent, "transact.writer", provenance::Nature::Expansion);
        let (writer, feeds, value) =
            build_writer(s, &key_init, &mut feed_counter, &cross.acc_views, &declared);
        drop(g);
        per_store[store].0.push((parent, writer));
        per_store[store].1.push(feeds);
        per_store[store].2.push(value);
    }

    let stores: Vec<StorePlan> = groups
        .into_iter()
        .zip(per_store)
        .map(|(keys, (writers, site_feeds, site_values))| {
            plan_store(keys, &hist, &key_init, writers, site_feeds, site_values)
        })
        .collect();

    let out = splice_stores(stripped, &stores, &key_init, cross);
    // Every `await_final` marker was resolved to a terminal read over a history
    // binding. A survivor would be a marker on a mutable variable this phase did not fold
    // into a key — it has no history to complete — and would reach op-conversion's
    // deliberate-error arm as an opaque builtin instead of being diagnosed here.
    assert!(
        !contains_await_final(&out),
        "transact_phase: an `await_final` marker survived — it names a mutable variable with no \
         commit history in any store"
    );
    Ok(out)
}

fn storage_root(key: &Name) -> &Name {
    key.cell_part().map_or(key, |(root, _)| root)
}

/// Partition the mutable variable keys into **commit stores**: one store per set of keys
/// that must commit and be sampled together.
///
/// A **transaction** is the unit that forces keys together, through its
/// footprint: its `{reads ∪ writes}` are read at one snapshot and advance at one commit
/// tick (atomicity), whether or not it writes. Nothing else forces sharing. The argument is in
/// `src/ccl/design/mutability.md`, "How many commit stores a program has".
///
/// Returns one key list per store, each in `key_names` order, the stores themselves
/// ordered by their first key's occurrence.
fn partition_keys(key_names: &[Name], sites: &[RawSite]) -> Vec<Vec<Name>> {
    // Union-find over key indices.
    let mut parent: Vec<usize> = (0..key_names.len()).collect();
    fn find(parent: &mut Vec<usize>, i: usize) -> usize {
        if parent[i] != i {
            let root = find(parent, parent[i]);
            parent[i] = root;
        }
        parent[i]
    }
    let index_of = |k: &Name| key_names.iter().position(|n| n == k);
    let union_all = |parent: &mut Vec<usize>, keys: &mut dyn Iterator<Item = usize>| {
        let mut first: Option<usize> = None;
        for i in keys {
            match first {
                None => first = Some(i),
                Some(f) => {
                    let (a, b) = (find(parent, f), find(parent, i));
                    parent[a] = b;
                }
            }
        }
    };
    for s in sites {
        union_all(
            &mut parent,
            &mut s
                .read_keys
                .iter()
                .chain(s.write_keys.iter())
                .map(|k| index_of(k).expect("a site's footprint key is a mutable variable key")),
        );
    }
    let mut first_for_root = HashMap::new();
    for (i, key) in key_names.iter().enumerate() {
        if let Some(first) = first_for_root.insert(storage_root(key), i) {
            let (a, b) = (find(&mut parent, first), find(&mut parent, i));
            parent[a] = b;
        }
    }
    // Group in `key_names` order, so each store's keys — and the stores
    // themselves — come out in first-occurrence order.
    let mut roots: Vec<usize> = Vec::new();
    let mut groups: Vec<Vec<Name>> = Vec::new();
    for (i, k) in key_names.iter().enumerate() {
        let r = find(&mut parent, i);
        match roots.iter().position(|x| *x == r) {
            Some(g) => groups[g].push(k.clone()),
            None => {
                roots.push(r);
                groups.push(vec![k.clone()]);
            }
        }
    }
    groups
}

/// Induction loops folded out of the transaction continuation so a commit
/// decision can read an induction accumulator at its request position (`acc(r)`).
/// Each folded loop's history joins `bindings` as its own single-binding
/// induction letrec wrapped *around* the transaction letrec; its trailing final
/// reads and feed hoists go in the shared innermost body (the same shape
/// `mut_elim`'s `transform_loop` emits, so recognition handles it
/// unchanged), and `acc_views` carries each cross-read accumulator's per-position
/// value stream for the writer-source zip.
#[derive(Default)]
struct CrossDomain {
    bindings: Vec<(TypedBinding, Expr)>,
    /// The `ExprStmt` each `bindings` entry was folded out of, index-parallel
    /// with it — the parent for the letrec [`wrap_cross_domain`] builds
    /// around that binding. It rides beside `bindings` rather than inside for
    /// the same reason a writer's parent rides beside its `WriterSite`: the
    /// binding is IR that recognition rebuilds, and what a recording names is not
    /// a fact about it.
    parents: Vec<NodeId>,
    reads: Vec<(TypedBinding, Expr)>,
    feeds: Vec<LoopFeed>,
    acc_views: HashMap<Name, CrossAcc>,
}

/// A folded cross-read induction accumulator, with both realizations a commit
/// decision might need:
/// - `view` — its request-indexed value stream `Fun(loop_domain, V)`, zipped
///   into the writer source when the read is **co-indexed** (the accumulator is
///   written by the txn's own loop).
/// - `final_var` — the `let`-bound final value (`final_or_default` over the
///   completed history), in scope in the writer body via [`CrossDomain::reads`],
///   substituted for the read when it is **cross-domain** (a different loop's
///   completed accumulator, broadcast into every transaction).
struct CrossAcc {
    view: Expr,
    value_ty: Type,
    final_var: Name,
}

/// Every `Var` a transaction reads that is not a root cell — the
/// candidate induction accumulators. [`fold_cross_domain_loops`] confirms each by
/// intersecting with the actual loop-`MutWrite` targets (names are α-unique, so a
/// match is the same variable).
fn cross_domain_reads(sites: &[RawSite], root_cells: &HashSet<Name>) -> HashSet<Name> {
    fn collect(e: &Expr, root_cells: &HashSet<Name>, out: &mut HashSet<Name>) {
        if let TypedExprNode::Var(n) = &e.node
            && !root_cells.contains(n)
        {
            out.insert(n.clone());
        }
        e.walk_children(|c| collect(c, root_cells, out));
    }
    let mut names = HashSet::new();
    for s in sites {
        collect(&s.block, root_cells, &mut names);
        if let Some(gate) = &s.gate {
            collect(gate, root_cells, &mut names);
        }
    }
    names
}

/// Fold each residual induction `For` that writes a cross-read accumulator, or feeds a snapshot
/// of nested loops (`snapshot_values`, from each snapshot's feed to the values a site reads it
/// from), into `out` (see [`CrossDomain`]), removing the `For` from the tree and re-pointing its
/// continuation's trailing reads at the extracted finals.
fn fold_cross_domain_loops(
    expr: Expr,
    cross_reads: &HashSet<Name>,
    snapshot_values: &HashMap<Name, Name>,
    declared: &mut Declared,
    out: &mut CrossDomain,
) -> Expr {
    if let TypedExprNode::ExprStmt { expr: effect, .. } = &expr.node
        && let TypedExprNode::For { body, .. } = &effect.node
        && (writes_any(body, cross_reads) || feeds_any(body, snapshot_values))
    {
        let stmt_id = expr.node_id();
        let TypedExprNode::ExprStmt {
            expr: effect,
            body: cont,
        } = expr.node
        else {
            unreachable!("guarded above")
        };
        let effect_id = effect.node_id();
        let TypedExprNode::For {
            position,
            target,
            iter,
            body,
        } = effect.node
        else {
            unreachable!("guarded above")
        };
        // The recording names the statement: everything the fold builds stands in for it,
        // and it leaves the tree entirely. `blame` names the `For` so the products
        // resolve to the loop keyword's span rather than the statement's. Both
        // choices mirror `mut_elim`'s `letrec.loop`, which records the *same*
        // `fold_induction_loop` call for a loop that stays in that pass.
        let g = provenance::enter(
            stmt_id,
            "transact.cross_domain_fold",
            provenance::Nature::Expansion,
        );
        g.blame(&[effect_id]);
        let fold = fold_induction_loop(&position, &target, &iter, *body, declared);
        for (i, acc) in fold.accs.iter().enumerate() {
            if cross_reads.contains(&acc.name) {
                let final_var = fold
                    .renames
                    .iter()
                    .find(|(a, _)| *a == acc.name)
                    .map(|(_, x)| x.clone())
                    .expect("a folded cross-read accumulator has a final-value rename");
                out.acc_views.insert(
                    acc.name.clone(),
                    CrossAcc {
                        view: fold.acc_view(i),
                        value_ty: acc.ty.clone(),
                        final_var,
                    },
                );
            }
        }
        // A snapshot's feed holds its values keyed by the positions of the loops around the read,
        // one collection over the tuple of them once flattened: the values a site reads the
        // snapshot from ([`Stripped::fed`]).
        let (snapshot_feeds, feeds): (Vec<LoopFeed>, Vec<LoopFeed>) = fold
            .feed_views
            .into_iter()
            .partition(|feed| snapshot_values.contains_key(&feed.defer));
        for LoopFeed {
            defer,
            view,
            levels,
            ..
        } in snapshot_feeds
        {
            let view = view.flatten(levels).value;
            let values = binding(snapshot_values[&defer].clone(), view.ty.clone());
            out.reads.push((values, view));
        }
        drop(g);
        let mut cont = *cont;
        for (acc, x_final) in &fold.renames {
            rename_var_uses(&mut cont, acc, x_final);
            declared.advance(acc, x_final);
        }
        out.bindings.push(fold.binding);
        out.parents.push(stmt_id);
        out.reads.extend(fold.reads);
        out.feeds.extend(feeds);
        return fold_cross_domain_loops(cont, cross_reads, snapshot_values, declared, out);
    }
    let mut expr = expr;
    expr.map_children(|c| fold_cross_domain_loops(c, cross_reads, snapshot_values, declared, out));
    expr
}

/// Whether the subtree holds a feed to a channel in `channels`' keys.
fn feeds_any(e: &Expr, channels: &HashMap<Name, Name>) -> bool {
    if let TypedExprNode::Feed { name, .. } = &e.node
        && channels.contains_key(name)
    {
        return true;
    }
    e.any_child(|c| feeds_any(c, channels))
}

/// Each snapshot in `fed`, a snapshot of nested loops ([`snapshot_accumulator_reads`]), fed to a
/// channel of its own after each write. A variable written in an inner loop holds one value per
/// position of the loops around it only within the fold of the outer loop, while a feed's values
/// ride out of every loop around it keyed by their positions (`mut_elim`'s writer walk). A site
/// reads the snapshot from the feed's values ([`Stripped::fed`]), so no channel declares the
/// feed. The variable stays for the code of the loops that reads it, such as the test of a branch
/// around a site. Returns each feed with the snapshot it holds.
fn feed_snapshots(expr: Expr, fed: &HashSet<Name>) -> (Expr, HashMap<Name, Name>) {
    fn walk(mut e: Expr, feeds: &HashMap<Name, Name>) -> Expr {
        if let TypedExprNode::ExprStmt { expr: effect, .. } = &e.node
            && let TypedExprNode::MutWrite {
                place:
                    Place {
                        root: PlaceRoot::Binding(name),
                        ..
                    },
                value,
            } = &effect.node
            && let Some(channel) = feeds.get(name)
        {
            let (snapshot, row) = (name.clone(), value.ty.clone());
            let stmt_id = e.node_id();
            let TypedExprNode::ExprStmt { body, .. } = &mut e.node else {
                unreachable!("matched above")
            };
            let rest = walk(std::mem::take(&mut **body), feeds);
            let _g = provenance::enter(
                stmt_id,
                "transact.snapshot_feed",
                provenance::Nature::Machinery,
            );
            let mut feed = Expr::feed(
                channel.clone(),
                Occurrence::mint(),
                tvar(&snapshot, row.clone()),
            )
            .with_ty(Type::Base(BaseType::Unit));
            if let TypedExprNode::Feed { row: slot, .. } = &mut feed.node {
                *slot = row;
            }
            let ty = rest.ty.clone();
            **body = Expr::expr_stmt(feed, rest)
                .with_ty(ty)
                .absorbing_children_capabilities();
            return e.absorbing_children_capabilities();
        }
        assert!(
            !matches!(
                &e.node,
                TypedExprNode::MutWrite {
                    place: Place {
                        root: PlaceRoot::Binding(name),
                        ..
                    },
                    ..
                } if feeds.contains_key(name)
            ),
            "transact_phase: a snapshot of nested loops is written off its loop's spine"
        );
        e.map_children(|c| walk(c, feeds));
        e.absorbing_children_capabilities()
    }
    if fed.is_empty() {
        return (expr, HashMap::new());
    }
    let by_snapshot: HashMap<Name, Name> = fed
        .iter()
        .map(|snapshot| {
            (
                snapshot.clone(),
                Name::fresh(format!("__{}_feed", snapshot.base())),
            )
        })
        .collect();
    let expr = walk(expr, &by_snapshot);
    let read_feeds = by_snapshot
        .into_iter()
        .map(|(snapshot, channel)| (channel, snapshot))
        .collect();
    (expr, read_feeds)
}

/// The induction accumulators a loop body writes: every `MutWrite` target that
/// is not a root cell (including induction writes lifted from inside a
/// `with begin():` block, which `strip` moves onto the loop spine). Used to tell
/// a *co-indexed* accumulator read in a commit decision (written per request by
/// the txn's own loop → threaded through the writer source) from a *cross-domain*
/// read (written by a different, completed loop → its final value broadcast).
fn loop_induction_writes(body: &Expr, root_cells: &HashSet<Name>) -> HashSet<Name> {
    fn go(e: &Expr, root_cells: &HashSet<Name>, out: &mut HashSet<Name>) {
        if let TypedExprNode::MutWrite {
            place:
                Place {
                    root: PlaceRoot::Binding(name),
                    ..
                },
            ..
        } = &e.node
            && !root_cells.contains(name)
        {
            out.insert(name.clone());
        }
        e.walk_children(|c| go(c, root_cells, out));
    }
    let mut out = HashSet::new();
    go(body, root_cells, &mut out);
    out
}

/// Whether the subtree holds a `MutWrite` to a name in `names`.
fn writes_any(e: &Expr, names: &HashSet<Name>) -> bool {
    if let TypedExprNode::MutWrite {
        place: Place {
            root: PlaceRoot::Binding(name),
            ..
        },
        ..
    } = &e.node
        && names.contains(name)
    {
        return true;
    }
    e.any_child(|c| writes_any(c, names))
}

/// Rename `Var(from)` → `Var(to)` in a folded loop's continuation (no `MutWrite`
/// to `from` survives past the loop, so only reads are re-pointed).
fn rename_var_uses(e: &mut Expr, from: &Name, to: &Name) {
    if let TypedExprNode::Var(n) = &mut e.node {
        if n == from {
            *n = to.clone();
        }
        return;
    }
    e.walk_children_mut(|c| rename_var_uses(c, from, to));
}

/// Give each read of a loop's induction accumulator that a site takes, where the loop writes the
/// accumulator again later in the iteration, a variable of its own written just before the
/// read with the accumulator's value there.
///
/// A site reads an accumulator of its own loop through the accumulator's per-position view
/// ([`CrossAcc::view`]), which holds its value at the end of each iteration. That is its value
/// at the read only where nothing writes it after the read in the iteration. The snapshot `𝑛′`
/// is written at the read and nowhere else, so its view holds the value there whatever the
/// loop does around it. A site takes a read in its block, in the test of a branch around it,
/// whose condition gates its source ([`RawSite::gate`]), and in a binding of the loop's body it
/// copies ([`restrict_to_path`]).
///
/// In nested loops a site reads each accumulator of the loops around it through a snapshot,
/// written where the read stands, in whichever of the loops that is. The snapshots of a loop
/// holding such a site are returned: each is also fed, and its feed's values ride out of the loops
/// keyed by their positions ([`feed_snapshots`]).
fn snapshot_accumulator_reads(expr: Expr, root_cells: &HashSet<Name>) -> (Expr, HashSet<Name>) {
    fn histories(e: &Expr, out: &mut HashMap<Name, Type>) {
        if let TypedExprNode::MutDecl { binding, .. } = &e.node {
            out.insert(binding.name.clone(), binding.ty.clone());
        }
        e.walk_children(|c| histories(c, out));
    }
    let mut history = HashMap::new();
    histories(&expr, &mut history);
    let snapshot = Snapshot {
        root_cells,
        history,
        minted: std::cell::Cell::new(0),
        fed: std::cell::RefCell::new(HashSet::new()),
    };
    let expr = snapshot.walk(expr);
    (expr, snapshot.fed.into_inner())
}

/// The names among `names` that `take` selects and `e` reads, in its value or in a refinement of
/// one of its types, such as a comprehension's filter ([`is_free`]), in name order.
fn read_among(e: &Expr, names: &HashSet<Name>, take: impl Fn(&Name) -> bool) -> Vec<Name> {
    let mut read: Vec<Name> = names
        .iter()
        .filter(|n| take(n) && is_free(n, e))
        .cloned()
        .collect();
    read.sort();
    read
}

/// Rename the reads of `from` in `e`, in its value and its types, to `to`.
fn rename_read(e: &mut Expr, from: &Name, to: &Name) {
    let _g = provenance::enter(
        e.node_id(),
        "transact.snapshot_accumulator",
        provenance::Nature::Machinery,
    );
    Subst::id().extended_rename(from, to).rewrite_expr(e);
}

/// Whether a loop in `body`, a loop's body, holds a block: a site in nested loops. A
/// comprehension is a loop ([`comprehension`]).
fn holds_a_nested_site(body: &Expr) -> bool {
    if let TypedExprNode::For { body, .. } = &body.node
        && contains_begin(body)
    {
        return true;
    }
    if holds_a_comprehension_site(body) {
        return true;
    }
    body.any_child(holds_a_nested_site)
}

/// Whether `e` holds a comprehension whose element holds a block.
fn holds_comprehension_site(e: &Expr) -> bool {
    holds_a_comprehension_site(e) || e.any_child(holds_comprehension_site)
}

/// Whether `e` is a comprehension whose element holds a block ([`comprehension`]).
fn holds_a_comprehension_site(e: &Expr) -> bool {
    comprehension(e).is_some_and(|(map, _)| {
        let (_, _, _, element) = comprehension_map(map).expect("a comprehension's map");
        contains_begin(element)
    })
}

/// [`snapshot_accumulator_reads`]' walk: `history` is each mutable variable's binder type.
struct Snapshot<'a> {
    root_cells: &'a HashSet<Name>,
    history: HashMap<Name, Type>,
    /// How many snapshots the walk has minted: a recurrence's record keys its accumulators by
    /// spelling, so each snapshot is spelled apart from the accumulator and every other.
    minted: std::cell::Cell<usize>,
    /// The snapshots of the loops holding a site in nested loops.
    fed: std::cell::RefCell<HashSet<Name>>,
}

impl Snapshot<'_> {
    /// A fresh snapshot of `n`.
    fn fresh(&self, n: &Name) -> Name {
        let k = self.minted.get();
        self.minted.set(k + 1);
        Name::fresh(format!("__{}_at{k}", n.base()))
    }
}

impl Snapshot<'_> {
    /// Every loop in `e` that holds a block, its body's reads snapshotted.
    fn walk(&self, mut e: Expr) -> Expr {
        if let TypedExprNode::ExprStmt { expr: effect, .. } = &e.node
            && matches!(effect.node, TypedExprNode::For { .. })
            && contains_begin(effect)
        {
            let stmt_id = e.node_id();
            let ty = e.ty.clone();
            let TypedExprNode::ExprStmt { expr: effect, body } = e.node else {
                unreachable!("matched above")
            };
            let mut snapshots = Vec::new();
            let effect = self.in_loop(*effect, &mut snapshots);
            if let TypedExprNode::For { body, .. } = &effect.node
                && holds_a_nested_site(body)
            {
                self.fed
                    .borrow_mut()
                    .extend(snapshots.iter().map(|(snapshot, _)| snapshot.clone()));
            }
            let rest = self.walk(*body);
            let stmt = Expr::expr_stmt_preserving(stmt_id, effect, rest)
                .with_ty(ty.clone())
                .absorbing_children_capabilities();
            let _g = provenance::enter(
                stmt_id,
                "transact.snapshot_accumulator",
                provenance::Nature::Machinery,
            );
            return snapshots
                .into_iter()
                .rev()
                .fold(stmt, |inner, (snapshot, of)| {
                    let init = self.read(&of);
                    let history = self.history[&of].clone();
                    Expr::mut_decl(snapshot, Occurrence::mint(), history, init, inner)
                        .with_ty(ty.clone())
                        .absorbing_children_capabilities()
                });
        }
        e.map_children(|c| self.walk(c));
        e.absorbing_children_capabilities()
    }

    /// The loop statement `effect` with its body's reads snapshotted, pushing each snapshot
    /// and the accumulator it holds onto `snapshots`.
    fn in_loop(&self, mut effect: Expr, snapshots: &mut Vec<(Name, Name)>) -> Expr {
        let TypedExprNode::For { body, .. } = &mut effect.node else {
            unreachable!("called on a loop")
        };
        let accumulators: HashSet<Name> = loop_induction_writes(body, self.root_cells)
            .into_iter()
            .filter(|n| !n.is_exception_loop())
            .collect();
        if !accumulators.is_empty() {
            let copied = site_reads(body);
            // A binding a site in an inner loop copies is read through a snapshot whatever the
            // iteration writes after it ([`snapshot_accumulator_reads`]).
            let forced = nested_site_reads(body);
            let taken = std::mem::take(&mut **body);
            **body = self.spine(
                taken,
                &accumulators,
                &copied,
                &forced,
                &HashSet::new(),
                snapshots,
            );
        }
        effect.absorbing_children_capabilities()
    }

    /// The spine `e` of a loop's body, `after` holding the accumulators written after it in
    /// the iteration. The bindings in `forced` are read through snapshots whatever the iteration
    /// writes after them.
    fn spine(
        &self,
        e: Expr,
        accumulators: &HashSet<Name>,
        copied: &HashSet<Name>,
        forced: &HashSet<Name>,
        after: &HashSet<Name>,
        snapshots: &mut Vec<(Name, Name)>,
    ) -> Expr {
        let node_id = e.node_id();
        let ty = e.ty.clone();
        match e.node {
            TypedExprNode::ExprStmt { expr: effect, body } => {
                let later = self.later(&body, accumulators, after);
                let body = self.spine(*body, accumulators, copied, forced, after, snapshots);
                let (writes, effect) = self.statement(
                    *effect,
                    accumulators,
                    copied,
                    forced,
                    false,
                    &later,
                    snapshots,
                );
                let stmt = Expr::expr_stmt_preserving(node_id, effect, body)
                    .with_ty(ty)
                    .absorbing_children_capabilities();
                self.prepend(writes, stmt, node_id)
            }
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                let mut later = self.later(&body, accumulators, after);
                let body = self.spine(*body, accumulators, copied, forced, after, snapshots);
                let is_forced = forced.contains(&binding.name);
                let read_by_a_site = is_forced || copied.contains(&binding.name);
                if is_forced {
                    later = accumulators.clone();
                }
                let (writes, bound_expr) = self.statement(
                    *bound_expr,
                    accumulators,
                    copied,
                    forced,
                    read_by_a_site,
                    &later,
                    snapshots,
                );
                let stmt = Expr::let_in_preserving(node_id, binding, bound_expr, body)
                    .with_ty(ty)
                    .absorbing_children_capabilities();
                self.prepend(writes, stmt, node_id)
            }
            TypedExprNode::MutDecl { .. } => {
                let mut e = Expr { node: e.node, ..e };
                let TypedExprNode::MutDecl { body, .. } = &mut e.node else {
                    unreachable!("matched above")
                };
                let taken = std::mem::take(&mut **body);
                **body = self.spine(taken, accumulators, copied, forced, after, snapshots);
                e.absorbing_children_capabilities()
            }
            node => {
                let e = Expr { node, ..e };
                let (writes, e) =
                    self.statement(e, accumulators, copied, forced, false, after, snapshots);
                self.prepend(writes, e, node_id)
            }
        }
    }

    /// The accumulators written in `rest` or after it.
    fn later(
        &self,
        rest: &Expr,
        accumulators: &HashSet<Name>,
        after: &HashSet<Name>,
    ) -> HashSet<Name> {
        loop_induction_writes(rest, self.root_cells)
            .into_iter()
            .filter(|n| accumulators.contains(n))
            .chain(after.iter().cloned())
            .collect()
    }

    /// A statement, or a binding's value, on the spine with the accumulators in `after` written
    /// later in the iteration: its snapshotted reads, and the snapshot writes it needs first.
    /// A block's reads, a branch's tests, and a value a site may copy are snapshotted.
    #[expect(
        clippy::too_many_arguments,
        reason = "the statement, the loop's accumulators and the reads to snapshot"
    )]
    fn statement(
        &self,
        mut e: Expr,
        accumulators: &HashSet<Name>,
        copied: &HashSet<Name>,
        forced: &HashSet<Name>,
        read_by_a_site: bool,
        after: &HashSet<Name>,
        snapshots: &mut Vec<(Name, Name)>,
    ) -> (Vec<(Name, Name)>, Expr) {
        let mut writes = Vec::new();
        // A block's reads of a loop variable it writes itself get their snapshots inside the
        // block ([`Snapshot::snapshot_reads_of_its_own_writes`]). The snapshots below are taken
        // ahead of the block.
        let own = loop_induction_writes(&e, self.root_cells);
        if let TypedExprNode::Begin { body, .. } = &mut e.node {
            let own: HashSet<Name> = own.intersection(accumulators).cloned().collect();
            if !own.is_empty() {
                let taken = std::mem::take(&mut **body);
                **body = self
                    .snapshot_reads_of_its_own_writes(taken, &own, after, snapshots)
                    .0;
            }
        }
        let read_later = |n: &Name| after.contains(n) && !own.contains(n);
        let holds_a_block = contains_begin(&e);
        let holds_a_comprehension = holds_a_block && holds_comprehension_site(&e);
        match &mut e.node {
            TypedExprNode::Begin { .. } => {
                self.snapshot_in(&mut e, accumulators, read_later, snapshots, &mut writes)
            }
            TypedExprNode::Case {
                scrutinee,
                branches,
                ..
            } if contains_begin_in(branches) => {
                // The tests run where the branch stands; a write in any arm comes after them. A
                // site in a loop in an arm reads every accumulator through a snapshot.
                let in_arms: HashSet<Name> =
                    if branches.iter().any(|b| holds_a_nested_site(&b.body)) {
                        accumulators.clone()
                    } else {
                        branches
                            .iter()
                            .flat_map(|b| loop_induction_writes(&b.body, self.root_cells))
                            .filter(|n| accumulators.contains(n))
                            .chain(after.iter().cloned())
                            .collect()
                    };
                let mut tests = Vec::new();
                let mut guard_snapshot = |e: &mut Expr, writes: &mut Vec<(Name, Name)>| {
                    for n in read_among(e, accumulators, |n| in_arms.contains(n)) {
                        let fresh = writes
                            .iter()
                            .chain(tests.iter())
                            .find(|(_, of): &&(Name, Name)| *of == n)
                            .map(|(fresh, _)| fresh.clone())
                            .unwrap_or_else(|| {
                                let fresh = self.fresh(&n);
                                tests.push((fresh.clone(), n.clone()));
                                fresh
                            });
                        rename_read(e, &n, &fresh);
                    }
                };
                if let Some(scrutinee) = scrutinee {
                    guard_snapshot(scrutinee, &mut writes);
                }
                for branch in branches.iter_mut() {
                    guard_snapshot(&mut branch.guard, &mut writes);
                }
                snapshots.extend(tests.iter().cloned());
                writes.extend(tests);
                for branch in branches.iter_mut() {
                    let taken = std::mem::take(&mut branch.body);
                    branch.body = self.spine(taken, accumulators, copied, forced, after, snapshots);
                }
            }
            // An inner loop holding a block: a site in it reads every accumulator of the loops
            // around it through a snapshot written where the read stands, its own included. Its
            // source runs where the loop stands, before the loop writes anything.
            TypedExprNode::For { iter, body, .. } if contains_begin(body) => {
                self.snapshot_in(iter, accumulators, |_| true, snapshots, &mut writes);
                let mut inner = accumulators.clone();
                inner.extend(
                    loop_induction_writes(body, self.root_cells)
                        .into_iter()
                        .filter(|n| !n.is_exception_loop()),
                );
                let copied = site_reads(body);
                let taken = std::mem::take(&mut **body);
                **body = self.spine(taken, &inner, &copied, &copied, &inner, snapshots);
            }
            // A comprehension holding a block is a loop around a site, and its element writes no
            // accumulator: every read in the statement stands where the statement does.
            _ if holds_a_comprehension => self.snapshot_in(
                &mut e,
                accumulators,
                |n| !own.contains(n),
                snapshots,
                &mut writes,
            ),
            _ if holds_a_block => {}
            // A binding a site copies: its reads are snapshotted where it stands.
            _ if read_by_a_site => {
                self.snapshot_in(&mut e, accumulators, read_later, snapshots, &mut writes)
            }
            _ => {}
        }
        (writes, e.absorbing_children_capabilities())
    }

    /// Rename each read in `e` of one of `accumulators` that `take` selects to a fresh snapshot,
    /// pushed with the accumulator it holds onto `snapshots` and onto `writes`, the snapshot
    /// writes `e` needs first.
    fn snapshot_in(
        &self,
        e: &mut Expr,
        accumulators: &HashSet<Name>,
        take: impl Fn(&Name) -> bool,
        snapshots: &mut Vec<(Name, Name)>,
        writes: &mut Vec<(Name, Name)>,
    ) {
        for n in read_among(e, accumulators, take) {
            let fresh = self.fresh(&n);
            rename_read(e, &n, &fresh);
            snapshots.push((fresh.clone(), n.clone()));
            writes.push((fresh, n));
        }
    }

    /// Make each read in a block of a loop variable the block itself writes see the variable's
    /// value at the read. `e` is the block's statements, `own` the loop variables the block
    /// writes, and `after` the loop variables the iteration writes after the block.
    ///
    /// A block reads a loop variable's value at the end of the iteration. A read followed by
    /// another write of the variable, in the block or later in the iteration, would see that
    /// write, so the read is renamed to a snapshot written just before it inside the block:
    ///
    /// ```text
    /// with begin():                      with begin():
    ///     pool := pool - n                   __n_at0 := n
    ///     n := n + r          becomes        pool := pool - __n_at0
    ///                                        n := n + r
    /// ```
    ///
    /// [`partition_txn_by_domain`] then moves `__n_at0 := n` and `n := n + r` out of the block,
    /// onto the loop just after it, in that order. `__n_at0` holds `n` as the read saw it. A read
    /// that only feeds one of the moved writes, such as the `n` in `n := n + r`, moves with that
    /// write and needs no snapshot.
    ///
    /// Returns the rewritten statements and the names free in the part of them
    /// [`partition_txn_by_domain`] keeps in the block. A binding outside that part feeds only
    /// moved writes.
    fn snapshot_reads_of_its_own_writes(
        &self,
        e: Expr,
        own: &HashSet<Name>,
        after: &HashSet<Name>,
        snapshots: &mut Vec<(Name, Name)>,
    ) -> (Expr, BTreeSet<Name>) {
        let node_id = e.node_id();
        let ty = e.ty.clone();
        let later = |rest: &Expr| -> HashSet<Name> {
            loop_induction_writes(rest, self.root_cells)
                .into_iter()
                .chain(after.iter().cloned())
                .filter(|n| own.contains(n))
                .collect()
        };
        match e.node {
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                let later = later(&body);
                let (body, mut kept) =
                    self.snapshot_reads_of_its_own_writes(*body, own, after, snapshots);
                let mut bound_expr = *bound_expr;
                let mut writes = Vec::new();
                if kept.remove(&binding.name) {
                    writes = self.rename_reads_to_snapshots(&mut bound_expr, &later, snapshots);
                    kept.extend(free_names_in_value(&bound_expr));
                }
                let stmt = Expr::let_in_preserving(node_id, binding, bound_expr, body)
                    .with_ty(ty)
                    .absorbing_children_capabilities();
                (self.prepend(writes, stmt, node_id), kept)
            }
            TypedExprNode::ExprStmt { expr: effect, body } => {
                let later = later(&body);
                let (body, mut kept) =
                    self.snapshot_reads_of_its_own_writes(*body, own, after, snapshots);
                let mut effect = *effect;
                let mut writes = Vec::new();
                let lifted = matches!(&effect.node, TypedExprNode::MutWrite {
                    place: Place { root: PlaceRoot::Binding(name), .. }, ..
                } if !self.root_cells.contains(name));
                if !lifted {
                    writes = self.rename_reads_to_snapshots(&mut effect, &later, snapshots);
                    kept.extend(free_names_in_value(&effect));
                }
                let stmt = Expr::expr_stmt_preserving(node_id, effect, body)
                    .with_ty(ty)
                    .absorbing_children_capabilities();
                (self.prepend(writes, stmt, node_id), kept)
            }
            TypedExprNode::MutDecl { .. } => {
                unreachable!("lowering declares no mutable variable inside a `with begin():` block")
            }
            node => {
                let mut e = Expr { node, ..e };
                let later = own.intersection(after).cloned().collect();
                let writes = self.rename_reads_to_snapshots(&mut e, &later, snapshots);
                let kept = free_names_in_value(&e);
                (
                    self.prepend(writes, e.absorbing_children_capabilities(), node_id),
                    kept,
                )
            }
        }
    }

    /// Rename each read in `e` of a loop variable in `later` to a fresh snapshot of it, and return
    /// the snapshot writes that go just before `e`.
    fn rename_reads_to_snapshots(
        &self,
        e: &mut Expr,
        later: &HashSet<Name>,
        snapshots: &mut Vec<(Name, Name)>,
    ) -> Vec<(Name, Name)> {
        let mut writes = Vec::new();
        for n in free_names_in_value(e) {
            if later.contains(&n) {
                let fresh = self.fresh(&n);
                rename_var_uses(e, &n, &fresh);
                snapshots.push((fresh.clone(), n.clone()));
                writes.push((fresh, n));
            }
        }
        writes
    }

    /// `stmt` after a write of each snapshot in `writes`, in order.
    fn prepend(&self, writes: Vec<(Name, Name)>, stmt: Expr, at: NodeId) -> Expr {
        if writes.is_empty() {
            return stmt;
        }
        let _g = provenance::enter(
            at,
            "transact.snapshot_accumulator",
            provenance::Nature::Machinery,
        );
        let unit_ty = Type::Base(BaseType::Unit);
        writes.into_iter().rev().fold(stmt, |rest, (snapshot, of)| {
            let write = Expr::mut_write(snapshot.clone(), Occurrence::mint(), self.read(&of))
                .with_ty(unit_ty.clone())
                .doing_of_its_own(&crate::ccl::capabilities::Capabilities::known(
                    crate::ccl::capabilities::CapabilitySet {
                        causes: [crate::ccl::capabilities::Effect::Write(snapshot.into())].into(),
                        ..Default::default()
                    },
                ));
            let ty = rest.ty.clone();
            Expr::expr_stmt(write, rest)
                .with_ty(ty)
                .absorbing_children_capabilities()
        })
    }

    /// `let 𝑣 ^= 𝑛 in 𝑣`: the value the mutable variable `n` holds where this stands.
    fn read(&self, n: &Name) -> Expr {
        let history = self.history[n].clone();
        let value_ty = mut_var_value_ty(&history);
        let mention =
            tvar(n, history).doing_of_its_own(&crate::ccl::capabilities::Capabilities::known(
                crate::ccl::capabilities::CapabilitySet {
                    requires: [crate::ccl::capabilities::Requirement::read(n.clone())].into(),
                    ..Default::default()
                },
            ));
        let read = TypedBinding {
            transparency: crate::ccl::BindingTransparency::Opaque,
            ..binding(Name::fresh_like(n), value_ty.clone())
        };
        let at = tvar(&read.name, value_ty.clone());
        Expr::let_in(read, mention, at).with_ty(value_ty)
    }
}

/// The bindings of the loop body `body` a site copies: those a block reads, or a test of a branch
/// holding one, and those such a binding reads, through one another.
fn site_reads(body: &Expr) -> HashSet<Name> {
    fn direct(e: &Expr, out: &mut HashSet<Name>) {
        match &e.node {
            TypedExprNode::Begin { .. } => out.extend(free_names_in_value(e)),
            TypedExprNode::Case {
                scrutinee,
                branches,
                ..
            } if contains_begin_in(branches) => {
                if let Some(s) = scrutinee {
                    out.extend(free_names_in_value(s));
                }
                for b in branches {
                    out.extend(free_names_in_value(&b.guard));
                }
            }
            _ => {}
        }
        e.walk_children(|c| direct(c, out));
    }
    fn lets(e: &Expr, out: &mut HashMap<Name, HashSet<Name>>) {
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &e.node
            && !contains_begin(bound_expr)
        {
            out.insert(
                binding.name.clone(),
                free_names_in_value(bound_expr).into_iter().collect(),
            );
        }
        e.walk_children(|c| lets(c, out));
    }
    let mut read = HashSet::new();
    direct(body, &mut read);
    let mut defs = HashMap::new();
    lets(body, &mut defs);
    let mut work: Vec<Name> = read.iter().cloned().collect();
    while let Some(name) = work.pop() {
        for n in defs.get(&name).into_iter().flatten() {
            if read.insert(n.clone()) {
                work.push(n.clone());
            }
        }
    }
    read
}

/// The bindings of the loop body `body` a site in a loop inside it reads: those it copies
/// ([`site_reads`]), and those the loop's source reads.
fn nested_site_reads(body: &Expr) -> HashSet<Name> {
    // The source of an inner loop is a site's too: the nest of the loops' sources is its source
    // ([`Enclosing::site`]). A comprehension's filter is in its type ([`comprehension`]).
    fn inner_loops(e: &Expr, out: &mut HashSet<Name>) {
        if let TypedExprNode::For { iter, body, .. } = &e.node {
            if contains_begin(body) {
                out.extend(free_reads(iter));
            }
            out.extend(site_reads(body));
            return;
        }
        if holds_a_comprehension_site(e) {
            out.extend(free_reads(e));
            return;
        }
        e.walk_children(|c| inner_loops(c, out));
    }
    let mut read = HashSet::new();
    inner_loops(body, &mut read);
    // A binding of the outer body read by one the inner site reads is copied as well.
    let mut defs = HashMap::new();
    fn lets(e: &Expr, out: &mut HashMap<Name, HashSet<Name>>) {
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &e.node
            && !contains_begin(bound_expr)
        {
            out.insert(
                binding.name.clone(),
                free_names_in_value(bound_expr).into_iter().collect(),
            );
        }
        e.walk_children(|c| lets(c, out));
    }
    lets(body, &mut defs);
    let mut work: Vec<Name> = read.iter().cloned().collect();
    while let Some(name) = work.pop() {
        for n in defs.get(&name).into_iter().flatten() {
            if read.insert(n.clone()) {
                work.push(n.clone());
            }
        }
    }
    read
}

/// Whether a branch among `branches` holds a `with begin():` block.
fn contains_begin_in(branches: &[crate::ccl::Branch]) -> bool {
    branches.iter().any(|b| contains_begin(&b.body))
}

/// [`flatten_block`] applied to the body of every `with begin():` block in `expr`.
pub(crate) fn flatten_begin_bodies(mut expr: Expr) -> Expr {
    expr.map_children(flatten_begin_bodies);
    let begin_id = expr.node_id();
    let mut dropped = None;
    if let TypedExprNode::Begin { body, .. } = &mut expr.node {
        let _g = provenance::enter(begin_id, "transact.flatten", provenance::Nature::Machinery);
        let taken = std::mem::take(&mut **body);
        let before = taken.capabilities.set();
        **body = flatten_block(taken);
        dropped = Some(before.without(&mut Closed::default(), &body.capabilities.set()));
    }
    // What the body did that flattening dropped with the node doing it, a value evaluated for
    // nothing or an inlined call's clause beyond its body, the block still does.
    if let Some(dropped) = dropped.filter(|d| !d.is_empty()) {
        expr.own_capabilities = crate::ccl::capabilities::of_parts(&[
            &expr.own_capabilities,
            &crate::ccl::capabilities::Capabilities::known(dropped),
        ]);
    }
    expr.absorbing_children_capabilities()
}

/// `block`, a `with begin():` block's body, with its statements on one spine.
///
/// A call the block makes reaches here inlined: where the call stood — a statement's effect
/// (`take(q)`), a binding's definition (`left = take(q)`), or an operand (`take(1) +
/// take(2)`) — stands the callee's body, a chain of bindings and statements ending in its
/// value, which [`WriterWalk`] and the footprint scans do not walk into. Each such chain is
/// moved onto the block's spine in evaluation order, ahead of what it stood in, which keeps
/// the chain's value ([`hoist_onto_spine`]); a statement left holding only a value does
/// nothing and is dropped. Two calls of one function leave two copies of its body, binding
/// the same names, so a binding moved out of a chain onto the spine takes a fresh binder
/// ([`refresh_let_binder`]). The arms of a guard and of a `match` are spines of their own and
/// are flattened alike.
fn flatten_block(block: Expr) -> Expr {
    let mut spine = Vec::new();
    let tail = hoist_onto_spine(block, &mut spine, false);
    spine.into_iter().rev().fold(tail, |rest, step| match step {
        SpineStep::Let(Some(id), binding, bound) => {
            Expr::let_in_preserving(id, *binding, bound, rest)
        }
        SpineStep::Let(None, binding, bound) => Expr::let_in(*binding, bound, rest),
        SpineStep::Statement(id, effect) => Expr::expr_stmt_preserving(id, effect, rest),
    })
}

/// A binding or a statement [`hoist_onto_spine`] moves onto a block's spine, at the node it
/// was. A binding it mints has none.
enum SpineStep {
    Let(Option<NodeId>, Box<TypedBinding>, Expr),
    Statement(NodeId, Expr),
}

/// `e` with each binding and statement it evaluates first appended to `spine`, in order,
/// and what remains: its value. `nested` is set inside a chain the spine does not hold, a
/// definition's, a statement's or an operand's, whose bindings take fresh binders.
///
/// Only operands every evaluation of `e` evaluates are walked: an application's, an
/// operator's, a constructor's, a write's and a feed's, a guard's first condition, and the left
/// operand of `and` and `or`. `and` and `or` with a chain in their right operand become the
/// guard they are, `b if a else False` and `True if a else b`. A function, a guard's branch, a comprehension and a loop
/// each evaluate their parts per call, path or element, and keep them. Only an operand holding
/// a chain that writes or feeds is walked ([`holds_a_chain`]), and each operand ahead of such a
/// one has its value bound as it is reached, so it reads what the variables hold there and not
/// what the later chain writes.
fn hoist_onto_spine(e: Expr, spine: &mut Vec<SpineStep>, nested: bool) -> Expr {
    let mut e = crate::ccl::ccl_utils::projected_element(e);
    if let TypedExprNode::Apply { function, .. } = &mut e.node {
        let taken = std::mem::take(&mut **function);
        **function = crate::ccl::ccl_utils::projected_element(taken);
    }
    let id = e.node_id();
    match e.node {
        TypedExprNode::Let {
            mut binding,
            bound_expr,
            body,
        } => {
            let bound = hoist_onto_spine(*bound_expr, spine, true);
            let body = if nested {
                refresh_let_binder(&mut binding, *body)
            } else {
                *body
            };
            spine.push(SpineStep::Let(Some(id), Box::new(binding), bound));
            hoist_onto_spine(body, spine, nested)
        }
        TypedExprNode::ExprStmt { expr: effect, body } => {
            let effect = hoist_onto_spine(*effect, spine, true);
            // What is left of a call once its chain is on the spine is its value, evaluated
            // for nothing.
            if acts(&effect) {
                spine.push(SpineStep::Statement(id, effect));
            }
            hoist_onto_spine(*body, spine, nested)
        }
        // `a and b` evaluates `b` only where `a` holds, and `a or b` only where it fails: a
        // guard, whose branches are spines of their own.
        TypedExprNode::BinOp {
            left,
            op: BinOpKind::BoolLogic(kind @ (LogicKind::And | LogicKind::Or)),
            right,
            ..
        } if holds_a_chain(&right) => {
            let literal = |b: bool| {
                let mut lit = Expr::lit(Lit::Bool(b));
                lit.ty = Type::Base(BaseType::Bool);
                lit
            };
            let branch = |guard: Expr, body: Expr| crate::ccl::Branch {
                pattern: None,
                guard,
                body,
            };
            let branches = match kind {
                LogicKind::And => {
                    vec![branch(*left, *right), branch(literal(true), literal(false))]
                }
                _ => vec![branch(*left, literal(true)), branch(literal(true), *right)],
            };
            let case = Expr::preserve(
                id,
                TypedExprNode::Case {
                    scrutinee: None,
                    branches,
                    refuted: Default::default(),
                },
            )
            .with_ty(e.ty);
            hoist_onto_spine(case, spine, nested)
        }
        TypedExprNode::Case {
            scrutinee,
            branches,
            refuted,
        } => {
            // A `match`'s scrutinee is evaluated whenever the `match` is, and so is a guard's
            // first condition: on the spine. A later condition, and an arm's guard, run only
            // where the arms before it fail or its pattern matches.
            let mut branches = branches;
            let scrutinee = match scrutinee {
                Some(scrutinee) => Some(Box::new(hoist_onto_spine(*scrutinee, spine, true))),
                None => {
                    if let Some(first) = branches.first_mut() {
                        let guard = std::mem::take(&mut first.guard);
                        first.guard = hoist_onto_spine(guard, spine, true);
                    }
                    None
                }
            };
            let branches = branches
                .into_iter()
                .map(|mut branch| {
                    let taken = std::mem::take(&mut branch.body);
                    branch.body = flatten_block(taken);
                    branch
                })
                .collect();
            Expr {
                node: TypedExprNode::Case {
                    scrutinee,
                    branches,
                    refuted,
                },
                ..e
            }
            .absorbing_children_capabilities()
        }
        // A function applied where it stands, `a ▷ (λ x → body)`, is `let x = a in body`:
        // what inlining a call through a parameter leaves.
        TypedExprNode::Apply { argument, function }
            if matches!(function.node, TypedExprNode::Lambda { .. }) =>
        {
            let lambda_id = function.node_id();
            let TypedExprNode::Lambda { params, body } = function.node else {
                unreachable!("guarded above")
            };
            let mut param = crate::ccl::into_one_param(params);
            let argument = hoist_onto_spine(*argument, spine, true);
            let body = if nested {
                refresh_let_binder(&mut param, *body)
            } else {
                *body
            };
            spine.push(SpineStep::Let(Some(lambda_id), Box::new(param), argument));
            hoist_onto_spine(body, spine, nested)
        }
        // With no chain on its right, the left operand is evaluated whenever the operator is.
        TypedExprNode::BinOp {
            left,
            op: op @ BinOpKind::BoolLogic(LogicKind::And | LogicKind::Or),
            right,
            obligation,
        } => {
            let left = hoist_onto_spine(*left, spine, true);
            Expr {
                node: TypedExprNode::BinOp {
                    left: Box::new(left),
                    op,
                    right,
                    obligation,
                },
                ..e
            }
            .absorbing_children_capabilities()
        }
        node @ (TypedExprNode::Apply { .. }
        | TypedExprNode::Cast { .. }
        | TypedExprNode::BinOp { .. }
        | TypedExprNode::UnaryOp { .. }
        | TypedExprNode::Tuple(_)
        | TypedExprNode::Record(_)
        | TypedExprNode::List(_)
        | TypedExprNode::VariantCtor { .. }
        | TypedExprNode::NominalCtor { .. }
        | TypedExprNode::MutWrite { .. }
        | TypedExprNode::Feed { .. }) => {
            let mut e = Expr { node, ..e };
            // `walk_children` and `map_children` visit the operands in one order.
            let mut chains = Vec::new();
            e.walk_children(|child| chains.push(holds_a_chain(child)));
            if chains.contains(&true) {
                let mut i = 0;
                e.map_children(|child| {
                    let later = chains[i + 1..].contains(&true);
                    let holds = chains[i];
                    i += 1;
                    let value = if holds {
                        hoist_onto_spine(child, spine, true)
                    } else {
                        child
                    };
                    if later {
                        bind_on_spine(value, spine)
                    } else {
                        value
                    }
                });
                e.absorb_children_capabilities();
            }
            e
        }
        node => Expr { node, ..e },
    }
}

/// Whether the statement `effect` does anything: it causes an effect. What it only reads
/// is evaluated for nothing.
fn acts(effect: &Expr) -> bool {
    !effect.capabilities.set().causes.is_empty()
}

/// Whether the function `f` of an application is a lambda, written where it stands or
/// projected out of a tuple of values ([`projected_element`](crate::ccl::ccl_utils::projected_element)).
fn applies_a_lambda(f: &Expr) -> bool {
    match &f.node {
        TypedExprNode::Lambda { .. } => true,
        TypedExprNode::Apply { argument, function } => match (&argument.node, &function.node) {
            (TypedExprNode::Tuple(elements), TypedExprNode::Proj(ProjKey::Index(i))) => {
                elements.iter().all(|element| {
                    matches!(
                        element.node,
                        TypedExprNode::Var(_)
                            | TypedExprNode::Lit(_)
                            | TypedExprNode::Lambda { .. }
                    )
                }) && elements.get(*i).is_some_and(applies_a_lambda)
            }
            _ => false,
        },
        _ => false,
    }
}

/// The first write or feed in a `with begin():` block of `expr` that is not on the block's
/// spine as the phase reads it: a statement's write or feed, or a statement of a branch of a
/// guard or a `match` that stands as a statement, is bound, or ends the block, the three
/// places [`WriterWalk`] walks one whose branches write ([`is_writing_case`]).
/// [`flatten_block`] moves every chain a call leaves where the block evaluates it once; what
/// it leaves is a write the block cannot order.
fn write_off_a_spine(expr: &Expr) -> Option<(NodeId, NodeId)> {
    fn first_write(e: &Expr) -> Option<NodeId> {
        if matches!(
            e.node,
            TypedExprNode::MutWrite { .. }
                | TypedExprNode::Feed { .. }
                | TypedExprNode::Define { .. }
        ) {
            return Some(e.node_id());
        }
        let mut found = None;
        e.any_child(|child| {
            found = first_write(child);
            found.is_some()
        });
        found
    }
    // A guard, or a `match`'s dispatch, which the phase reads as guards.
    fn branches(e: &Expr) -> Option<(NodeId, NodeId)> {
        let TypedExprNode::Case {
            scrutinee,
            branches,
            ..
        } = &e.node
        else {
            unreachable!("called on a `Case`")
        };
        // The scrutinee or the guard holding the write is the block's own.
        let here = |part: &Expr| first_write(part).map(|w| (w, part.node_id()));
        scrutinee.as_deref().and_then(here).or_else(|| {
            branches
                .iter()
                .find_map(|b| here(&b.guard).or_else(|| spine(&b.body)))
        })
    }
    // Each write is paired with the statement of the block whose part holds it: the program's,
    // since flattening moved every chain a call left onto the spine.
    fn spine(e: &Expr) -> Option<(NodeId, NodeId)> {
        let here = |part: &Expr| first_write(part).map(|w| (w, e.node_id()));
        match &e.node {
            TypedExprNode::Let {
                bound_expr, body, ..
            } if is_writing_case(bound_expr) => branches(bound_expr).or_else(|| spine(body)),
            TypedExprNode::Let {
                bound_expr, body, ..
            } => here(bound_expr).or_else(|| spine(body)),
            TypedExprNode::ExprStmt { expr, body } => {
                let found = match &expr.node {
                    TypedExprNode::MutWrite { .. } | TypedExprNode::Feed { .. } => {
                        let mut found = None;
                        expr.any_child(|child| {
                            found = here(child);
                            found.is_some()
                        });
                        found
                    }
                    TypedExprNode::Case { .. } => branches(expr),
                    // A nested block is refused as a nested transaction before here.
                    TypedExprNode::Begin { .. } => None,
                    _ => here(expr),
                };
                found.or_else(|| spine(body))
            }
            _ if is_writing_case(e) => branches(e),
            _ => here(e),
        }
    }
    match &expr.node {
        TypedExprNode::Begin { body, .. } => spine(body),
        _ => {
            let mut found = None;
            expr.any_child(|child| {
                found = write_off_a_spine(child);
                found.is_some()
            });
            found
        }
    }
}

/// Whether `e` holds a chain [`hoist_onto_spine`] moves that causes an effect ([`acts`]): a
/// binding, a statement or an application of a lambda, itself or in an operand it walks.
fn holds_a_chain(e: &Expr) -> bool {
    match &e.node {
        TypedExprNode::Let { .. } | TypedExprNode::ExprStmt { .. } => acts(e),
        TypedExprNode::Apply { function, .. } if applies_a_lambda(function) => acts(e),
        // Its left operand is evaluated always, and its right one under a guard.
        TypedExprNode::BinOp {
            op: BinOpKind::BoolLogic(LogicKind::And | LogicKind::Or),
            ..
        } => e.any_child(holds_a_chain),
        TypedExprNode::Apply { .. }
        | TypedExprNode::Cast { .. }
        | TypedExprNode::BinOp { .. }
        | TypedExprNode::UnaryOp { .. }
        | TypedExprNode::Tuple(_)
        | TypedExprNode::Record(_)
        | TypedExprNode::List(_)
        | TypedExprNode::VariantCtor { .. }
        | TypedExprNode::NominalCtor { .. }
        | TypedExprNode::MutWrite { .. }
        | TypedExprNode::Feed { .. } => e.any_child(holds_a_chain),
        _ => false,
    }
}

/// `value` bound on `spine` to a fresh binder, and a reference to it; a literal as it is.
fn bind_on_spine(value: Expr, spine: &mut Vec<SpineStep>) -> Expr {
    if matches!(value.node, TypedExprNode::Lit(_)) {
        return value;
    }
    let name = Name::fresh("__operand");
    let ty = value.ty.clone();
    let mut binding = TypedBinding::new_unannotated(name.clone(), Occurrence::mint());
    binding.ty = ty.clone();
    spine.push(SpineStep::Let(None, Box::new(binding), value));
    tvar(&name, ty)
}

/// Whether the subtree still contains a `with begin():` block marker.
fn contains_begin(expr: &Expr) -> bool {
    matches!(expr.node, TypedExprNode::Begin { .. }) || expr.any_child(contains_begin)
}

/// What [`strip`] harvests off the spine: one [`RawSite`] per `with begin():` block that
/// mentions a root cell, whose footprint decides its keys' store
/// ([`partition_keys`]).
#[derive(Default)]
struct Stripped {
    sites: Vec<RawSite>,
    /// Each root cell's commit domain, which decides the cells a block can reach.
    domains: CellDomains,
    /// Each snapshot of nested loops ([`snapshot_accumulator_reads`]), with the name of its
    /// values: one per position of the loops around its write, keyed by the tuple of their
    /// positions. A site after the write reads the snapshot from them at the prefix of its own
    /// positions that names those loops, as it reads an earlier block's value
    /// ([`CommittedValues`]). The fold of the outer loop binds them to the snapshot's feed
    /// ([`feed_snapshots`], [`fold_cross_domain_loops`]).
    fed: HashMap<Name, Name>,
}

/// Where [`strip`] stands in the code around a block: the branches it is in, and the bindings
/// ahead of it that are out of scope where the stores are placed. A site's source is
/// restricted to the positions where its branches' conditions hold, and its block and that
/// restriction each take a copy of the bindings they read ([`restrict_to_path`]).
#[derive(Default)]
struct Path {
    /// Whether a binding reached is out of scope where the stores are placed: in a loop's
    /// body or a branch, and not on the top-level spine, whose bindings stay in place.
    local: bool,
    /// The bindings ahead in a loop's body or a branch, outermost first.
    lets: Vec<(TypedBinding, PathBound)>,
    /// One entry per enclosing branch, outermost first: the tests of its `Case`'s arms up to
    /// and including its own.
    conditions: Vec<Vec<ArmTest>>,
    /// The filters of the comprehensions over several generators around `expr`, each with the
    /// id of the innermost generator's map, whose element it conditions ([`filtered_nest`]).
    filters: Vec<(NodeId, Expr)>,
}

/// What a binding on a [`Path`] binds: a `let`'s value, a `match` arm's payload, or the value
/// of a block earlier in the loop's body, which its site commits per item to `values`
/// ([`BlockValue`]).
enum PathBound {
    Value(Expr),
    Payload { scrutinee: Expr, tag: Label },
    BlockValue(CommittedValues),
}

/// The values the site of a block in value position commits ([`BlockValue::values`]), as a term
/// after the block reads them.
#[derive(Clone)]
struct CommittedValues {
    values: Name,
    /// The site's domain: the positions of the loops around the block, a tuple of them where
    /// there are several ([`Enclosing::site`]).
    domain: Type,
    /// How many loops stand around the block.
    depth: usize,
}

/// A loop around a site, a `For` or a comprehension ([`comprehension`]), and the loops around
/// it.
struct Enclosing<'a> {
    /// The loop around this one, if any.
    outer: Option<&'a Enclosing<'a>>,
    /// The loop's position binder, typed at its source's domain.
    position: TypedBinding,
    /// The loop's item binder.
    target: TypedBinding,
    /// A copy of the loop's source under copies of the bindings it reads ([`loop_site_source`]).
    /// Under another loop it reads that loop's binders, and the bindings between the two.
    source: Expr,
    /// The induction accumulators the loop's body writes ([`loop_induction_writes`]), its inner
    /// loops' included.
    writes: HashSet<Name>,
}

/// The item binder, source, positions and induction writes a site in the loops around it takes
/// ([`Enclosing::site`]), or outside a loop the synthesized singleton's ([`site_source`]).
struct SiteSource {
    position: Name,
    target: TypedBinding,
    source: Expr,
    /// The induction accumulators the loops around the site write.
    writes: HashSet<Name>,
    /// In nested loops, the position and item binder of each, outermost first, with the slot
    /// each is read from. Empty for one loop, whose binders `position` and `target` are.
    parts: Vec<(TypedBinding, Slot)>,
    /// The types of the loops' positions, outermost first.
    positions: Vec<Type>,
}

/// Where a site in nested loops reads one loop's position or item ([`Enclosing::site`]).
#[derive(Clone, Copy)]
enum Slot {
    /// The site's position is the tuple of the loops' positions.
    Position(usize),
    /// The site's item is the tuple of the loops' items.
    Item(usize),
}

impl<'a> Enclosing<'a> {
    /// The loop over `source` with `position` and `target`, standing at `path` in the body of
    /// `outer`. A copy of `source` stays on the loop for the sites in its body.
    #[expect(
        clippy::too_many_arguments,
        reason = "a loop's parts, the place it stands and the loops around it"
    )]
    fn new(
        outer: Option<&'a Enclosing<'a>>,
        path: &Path,
        position: &Name,
        target: &TypedBinding,
        source: &Expr,
        body: &Expr,
        root_cells: &HashSet<Name>,
        loop_id: NodeId,
    ) -> Self {
        let _g = provenance::enter(
            loop_id,
            "transact.loop_source",
            provenance::Nature::Expansion,
        );
        // A sum is unboxed, so the positions name its witness through the source, as the loop's
        // own do (`mut_elim::unboxed_source`).
        let source = crate::ccl::mut_elim::unboxed_source(&loop_site_source(path, source, outer));
        let (domain, _) = fun_parts(&source.ty);
        Enclosing {
            outer,
            position: binding(position.clone(), domain),
            target: target.duplicate(),
            source,
            writes: loop_induction_writes(body, root_cells),
        }
    }

    /// This loop and the loops around it, outermost first.
    fn levels(&self) -> Vec<&Enclosing<'a>> {
        let mut levels = vec![self];
        while let Some(outer) = levels.last().expect("starts with self").outer {
            levels.push(outer);
        }
        levels.reverse();
        levels
    }

    /// The position, typed at `domain`, of the outer `depth` loops of `self.levels()`: the one
    /// loop's binder, or the tuple of several.
    fn key(&self, depth: usize, domain: &Type) -> Expr {
        let levels = self.levels();
        let positions: Vec<Expr> = levels[..depth]
            .iter()
            .map(|level| tvar(&level.position.name, level.position.ty.clone()))
            .collect();
        match <[Expr; 1]>::try_from(positions) {
            Ok([position]) => position,
            Err(positions) => Expr::tuple(positions).with_ty(domain.clone()),
        }
    }

    /// The source a site in this loop's body runs over. In one loop it is the loop's own, and
    /// a site runs once per its position. In nested loops a site runs once per tuple of their
    /// positions: the source is the nest of the loops' sources,
    /// `λ 𝑝₁ → (𝑝₁ ▷ 𝑆₁) ▷ (λ 𝑥₁ → λ 𝑝₂ → (𝑝₂ ▷ 𝑆₂) ▷ (λ 𝑥₂ → (𝑥₁, 𝑥₂)))`, keyed by the tuple of
    /// the positions ([`flatten_nested_contribution`]). Its item is the tuple of the loops'
    /// items, and [`restrict_to_path`] binds each loop's position and item for the block from
    /// the site's position and item. An inner loop's positions may depend on an outer loop's
    /// item, as a sum's do on the sum, which the key's type states.
    ///
    /// [`flatten_nested_contribution`]: crate::ccl::feed_nest::flatten_nested_contribution
    fn site(&self) -> SiteSource {
        let levels = self.levels();
        let writes = levels
            .iter()
            .flat_map(|level| level.writes.iter().cloned())
            .collect();
        let positions = levels
            .iter()
            .map(|level| level.position.ty.clone())
            .collect();
        if levels.len() == 1 {
            return SiteSource {
                position: self.position.name.clone(),
                target: self.target.duplicate(),
                source: self.source.duplicate(),
                writes,
                parts: Vec::new(),
                positions,
            };
        }
        let parts: Vec<(TypedBinding, Slot)> = levels
            .iter()
            .enumerate()
            .flat_map(|(i, level)| {
                [
                    (level.position.duplicate(), Slot::Position(i)),
                    (level.target.duplicate(), Slot::Item(i)),
                ]
            })
            .collect();
        let item = Expr::tuple(
            levels
                .iter()
                .map(|level| tvar(&level.target.name, level.target.ty.clone()))
                .collect(),
        )
        .with_ty(Type::dep_tuple(
            levels
                .iter()
                .map(|level| (Some(level.target.name.clone()), level.target.ty.clone()))
                .collect(),
        ));
        let nest = levels.iter().rev().fold(item, |inner, level| {
            let step = crate::ccl::feed_nest::contribution_lambda(&level.target, inner, None);
            crate::ccl::ccl_utils::indexed_loop(
                Some(level.position.name.clone()),
                level.source.duplicate(),
                step,
            )
        });
        let source = crate::ccl::feed_nest::flatten_nested_contribution(nest, levels.len());
        let (_, item_ty) = fun_parts(&source.ty);
        SiteSource {
            position: Name::fresh("__key"),
            target: binding(Name::fresh("__nest"), item_ty),
            source,
            writes,
            parts,
            positions,
        }
    }
}

impl PathBound {
    /// A copy that keeps the ids, to hold on another [`Path`] rather than place in the tree.
    fn copy(&self) -> PathBound {
        let _copy = provenance::copy_frame("transact.path_bound");
        match self {
            PathBound::Value(value) => PathBound::Value(value.clone_preserving_ids()),
            PathBound::Payload { scrutinee, tag } => PathBound::Payload {
                scrutinee: scrutinee.clone_preserving_ids(),
                tag: tag.clone(),
            },
            PathBound::BlockValue(committed) => PathBound::BlockValue(committed.clone()),
        }
    }

    /// A copy of the bound value for `binding`, minted under the caller's recording.
    fn term(&self, binding: &TypedBinding) -> Expr {
        match self {
            PathBound::Value(value) => value.duplicate(),
            PathBound::Payload { scrutinee, tag } => payload_of(scrutinee, tag, &binding.ty),
            PathBound::BlockValue(_) => {
                unreachable!("a block's value is carried by the source, not copied")
            }
        }
    }

    fn free_names(&self) -> HashSet<Name> {
        match self {
            PathBound::Value(value) => free_names_in_value(value)
                .into_iter()
                .collect::<HashSet<_>>(),
            PathBound::Payload { scrutinee, .. } => free_names_in_value(scrutinee)
                .into_iter()
                .collect::<HashSet<_>>(),
            PathBound::BlockValue(_) => HashSet::new(),
        }
    }
}

/// The test of one arm of a `Case`: its guard, or for a `match` arm its tag over the scrutinee
/// and its guard, which reads the payload.
enum ArmTest {
    Guard(Expr),
    Tag {
        scrutinee: Box<Expr>,
        tag: Label,
        payload: TypedBinding,
        guard: Box<Expr>,
    },
}

impl ArmTest {
    /// A copy that keeps the ids, to hold on a [`Path`] rather than place in the tree.
    fn copy(&self) -> ArmTest {
        let _copy = provenance::copy_frame("transact.arm_test");
        match self {
            ArmTest::Guard(guard) => ArmTest::Guard(guard.clone_preserving_ids()),
            ArmTest::Tag {
                scrutinee,
                tag,
                payload,
                guard,
            } => ArmTest::Tag {
                scrutinee: Box::new(scrutinee.as_ref().clone_preserving_ids()),
                tag: tag.clone(),
                payload: payload.duplicate(),
                guard: Box::new(guard.as_ref().clone_preserving_ids()),
            },
        }
    }

    /// The test as a `Bool` term, minted under the caller's recording.
    fn term(&self) -> Expr {
        match self {
            ArmTest::Guard(guard) => guard.duplicate(),
            ArmTest::Tag {
                scrutinee,
                tag,
                payload,
                guard,
            } => {
                let test = crate::ccl::ccl_utils::tag_test(scrutinee, tag.clone());
                if matches!(guard.node, TypedExprNode::Lit(Lit::Bool(true))) {
                    return test;
                }
                let bool_ty = Type::Base(BaseType::Bool);
                let value = payload_of(scrutinee, tag, &payload.ty);
                let guard = Expr::let_in(payload.duplicate(), value, (**guard).duplicate())
                    .with_ty(bool_ty.clone());
                Expr::binop(test, BinOpKind::BoolLogic(LogicKind::And), guard).with_ty(bool_ty)
            }
        }
    }
}

/// `scrutinee ▷ variant_project(tag)`, the payload a `match` arm binds.
fn payload_of(scrutinee: &Expr, tag: &Label, ty: &Type) -> Expr {
    let project = Expr::builtin(Builtin::VariantProject(FieldKey::Name(tag.clone())))
        .with_ty(Type::fun(scrutinee.ty.clone(), ty.clone()));
    Expr::apply(scrutinee.duplicate(), project).with_ty(ty.clone())
}

/// `term` under fresh copies of the bindings of `path` it reads, directly or through another,
/// and the values of earlier blocks among them, renamed as in `term`, with the `values` each is
/// read from. A block's value is not copied: the site's source carries it ([`restrict_to_path`]).
fn under_path_lets(path: &Path, term: Expr) -> (Expr, Vec<(TypedBinding, CommittedValues)>) {
    let mut needed = free_names_in_value(&term);
    let mut kept = Vec::new();
    for (binding, bound) in path.lets.iter().rev() {
        if needed.remove(&binding.name) {
            needed.extend(bound.free_names());
            kept.push((binding, bound));
        }
    }
    kept.reverse();
    let renames: Vec<(Name, Name)> = kept
        .iter()
        .map(|(binding, _)| (binding.name.clone(), Name::fresh_like(&binding.name)))
        .collect();
    let renaming = renames.iter().fold(Subst::id(), |subst, (from, to)| {
        subst.extended_rename(from, to)
    });
    // The copied bindings also supply names in the block's refinements.
    let rename = |mut e: Expr| {
        renaming.rewrite_expr(&mut e);
        e
    };
    let mut term = rename(term);
    let mut carried = Vec::new();
    for ((binding, bound), (_, to)) in kept.into_iter().zip(&renames).rev() {
        let mut binding = binding.duplicate();
        binding.name = to.clone();
        binding.ty = renaming.apply_type(&binding.ty);
        if let PathBound::BlockValue(committed) = bound {
            carried.push((binding, committed.clone()));
            continue;
        }
        let value = rename(bound.term(&binding));
        let ty = term.ty.clone();
        term = Expr::let_in(binding, value, term).with_ty(ty);
    }
    carried.reverse();
    (term, carried)
}

/// A site's item binder, `source` and `block` for the place `path` describes: the source
/// restricted to the positions where the conditions of `path` hold, carrying the values of
/// the earlier blocks the block or the conditions read, and the block under the bindings of
/// `path` it reads.
///
/// The restriction gates the source on `λ target → condition` at each position's item
/// ([`gated_source`]). Each arm's condition is first-match, so it holds where its own test
/// holds and no earlier arm's did, and nested branches conjoin theirs.
///
/// A condition reading an induction accumulator of `source`'s loop, one of `accumulators`, is
/// handed back instead of gating the source: [`build_writer`] gates the source once it carries
/// the accumulators' values.
///
/// An earlier block's value at a position is final at its transaction's commit for it, so a site
/// reading one runs at a position only once that commit is made: the source becomes
/// `λ ξ → (source(ξ), values₁(ξ), …)` and the item binder a tuple, from which the block and
/// the condition bind the loop's item and each value they read. A block in fewer of the loops
/// around the site commits a value per position of those: the site reads it at the prefix of
/// its tuple of positions that names them.
///
/// In nested loops the block and the condition bind the position and item of each loop, `parts`,
/// from the site's `position` and `target` ([`Enclosing::site`]).
#[expect(
    clippy::too_many_arguments,
    reason = "the place, the site's source and binders, and the block"
)]
fn restrict_to_path(
    path: &Path,
    position: &Name,
    target: &TypedBinding,
    source: Expr,
    parts: &[(TypedBinding, Slot)],
    positions: &[Type],
    block: Expr,
    accumulators: &HashSet<Name>,
) -> (TypedBinding, Expr, Expr, Option<Expr>) {
    let bool_ty = Type::Base(BaseType::Bool);
    let (domain, item_ty) = fun_parts(&source.ty);
    // Binds the positions and items of nested loops a term reads, directly or through the type of
    // another, from the site's position and item.
    let bind_parts = |term: Expr| {
        let mut needed: HashSet<Name> = free_names_in_value(&term).into_iter().collect();
        let mut term = term;
        for (part, slot) in parts.iter().rev() {
            if !needed.remove(&part.name) {
                continue;
            }
            needed.extend(crate::ccl::subst::type_free_vars(&part.ty));
            let value = match *slot {
                Slot::Position(i) => {
                    proj_item(&tvar(position, domain.clone()), &domain, i, &part.ty)
                }
                Slot::Item(i) => proj_item(
                    &tvar(&target.name, target.ty.clone()),
                    &target.ty,
                    i,
                    &part.ty,
                ),
            };
            let ty = term.ty.clone();
            term = Expr::let_in(part.duplicate(), value, term).with_ty(ty);
        }
        term
    };
    let (block, block_values) = under_path_lets(path, block);
    let block = bind_parts(block);
    let condition = path
        .conditions
        .iter()
        .map(|arms| {
            let (own, prior) = arms.split_last().expect("a branch has its own arm");
            let prior: Vec<Expr> = prior.iter().map(ArmTest::term).collect();
            crate::ccl::ccl_utils::synthesize_arm_predicate(&own.term(), &prior)
        })
        .reduce(|outer, inner| {
            Expr::binop(outer, BinOpKind::BoolLogic(LogicKind::And), inner).with_ty(bool_ty.clone())
        })
        .map(|condition| {
            let (condition, values) = under_path_lets(path, condition);
            (bind_parts(condition), values)
        });
    // The values the source carries, each once, in the order the tuple holds them.
    let mut carried: Vec<(CommittedValues, Type)> = Vec::new();
    for (binding, committed) in block_values
        .iter()
        .chain(condition.iter().flat_map(|(_, values)| values))
    {
        if !carried.iter().any(|(c, _)| c.values == committed.values) {
            carried.push((committed.clone(), binding.ty.clone()));
        }
    }
    // Binds the loop's item and the carried values a term reads, from the site's item binder.
    type BindItem = Box<dyn Fn(Expr, Vec<(TypedBinding, CommittedValues)>) -> Expr>;
    let depth = positions.len();
    let (site_target, mut source, bind_item) = if carried.is_empty() {
        let bind_item: BindItem = Box::new(|term, _| term);
        (target.duplicate(), source, bind_item)
    } else {
        let views: Vec<(Name, Expr, Type)> = carried
            .iter()
            .map(|(committed, ty)| {
                let values = tvar(
                    &committed.values,
                    Type::data_fun(committed.domain.clone(), ty.clone()),
                );
                let view = if committed.depth == depth {
                    values
                } else {
                    read_at_prefix(values, ty, &domain, positions, committed.depth)
                };
                (committed.values.clone(), view, ty.clone())
            })
            .collect();
        let (zipped, tuple_ty) = build_zip_source(&source, &item_ty, &views, false);
        let item = binding(Name::fresh("__item"), tuple_ty.clone());
        let (item_name, target) = (item.name.clone(), target.duplicate());
        let carried: Vec<Name> = carried.iter().map(|(c, _)| c.values.clone()).collect();
        let bind_item: BindItem = Box::new(move |term, values| {
            let at = tvar(&item_name, tuple_ty.clone());
            let mut term = term;
            for (binding, from) in values.into_iter().rev() {
                let i = carried
                    .iter()
                    .position(|v| *v == from.values)
                    .expect("every value read is carried");
                let value = proj_item(&at, &tuple_ty, i + 1, &binding.ty);
                let ty = term.ty.clone();
                term = Expr::let_in(binding, value, term).with_ty(ty);
            }
            let own = proj_item(&at, &tuple_ty, 0, &item_ty);
            let ty = term.ty.clone();
            Expr::let_in(target.duplicate(), own, term).with_ty(ty)
        });
        (item, zipped, bind_item)
    };
    let block = bind_item(block, block_values);
    let mut gate = None;
    if let Some((condition, values)) = condition {
        let condition = bind_item(condition, values);
        // A condition on an accumulator of the loop reads a value the loop computes at each
        // position, which the source is zipped with only when the writer is built.
        if free_names_in_value(&condition)
            .iter()
            .any(|name| accumulators.contains(name))
        {
            gate = Some(condition);
        } else {
            source = gated_source(source, position, &site_target, condition);
        }
    }
    (site_target, source, block, gate)
}

/// `λ 𝑘 → (𝑘.0, …, 𝑘.(depth−1)) ▷ values`: `values`, a collection of `value_ty` over the positions
/// of the outer `depth` loops around a site, read at the prefix of the site's tuple of positions
/// `𝑘 : domain` that names them. `positions` are the types of the site's loops' positions.
fn read_at_prefix(
    values: Expr,
    value_ty: &Type,
    domain: &Type,
    positions: &[Type],
    depth: usize,
) -> Expr {
    let (prefix_ty, _) = fun_parts(&values.ty);
    let key = Name::fresh("__key");
    let at = tvar(&key, domain.clone());
    let components: Vec<Expr> = (0..depth)
        .map(|i| proj_item(&at, domain, i, &positions[i]))
        .collect();
    let prefix = match <[Expr; 1]>::try_from(components) {
        Ok([component]) => component,
        Err(components) => Expr::tuple(components).with_ty(prefix_ty),
    };
    let read = apply_ty(prefix, values, value_ty.clone());
    Expr::lambda(key, Occurrence::mint(), domain.clone(), read)
        .with_ty(Type::fun(domain.clone(), value_ty.clone()))
}

/// `source` kept at the positions where `condition` holds of the item `target` binds, over its
/// unrefined domain: `source ≫ (λ target → {condition → `fired(target); true → `idle} ▷
/// variant_project(`fired))`. A condition that reads the site's `position`, as a reading in it
/// does (`src/ccl/observe_world.rs`), reads it where the step binds it,
/// `λ position → (position ▷ source) ▷ (λ target → …)` ([`index_chain`]).
///
/// [`index_chain`]: crate::ccl::feed_nest::index_chain
///
/// The form [`restrict_to_path`] gives a site in a branch. A refinement of the source's domain
/// would state the condition in the site's type, which every type its store exports carries:
/// its commit records, its taps, a block's values. The condition reads the bindings around the
/// branch, so those types would name them wherever the store's outputs are read, beyond the
/// branch and before a channel declared ahead of them.
fn gated_source(source: Expr, position: &Name, target: &TypedBinding, condition: Expr) -> Expr {
    let reads_position = is_free_in_value(position, &condition);
    let mut gated = crate::ccl::ccl_utils::gate_values(
        Some(source),
        target,
        crate::ccl::ty::FunKind::Compute,
        condition,
        tvar(&target.name, target.ty.clone()),
        |tap| tap,
    );
    if reads_position {
        crate::ccl::feed_nest::index_chain(&mut gated, position, true)
            .expect("a gated source is a source composed with its gate");
    }
    gated
}

/// The parts of a comprehension over one source as inference leaves it, the data function
/// `λ 𝜉 → 𝜉 ▷ 𝑆 ▷ (λ 𝑥 → body)` (`crate::ccl::comprehension`): its position binder `𝜉`, its source
/// `𝑆`, its item binder `𝑥` and its element `body`. The element runs once per position of `𝑆`, at
/// the item there, as a `For`'s body does.
fn comprehension_map(e: &Expr) -> Option<(&Name, &Expr, &TypedBinding, &Expr)> {
    if !matches!(e.ty.fun_kind(), Some(crate::ccl::ty::FunKind::Data(_))) {
        return None;
    }
    let TypedExprNode::Lambda { params, body } = &e.node else {
        return None;
    };
    let [position] = params.as_slice() else {
        return None;
    };
    let TypedExprNode::Apply {
        function: element,
        argument: read,
    } = &body.node
    else {
        return None;
    };
    let TypedExprNode::Apply {
        function: source,
        argument: at,
    } = &read.node
    else {
        return None;
    };
    let TypedExprNode::Lambda {
        params: targets,
        body,
    } = &element.node
    else {
        return None;
    };
    let [target] = targets.as_slice() else {
        return None;
    };
    (matches!(&at.node, TypedExprNode::Var(n) if *n == position.name)
        && !is_free(&position.name, source))
    .then_some((&position.name, source.as_ref(), target, body.as_ref()))
}

/// [`comprehension_map`] for a term known to be one, with its source and element to rewrite in
/// place.
fn comprehension_map_mut(e: &mut Expr) -> (&Name, &mut Expr, &TypedBinding, &mut Expr) {
    debug_assert!(comprehension_map(e).is_some(), "called on a comprehension");
    let TypedExprNode::Lambda { params, body } = &mut e.node else {
        unreachable!("a comprehension is a lambda")
    };
    let TypedExprNode::Apply {
        function: element,
        argument: read,
    } = &mut body.node
    else {
        unreachable!("a comprehension applies its element")
    };
    let TypedExprNode::Apply {
        function: source, ..
    } = &mut read.node
    else {
        unreachable!("a comprehension reads its source")
    };
    let TypedExprNode::Lambda {
        params: targets,
        body,
    } = &mut element.node
    else {
        unreachable!("a comprehension's element is a lambda")
    };
    (&params[0].name, source, &targets[0], body)
}

/// The comprehension `e` is, if it is one over one source: the map ([`comprehension_map`]), and
/// the predicates of its filter. A filtered comprehension is the map under a cast to a domain
/// refined by its filter, each predicate of which is the filter at the item of the map's source
/// at each position ([`filter_guard`]). A cast holding any other refinement is not recognized.
fn comprehension(e: &Expr) -> Option<(&Expr, Vec<Rc<Expr>>)> {
    if comprehension_map(e).is_some() {
        return Some((e, Vec::new()));
    }
    let TypedExprNode::Cast { value, target } = &e.node else {
        return None;
    };
    let (_, source, _, _) = comprehension_map(value)?;
    let refinements = crate::ccl::ccl_utils::cast_target_refinement(target)?;
    let predicates: Vec<Rc<Expr>> = refinements
        .iter()
        .map(|refinement| Rc::clone(&refinement.predicate))
        .collect();
    predicates
        .iter()
        .all(|predicate| filter_guard(predicate, source).is_some())
        .then_some((value.as_ref(), predicates))
}

/// A comprehension over several generators with a filter: `cast` to a domain refined by the
/// filter, of the nest of maps over the generators flattened by `uncurry(𝑛)`
/// (`crate::ccl::comprehension`). Each predicate of the refinement is the same nest of maps with
/// the filter's guard as its element, `__elem ▷ ((λ 𝜉₁ → 𝜉₁ ▷ 𝑆₁ ▷ (λ 𝑥₁′ → … (λ 𝑥ₙ′ → 𝑔))) ▷
/// uncurry(𝑛))`, which holds at a tuple of positions exactly when `𝑔` holds of the items there.
///
/// The value of the cast, the predicates, and the id of the innermost map, whose element the
/// guards condition ([`nest_guard`]). `None` where `e` is not that cast.
fn filtered_nest(e: &Expr) -> Option<(&Expr, Vec<Rc<Expr>>, NodeId)> {
    let TypedExprNode::Cast { value, target } = &e.node else {
        return None;
    };
    let (nest, arity) = uncurried(value)?;
    let NestLevels {
        binders, innermost, ..
    } = nest_levels(nest, arity, true)?;
    let predicates: Vec<Rc<Expr>> = crate::ccl::ccl_utils::cast_target_refinement(target)?
        .iter()
        .map(|refinement| Rc::clone(&refinement.predicate))
        .collect();
    predicates
        .iter()
        .all(|predicate| nest_guard(predicate, &binders).is_some())
        .then_some((value.as_ref(), predicates, innermost))
}

/// The guard of a predicate of a [`filtered_nest`] over maps with `binders`, and the renaming
/// that reads the items and positions through those binders rather than the predicate's own.
fn nest_guard<'a>(predicate: &'a Expr, binders: &[(&Name, &Name)]) -> Option<(&'a Expr, Subst)> {
    let TypedExprNode::Apply {
        function: filter,
        argument: at,
    } = &predicate.node
    else {
        return None;
    };
    if !matches!(&at.node, TypedExprNode::Var(n) if n.is_elem()) {
        return None;
    }
    let (filter_nest, arity) = uncurried(filter)?;
    if arity != binders.len() {
        return None;
    }
    let NestLevels {
        binders: filter_binders,
        element: guard,
        ..
    } = nest_levels(filter_nest, arity, false)?;
    let renaming = filter_binders.iter().zip(binders).fold(
        Subst::id(),
        |subst, ((filter_position, filter_item), (position, item))| {
            subst
                .extended_rename(*filter_position, *position)
                .extended_rename(*filter_item, *item)
        },
    );
    Some((guard, renaming))
}

/// `nest` and `𝑛` where `e` is `nest ▷ uncurry(𝑛)`.
fn uncurried(e: &Expr) -> Option<(&Expr, usize)> {
    let TypedExprNode::Apply { function, argument } = &e.node else {
        return None;
    };
    match &function.node {
        TypedExprNode::Builtin(Builtin::Uncurry(arity)) => Some((argument, *arity)),
        _ => None,
    }
}

/// The maps of a nest of comprehension maps ([`nest_levels`]).
struct NestLevels<'a> {
    /// The position and item binder of each map, outermost first.
    binders: Vec<(&'a Name, &'a Name)>,
    /// The id of the innermost map.
    innermost: NodeId,
    /// The innermost map's element.
    element: &'a Expr,
}

/// The `arity` nested comprehension maps ([`comprehension_map`]) of `nest`,
/// `λ 𝜉₁ → 𝜉₁ ▷ 𝑆₁ ▷ (λ 𝑥₁ → … λ 𝜉ₙ → 𝜉ₙ ▷ 𝑆ₙ ▷ (λ 𝑥ₙ → body))`. Where `lets` holds, bindings
/// may stand between one map's element and the next map.
fn nest_levels(nest: &Expr, arity: usize, lets: bool) -> Option<NestLevels<'_>> {
    let mut binders = Vec::with_capacity(arity);
    let mut at = nest;
    loop {
        let (position, _, target, body) = comprehension_map(at)?;
        binders.push((position, &target.name));
        if binders.len() == arity {
            return Some(NestLevels {
                binders,
                innermost: at.node_id(),
                element: body,
            });
        }
        at = body;
        while lets && let TypedExprNode::Let { body, .. } = &at.node {
            at = body;
        }
    }
}

/// The guard `𝑔` of a comprehension's filter predicate `__elem ▷ 𝑆 ▷ (λ 𝑥′ → 𝑔)` over the map's
/// source `𝑆`, with the binder `𝑥′` it reads the item through. The predicate holds at a position
/// exactly when `𝑔` holds of the item there.
fn filter_guard<'a>(predicate: &'a Expr, source: &Expr) -> Option<(&'a Name, &'a Expr)> {
    let TypedExprNode::Apply {
        function: filter,
        argument: read,
    } = &predicate.node
    else {
        return None;
    };
    let TypedExprNode::Apply {
        function: filtered,
        argument: at,
    } = &read.node
    else {
        return None;
    };
    let TypedExprNode::Lambda { params, body } = &filter.node else {
        return None;
    };
    let [item] = params.as_slice() else {
        return None;
    };
    (matches!(&at.node, TypedExprNode::Var(n) if n.is_elem()) && filtered.as_ref() == source)
        .then_some((&item.name, body.as_ref()))
}

/// Replace every site, a `with begin():` block that reads or writes a root cell, with its stripped
/// continuation, accumulating a [`RawSite`] per site in source order (the commit serialization
/// order). `enclosing` is the innermost loop around `expr`, a `For` or a comprehension
/// ([`comprehension`]), with the loops around it ([`Enclosing`]). `path` is where `expr` stands in
/// the loop body or branch around it ([`Path`]).
fn strip(
    expr: Expr,
    root_cells: &HashSet<Name>,
    enclosing: Option<&Enclosing<'_>>,
    path: &mut Path,
    out: &mut Stripped,
) -> Expr {
    stacker::maybe_grow(512 * 1024, 1024 * 1024, || {
        strip_node(expr, root_cells, enclosing, path, out)
    })
}

fn strip_node(
    expr: Expr,
    root_cells: &HashSet<Name>,
    enclosing: Option<&Enclosing<'_>>,
    path: &mut Path,
    out: &mut Stripped,
) -> Expr {
    // A `with begin():` block in value position: `let x = Begin{block} in rest`.
    if let TypedExprNode::Let { bound_expr, .. } = &expr.node
        && matches!(bound_expr.node, TypedExprNode::Begin { .. })
    {
        let stmt_id = expr.node_id();
        let (rest, value) = strip_valued_block(expr, root_cells, enclosing, path, out);
        // In a loop the block's value is read at the loop's position from `values`, which a
        // later block reading it has its source carry.
        let depth = path.lets.len();
        let read = value.map(|(binding, committed, read)| {
            let _g = provenance::enter(
                stmt_id,
                "transact.block_value",
                provenance::Nature::Expansion,
            );
            path.lets
                .push((binding.duplicate(), PathBound::BlockValue(committed)));
            (binding, read)
        });
        let rest = strip(rest, root_cells, enclosing, path, out);
        path.lets.truncate(depth);
        return match read {
            Some((binding, read)) => {
                let _g = provenance::enter(
                    stmt_id,
                    "transact.block_value",
                    provenance::Nature::Expansion,
                );
                Expr::let_in(binding, read, rest)
            }
            None => rest,
        };
    }
    // A block that no `let` binds and no statement sequences ends a chain, whose value is the
    // block's: the last block of a function body, inlined. It is the value of a binding of it,
    // `let 𝑣 = Begin{block} in 𝑣`, which the arm above strips.
    if matches!(expr.node, TypedExprNode::Begin { .. }) {
        let begin_id = expr.node_id();
        let bound = {
            let _g = provenance::enter(
                begin_id,
                "transact.bind_block",
                provenance::Nature::Machinery,
            );
            let value = Name::fresh("__block");
            let ty = expr.ty.clone();
            Expr::let_in(binding(value.clone(), ty.clone()), expr, tvar(&value, ty))
        };
        return strip_node(bound, root_cells, enclosing, path, out);
    }
    // A `with begin():` block (a `Begin` marker) on a statement spine.
    if let TypedExprNode::ExprStmt { expr: effect, .. } = &expr.node
        && matches!(&effect.node, TypedExprNode::Begin { .. })
    {
        // The statement node the block hangs off — the parent for everything this
        // strip and the writer build downstream of it mint. The `Begin` marker
        // is the blamed node, so products resolve to the `with` keyword's span
        // rather than the enclosing statement's.
        let stmt_id = expr.node_id;
        let TypedExprNode::ExprStmt {
            expr: effect,
            body: rest,
        } = expr.node
        else {
            unreachable!("guarded above")
        };
        let begin_id = effect.node_id;
        // What the block's transactions read and write, as its capabilities state it (`txn_keys`):
        // a block keeps its own capabilities through every rebuild, a call's in it whose body
        // does less included.
        let footprint = effect.capabilities.clone();
        let additional_accesses = effect.own_capabilities.clone();
        let TypedExprNode::Begin {
            domain,
            body: block,
            ..
        } = effect.node
        else {
            unreachable!("guarded above")
        };
        // ``match m: case `tag(w): <writes>`` in the block reaches here as a
        // statement-position tag-`Case`. Convert the whole block once rather than
        // at each consumer: `written_keys` separates a guard's spine writes
        // from an arm's conditional ones, and the writer walk scopes each arm's
        // writes to its path — neither reads a `Pattern`, and after the rewrite an
        // arm's scrutinee test sits in the guard where the footprint scan wants it
        // ([`statement_tag_cases_to_guards`](crate::ccl::ccl_utils::statement_tag_cases_to_guards)).
        let block = {
            // The rewrite duplicates the scrutinee once per arm, so it needs a
            // recording of its own: it runs before either strip path opens one,
            // and it applies to both (a site and an unwrapped block may each dispatch on a
            // tag).
            let g = provenance::enter(
                stmt_id,
                "transact.tag_guards",
                provenance::Nature::Expansion,
            );
            g.blame(&[begin_id]);
            Box::new(crate::ccl::ccl_utils::statement_tag_cases_to_guards(
                &mut Closed::default(),
                *block,
            ))
        };
        let reachable = out.domains.reachable_from(&domain);
        if is_site(&footprint, &block, &reachable) {
            // A block that mentions a root cell → a commit-record site keyed on the
            // *enclosing* loop, or on a singleton outside one, restricted to the positions its
            // branches run at. A block that only reads is a transaction like any other: it takes a
            // tick, and its replies ride its commit (`src/ccl/design/mutability.md`, "Every
            // transaction takes a tick"). Partition it by mutable variable domain: the
            // transactional remainder is the commit decision; each induction `MutWrite` is lifted
            // onto the loop body as a sibling (after the stripped block, same iteration position),
            // where `mut_elim` folds it into the loop recurrence. The two domains stay independent
            // — an induction accumulator is never in the atomic commit.
            let new_rest = {
                // Recorded here: the source copy the site takes, the statement
                // wrappers `prepend_effects` mints for the lifted induction
                // writes, and whatever `partition_txn_by_domain` rebuilds. The block
                // itself is *not* consumed here — it travels on the site and is
                // disassembled by `build_writer` under this same parent.
                let g = provenance::enter(stmt_id, "transact.strip", provenance::Nature::Expansion);
                g.blame(&[begin_id]);
                // A commit inside the body would ride this site into the outer transaction and
                // commit with it, silently: inference refuses one, so none is here.
                assert!(
                    !contains_begin(&block),
                    "transact_phase: inference refuses a commit inside a `with begin():` body"
                );
                let frame = site_source(enclosing);
                let (txn_block, lifted) = partition_txn_by_domain(*block, root_cells);
                let depth = path.lets.len();
                push_lifted_snapshots(path, &out.fed, enclosing, &lifted);
                let (target, source, txn_block, gate) = restrict_to_path(
                    path,
                    &frame.position,
                    &frame.target,
                    frame.source,
                    &frame.parts,
                    &frame.positions,
                    txn_block,
                    &frame.writes,
                );
                path.lets.truncate(depth);
                let (read_keys, write_keys) = txn_keys(&footprint, &txn_block, &reachable);
                out.sites.push(RawSite {
                    parent: stmt_id,
                    target,
                    position: frame.position,
                    loops: frame.positions.len(),
                    // The enclosing `For` keeps its `iter` in the stripped tree while
                    // the site carries the same expression into the writer's source,
                    // so the site's copy is its own.
                    source,
                    block: txn_block,
                    read_keys,
                    write_keys,
                    footprint,
                    additional_accesses,
                    enclosing_writes: frame.writes,
                    value: None,
                    gate,
                });
                prepend_effects(lifted, *rest)
            };
            return strip(new_rest, root_cells, enclosing, path, out);
        }
        // A block that mentions no root cell reads nothing a commit orders, so
        // it is unwrapped onto the loop spine, or outside a loop where it stands.
        let spliced = {
            // `splice_txn_body` re-types the spine as it re-points each statement's
            // continuation, but preserves every id, so this recording usually captures
            // nothing and writes nothing. It is here because the arm is a rewrite: if a
            // re-typed rebuild ever starts minting, the node lands on the statement it
            // belongs to instead of becoming a leak.
            let g = provenance::enter(
                stmt_id,
                "transact.unwrap_txn",
                provenance::Nature::Machinery,
            );
            g.blame(&[begin_id]);
            splice_txn_body(*block, *rest)
        };
        return strip(spliced, root_cells, enclosing, path, out);
    }
    // The write of a snapshot of nested loops: a site after it reads the snapshot from its values
    // ([`Stripped::fed`]).
    if let TypedExprNode::ExprStmt { expr: effect, .. } = &expr.node
        && let Some((snapshot, ty, values)) = fed_snapshot_write(effect, &out.fed)
    {
        let innermost = enclosing.expect("a snapshot of nested loops is written in them");
        let depth = path.lets.len();
        {
            let _g = provenance::enter(
                expr.node_id(),
                "transact.snapshot_values",
                provenance::Nature::Machinery,
            );
            let (snapshot, ty, values) = (snapshot.clone(), ty.clone(), values.clone());
            push_fed_snapshot(path, &values, innermost, &snapshot, &ty);
        }
        let mut expr = expr;
        let TypedExprNode::ExprStmt { body, .. } = &mut expr.node else {
            unreachable!("matched above")
        };
        let rest = std::mem::take(&mut **body);
        **body = strip(rest, root_cells, enclosing, path, out);
        path.lets.truncate(depth);
        return expr.absorbing_children_capabilities();
    }
    // A `For`: thread it as the innermost loop for its body (its source is
    // evaluated in the outer scope, so it keeps the outer `enclosing`).
    if matches!(&expr.node, TypedExprNode::For { .. }) {
        let Expr {
            node,
            ty,
            user_annotation,
            capabilities,
            own_capabilities,
            node_id,
            site,
        } = expr;
        let TypedExprNode::For {
            position,
            target,
            iter,
            body,
        } = node
        else {
            unreachable!("guarded above")
        };
        let source = strip(*iter, root_cells, enclosing, path, out);
        // The loop and the loops around it, for every site the body strips. Its induction
        // accumulators include those lifted from its `with begin():` blocks. A site inside it
        // co-indexes a read of one of these; a read of any other accumulator is a completed
        // sibling loop's final value (broadcast).
        let frame = Enclosing::new(
            enclosing, path, &position, &target, &source, &body, root_cells, node_id,
        );
        let mut inner = path.in_loop();
        let body = strip(*body, root_cells, Some(&frame), &mut inner, out);
        return Expr {
            node: TypedExprNode::For {
                position,
                target,
                iter: Box::new(source),
                body: Box::new(body),
            },
            ty,
            user_annotation,
            capabilities,
            own_capabilities,
            node_id,
            site,
        };
    }
    // A comprehension over several generators with a filter: its nest of maps, with the filter a
    // condition around the innermost map's element ([`filtered_nest`]).
    if let Some((value, predicates, innermost)) = filtered_nest(&expr) {
        let depth = path.filters.len();
        // The path holds each guard, the predicate's own nodes copied.
        let filters: Vec<Expr> = {
            let (nest, arity) = uncurried(value).expect("a filtered nest's value");
            let binders = nest_levels(nest, arity, true)
                .expect("a filtered nest's maps")
                .binders;
            let _copy = provenance::copy_frame("transact.comprehension_filter");
            predicates
                .iter()
                .map(|predicate| {
                    let (guard, renaming) =
                        nest_guard(predicate, &binders).expect("a filtered nest's predicate");
                    let mut guard = guard.clone_preserving_ids();
                    renaming.rewrite_expr(&mut guard);
                    guard
                })
                .collect()
        };
        path.filters
            .extend(filters.into_iter().map(|filter| (innermost, filter)));
        let mut expr = expr;
        let TypedExprNode::Cast { value, .. } = &mut expr.node else {
            unreachable!("a filtered nest is a cast")
        };
        **value = strip(std::mem::take(value), root_cells, enclosing, path, out);
        path.filters.truncate(depth);
        return expr;
    }
    // A comprehension: a loop over its source whose element is its body, as a `For` is, with its
    // filter a condition around the element ([`comprehension`]).
    if comprehension(&expr).is_some() {
        return strip_comprehension(expr, root_cells, enclosing, path, out);
    }
    // A binding: in scope for its body, where a block reading it takes a copy.
    if matches!(&expr.node, TypedExprNode::Let { .. }) {
        let Expr {
            node,
            ty,
            user_annotation,
            capabilities,
            own_capabilities,
            node_id,
            site,
        } = expr;
        let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = node
        else {
            unreachable!("guarded above")
        };
        // A binding's value is not the spine: the bindings in it, an inlined call's, are out of
        // scope where the stores are placed, the top level's included.
        let local = std::mem::replace(&mut path.local, true);
        let bound_expr = strip(*bound_expr, root_cells, enclosing, path, out);
        path.local = local;
        let depth = path.lets.len();
        if path.local {
            // The path holds the binding, the node's own copied.
            let _copy = provenance::copy_frame("transact.path_let");
            path.lets.push((
                binding.duplicate(),
                PathBound::Value(bound_expr.clone_preserving_ids()),
            ));
        }
        let body = strip(*body, root_cells, enclosing, path, out);
        path.lets.truncate(depth);
        return Expr {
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
        }
        .absorbing_children_capabilities();
    }
    // A branch: each arm's body runs where its test holds and no earlier arm's did.
    if matches!(&expr.node, TypedExprNode::Case { .. }) {
        let Expr {
            node,
            ty,
            user_annotation,
            capabilities,
            own_capabilities,
            node_id,
            site,
        } = expr;
        let TypedExprNode::Case {
            scrutinee,
            branches,
            refuted,
        } = node
        else {
            unreachable!("guarded above")
        };
        let scrutinee = scrutinee.map(|s| Box::new(strip(*s, root_cells, enclosing, path, out)));
        let mut tests: Vec<ArmTest> = Vec::new();
        let branches = branches
            .into_iter()
            .map(|branch| {
                let crate::ccl::Branch {
                    pattern,
                    guard,
                    body,
                } = branch;
                let guard = strip(guard, root_cells, enclosing, path, out);
                let depth = path.lets.len();
                let local = std::mem::replace(&mut path.local, true);
                let test = match (&pattern, &scrutinee) {
                    (Some(pattern), Some(scrutinee)) => {
                        // The arm's path and its test each hold the payload's binding, the
                        // pattern's own copied.
                        let _copy = provenance::copy_frame("transact.arm_payload");
                        path.lets.push((
                            pattern.binding.duplicate(),
                            PathBound::Payload {
                                scrutinee: scrutinee.as_ref().clone_preserving_ids(),
                                tag: pattern.tag(),
                            },
                        ));
                        ArmTest::Tag {
                            scrutinee: Box::new(scrutinee.as_ref().clone_preserving_ids()),
                            tag: pattern.tag(),
                            payload: pattern.binding.duplicate(),
                            guard: Box::new(guard.clone_preserving_ids()),
                        }
                    }
                    _ => ArmTest::Guard(guard.clone_preserving_ids()),
                };
                tests.push(test);
                path.conditions
                    .push(tests.iter().map(ArmTest::copy).collect());
                let body = strip(body, root_cells, enclosing, path, out);
                path.conditions.pop();
                path.local = local;
                path.lets.truncate(depth);
                crate::ccl::Branch {
                    pattern,
                    guard,
                    body,
                }
            })
            .collect();
        return Expr {
            node: TypedExprNode::Case {
                scrutinee,
                branches,
                refuted,
            },
            ty,
            user_annotation,
            capabilities,
            own_capabilities,
            node_id,
            site,
        }
        .absorbing_children_capabilities();
    }
    let mut expr = expr;
    expr.map_children(|c| strip(c, root_cells, enclosing, path, out));
    expr
}

/// Strip a comprehension ([`comprehension`]) as a `For`: its source in the scope around it, and
/// its element with the comprehension as the enclosing loop, under its filter's guards as a
/// condition around the element. A site in the element runs at the positions of the source where
/// the filter holds, once each.
fn strip_comprehension(
    mut expr: Expr,
    root_cells: &HashSet<Name>,
    enclosing: Option<&Enclosing<'_>>,
    path: &mut Path,
    out: &mut Stripped,
) -> Expr {
    let node_id = expr.node_id();
    // Each guard reads the item through its own binder, renamed to the map's. The path holds
    // the condition, the predicate's own nodes copied.
    let guards: Vec<Expr> = {
        let (map, predicates) = comprehension(&expr).expect("called on a comprehension");
        let (_, source, target, _) = comprehension_map(map).expect("a comprehension holds its map");
        let _copy = provenance::copy_frame("transact.comprehension_filter");
        predicates
            .iter()
            .map(|predicate| {
                let (item, guard) =
                    filter_guard(predicate, source).expect("a recognized filter's predicate");
                let mut guard = guard.clone_preserving_ids();
                Subst::id()
                    .extended_rename(item, &target.name)
                    .rewrite_expr(&mut guard);
                guard
            })
            .collect()
    };
    let map = if let TypedExprNode::Cast { value, .. } = &mut expr.node {
        value.as_mut()
    } else {
        &mut expr
    };
    let map_id = map.node_id();
    let (position, source, target, body) = comprehension_map_mut(map);
    *source = strip(std::mem::take(source), root_cells, enclosing, path, out);
    let frame = Enclosing::new(
        enclosing, path, position, target, source, body, root_cells, node_id,
    );
    let mut inner = path.in_loop();
    // Its own filter, and the filter of a comprehension over several generators whose innermost
    // generator it is.
    let nest_filters: Vec<Expr> = {
        let _copy = provenance::copy_frame("transact.comprehension_filter");
        path.filters
            .iter()
            .filter(|(map, _)| *map == map_id)
            .map(|(_, filter)| filter.clone_preserving_ids())
            .collect()
    };
    if let Some(filter) = guards
        .into_iter()
        .chain(nest_filters)
        .reduce(|outer, inner| {
            Expr::binop(outer, BinOpKind::BoolLogic(LogicKind::And), inner)
                .with_ty(Type::Base(BaseType::Bool))
        })
    {
        inner.conditions.push(vec![ArmTest::Guard(filter)]);
    }
    *body = strip(
        std::mem::take(body),
        root_cells,
        Some(&frame),
        &mut inner,
        out,
    );
    expr
}

impl Path {
    /// The path in the body of a loop standing here. A binding in the body is out of scope where
    /// the stores are placed. The branches around the loop run it at all of its positions or at
    /// none, so a site in it keeps their conditions, which read nothing of the loop's item, and
    /// the bindings ahead of the loop they read.
    fn in_loop(&self) -> Path {
        let _copy = provenance::copy_frame("transact.loop_path");
        Path {
            local: true,
            lets: self
                .lets
                .iter()
                .map(|(binding, bound)| (binding.duplicate(), bound.copy()))
                .collect(),
            conditions: self
                .conditions
                .iter()
                .map(|arms| arms.iter().map(ArmTest::copy).collect())
                .collect(),
            filters: self
                .filters
                .iter()
                .map(|(map, filter)| (*map, filter.clone_preserving_ids()))
                .collect(),
        }
    }
}

/// The source of a site keyed on a loop over `source`, standing at `path` in the body of
/// `outer`: a copy under copies of the bindings of `path` it reads, minted under the caller's
/// recording. The value of a block in the loops around it is read at their positions, which the
/// nest of the loops' sources binds ([`Enclosing::site`]).
fn loop_site_source(path: &Path, source: &Expr, outer: Option<&Enclosing<'_>>) -> Expr {
    let (mut source, carried) = under_path_lets(path, source.duplicate());
    assert!(
        carried.is_empty() || outer.is_some(),
        "a block's value is carried only in a loop"
    );
    for (binding, committed) in carried.into_iter().rev() {
        let outer = outer.expect("asserted above");
        let values = tvar(
            &committed.values,
            Type::data_fun(committed.domain.clone(), binding.ty.clone()),
        );
        let value = apply_ty(
            outer.key(committed.depth, &committed.domain),
            values,
            binding.ty.clone(),
        );
        let ty = source.ty.clone();
        source = Expr::let_in(binding, value, source).with_ty(ty);
    }
    source
}

/// `effect` as the write of a snapshot of nested loops, one of `fed` ([`Stripped::fed`]): the
/// snapshot, its value's type, and the name of its values.
fn fed_snapshot_write<'a>(
    effect: &'a Expr,
    fed: &'a HashMap<Name, Name>,
) -> Option<(&'a Name, &'a Type, &'a Name)> {
    let TypedExprNode::MutWrite {
        place: Place {
            root: PlaceRoot::Binding(name),
            ..
        },
        value,
    } = &effect.node
    else {
        return None;
    };
    Some((name, &value.ty, fed.get(name)?))
}

/// Push onto `path` the snapshot `name` of nested loops, of type `ty`, written in the loop
/// `innermost` with `values` its values ([`Stripped::fed`]): a site after the write reads it at
/// the positions of `innermost` and the loops around it, as it reads an earlier block's value.
/// Mints the loops' site source, for its domain, under the caller's recording.
fn push_fed_snapshot(
    path: &mut Path,
    values: &Name,
    innermost: &Enclosing<'_>,
    name: &Name,
    ty: &Type,
) {
    let (domain, _) = fun_parts(&innermost.site().source.ty);
    path.lets.push((
        binding(name.clone(), ty.clone()),
        PathBound::BlockValue(CommittedValues {
            values: values.clone(),
            domain,
            depth: innermost.levels().len(),
        }),
    ));
}

/// Push onto `path` each snapshot of nested loops among `effects`, the writes a block lifts onto
/// its loop ([`partition_txn_by_domain`]). A snapshot the block takes of a variable it writes
/// itself stands at the read, in the block ([`Snapshot::snapshot_reads_of_its_own_writes`]), and
/// the block reads it from its values as a site after it does.
fn push_lifted_snapshots(
    path: &mut Path,
    fed: &HashMap<Name, Name>,
    enclosing: Option<&Enclosing<'_>>,
    effects: &[Expr],
) {
    for effect in effects {
        if let Some((name, ty, values)) = fed_snapshot_write(effect, fed) {
            let innermost = enclosing.expect("a snapshot of nested loops is written in them");
            push_fed_snapshot(path, values, innermost, name, ty);
        }
    }
}

/// Refuse a site, a `with begin():` block that reads or writes a root cell ([`is_site`]), that
/// [`strip`] does not key on the loops around it: one under a lambda other than a comprehension's
/// element ([`comprehension`]). A site runs once per position of the loops it is keyed on, while
/// a lambda's body runs once per application. A call inlined into one is included.
pub fn refuse_unkeyed_sites(
    expr: &Expr,
    root_cells: &HashSet<Name>,
) -> Result<(), Located<String>> {
    /// `unkeyed` is the lambda around `e` that is no loop, if one is.
    fn walk(
        e: &Expr,
        domains: &CellDomains,
        unkeyed: Option<&'static str>,
    ) -> Result<(), Located<String>> {
        if let TypedExprNode::Begin { domain, body, .. } = &e.node
            && is_site(&e.capabilities, body, &domains.reachable_from(domain))
            && let Some(place) = unkeyed
        {
            return Err(Located::new(
                format!(
                    "a `with begin():` transaction {place} is not compiled yet: a transaction's \
                     commit is keyed on the loops around it"
                ),
                e.node_id(),
            ));
        }
        let walk_children = |e: &Expr, unkeyed: Option<&'static str>| {
            let mut result = Ok(());
            e.any_child(|c| {
                result = walk(c, domains, unkeyed);
                result.is_err()
            });
            result
        };
        // A comprehension's element is a loop's body.
        if let Some((map, _)) = comprehension(e) {
            let (_, source, _, body) = comprehension_map(map).expect("a comprehension's map");
            walk(source, domains, unkeyed)?;
            return walk(body, domains, unkeyed);
        }
        if let Some((value, ..)) = filtered_nest(e) {
            return walk(value, domains, unkeyed);
        }
        // A map, or a nest of maps flattened by `uncurry`, under a cast whose refinement is no
        // filter over its items runs its element at the positions the refinement states, which
        // no loop over its sources keys.
        if let TypedExprNode::Cast { value, .. } = &e.node
            && (comprehension_map(value).is_some()
                || uncurried(value)
                    .is_some_and(|(nest, arity)| nest_levels(nest, arity, true).is_some()))
        {
            return walk_children(
                value,
                Some("in a comprehension whose domain's refinement is not a filter over its items"),
            );
        }
        if matches!(e.node, TypedExprNode::Lambda { .. }) {
            return walk_children(
                e,
                Some("in a function value other than a comprehension's element"),
            );
        }
        walk_children(e, unkeyed)
    }
    walk(expr, &CellDomains::of(expr, root_cells), None)
}

/// Refuse a comprehension's filter that runs a transaction, on the tree inference leaves, at the
/// innermost node that runs it.
///
/// A filter is the refinement of the comprehension's domain, the predicate of a cast's target
/// (`crate::ccl::comprehension`), and inlining puts the transaction's block in that predicate. The
/// predicate reads the filter at the item of a copy of the comprehension's source, so a source that
/// runs a transaction puts one there too. Planning compiles each copy of a predicate where its type
/// stands, so a block there would commit once per copy, and nothing gives a predicate's block a
/// site of its own. A filter's transaction whose result is assigned to a variable ahead of the
/// comprehension compiles, and so does one per element bound in a `for` loop that feeds the
/// elements it keeps.
pub fn refuse_transactions_in_filters(expr: &Expr) -> Result<(), Located<String>> {
    use crate::ccl::capabilities::Effect;
    /// The innermost node under `e`, `e` included, whose own capabilities run a transaction.
    fn running(e: &Expr) -> Option<NodeId> {
        let mut found = None;
        e.any_child(|c| {
            found = running(c);
            found.is_some()
        });
        found.or_else(|| {
            e.own_capabilities
                .set()
                .causes
                .contains(&Effect::RunTransaction)
                .then(|| e.node_id())
        })
    }
    fn walk(e: &Expr) -> Result<(), Located<String>> {
        if let TypedExprNode::Cast { target, .. } = &e.node
            && let Some(refinements) = crate::ccl::ccl_utils::cast_target_refinement(target)
            && let Some(at) = refinements.iter().find_map(|r| running(&r.predicate))
        {
            return Err(Located::new(
                "a transaction in a comprehension's filter, or in the source of a comprehension \
                 with a filter, is not compiled yet: assign the result of a transaction that reads \
                 no element to a variable ahead of the comprehension, or bind each element's \
                 result in a `for` loop that feeds the elements it keeps"
                    .to_string(),
                at,
            ));
        }
        let mut result = Ok(());
        e.any_child(|c| {
            result = walk(c);
            result.is_err()
        });
        result
    }
    walk(expr)
}

/// Refuse a `with begin():` block in value position in a loop that reads an induction accumulator
/// the loop or a loop around it writes, or sits under a condition reading one, at the block. The
/// store of such a block reads what its loops' iterations compute, while the loops read the values
/// the store commits, and [`splice_stores`] places no store between the two. A block in statement
/// position commits nothing the loops read, so its store follows them.
pub fn refuse_valued_blocks_reading_their_loop(
    expr: &Expr,
    root_cells: &HashSet<Name>,
) -> Result<(), Located<String>> {
    /// `loop_state` holds the accumulators of the loops around `e` and the bindings reading them;
    /// `under` is whether a condition around `e` in those loops reads one.
    fn walk(
        e: &Expr,
        root_cells: &HashSet<Name>,
        loop_state: &mut HashSet<Name>,
        under: bool,
    ) -> Result<(), Located<String>> {
        let reads_state = |e: &Expr, state: &HashSet<Name>| {
            free_names_in_value(e).iter().any(|n| state.contains(n))
        };
        match &e.node {
            TypedExprNode::For { iter, body, .. } => {
                walk(iter, root_cells, loop_state, under)?;
                let mut state = loop_state.clone();
                state.extend(loop_induction_writes(body, root_cells));
                return walk(body, root_cells, &mut state, under);
            }
            TypedExprNode::Let { bound_expr, .. }
                if matches!(bound_expr.node, TypedExprNode::Begin { .. })
                    && (under || loop_state.iter().any(|n| mentions_var(bound_expr, n))) =>
            {
                return Err(Located::new(
                    "a `with begin():` block in value position that reads a variable a loop around \
                     it accumulates into, or a binding computed from one, or under a condition \
                     that reads one, is not compiled yet; read it in a block in statement position"
                        .to_string(),
                    bound_expr.node_id(),
                ));
            }
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                walk(bound_expr, root_cells, loop_state, under)?;
                if reads_state(bound_expr, loop_state) {
                    loop_state.insert(binding.name.clone());
                }
                return walk(body, root_cells, loop_state, under);
            }
            // An arm runs where its own test holds and no earlier arm's did, so it is under
            // every test up to its own.
            TypedExprNode::Case {
                scrutinee,
                branches,
                ..
            } => {
                let mut tested = scrutinee
                    .as_ref()
                    .is_some_and(|s| reads_state(s, loop_state));
                if let Some(s) = scrutinee {
                    walk(s, root_cells, loop_state, under)?;
                }
                for branch in branches {
                    walk(&branch.guard, root_cells, loop_state, under)?;
                    tested = tested || reads_state(&branch.guard, loop_state);
                    walk(&branch.body, root_cells, loop_state, under || tested)?;
                }
                return Ok(());
            }
            _ => {}
        }
        let mut result = Ok(());
        e.any_child(|c| {
            result = walk(c, root_cells, loop_state, under);
            result.is_err()
        });
        result
    }
    walk(expr, root_cells, &mut HashSet::new(), false)
}

/// Refuse a `with begin():` block an exception escapes ([`TypedExprNode::Begin`]'s
/// `commits_on`) where the abort is not compiled: one that writes a variable that is not
/// transactional, and one that mentions no root cell but sends output. The first's
/// induction writes leave the block onto the enclosing loop ([`partition_txn_by_domain`]), and the
/// second is unwrapped onto it, so in both the writes or the outputs stand whatever the block
/// decides, where the abort must undo them (`docs/chl-spec.md`, "Exceptions"). A block that only
/// reads a root cell is a site, and its abort sends nothing as a writing
/// transaction's does.
pub fn refuse_uncompiled_aborting_blocks(
    expr: &Expr,
    root_cells: &HashSet<Name>,
) -> Result<(), Located<String>> {
    refuse_uncompiled_aborting_blocks_in(expr, root_cells, &CellDomains::of(expr, root_cells))
}

fn refuse_uncompiled_aborting_blocks_in(
    expr: &Expr,
    root_cells: &HashSet<Name>,
    domains: &CellDomains,
) -> Result<(), Located<String>> {
    if let TypedExprNode::Begin {
        domain,
        body,
        commits_on: Some(_),
    } = &expr.node
    {
        if let Some(name) = first_non_txn_write(body, root_cells) {
            return Err(Located::new(
                format!(
                    "`{name}`, which is not transactional, is written inside a `with begin():` block \
                 an exception escapes; undoing such a write when the exception aborts the \
                 transaction is not compiled yet"
                ),
                expr.node_id(),
            ));
        }
        // A block sends output by feeding a feed, the program's or one bound to a sink.
        let sends = expr
            .capabilities
            .set()
            .causes
            .iter()
            .any(crate::ccl::capabilities::Effect::contributes_to_a_feed);
        if !is_site(&expr.capabilities, body, &domains.reachable_from(domain)) && sends {
            return Err(Located::new(
                "a `with begin():` block an exception escapes that sends output and mentions no \
                 root cell is not compiled yet"
                    .to_string(),
                expr.node_id(),
            ));
        }
    }
    let mut result = Ok(());
    expr.any_child(|c| {
        result = refuse_uncompiled_aborting_blocks_in(c, root_cells, domains);
        result.is_err()
    });
    result
}

/// Refuse a `with begin():` block that reads or writes a root cell, a site of its
/// store, where [`strip`] cannot give its site the positions it runs at ([`restrict_to_path`]):
///
/// - in a branch whose condition reads an induction accumulator of another loop or the value of
///   a block that mentions no root cell: no source the site could carry holds
///   either. The value of a site is carried, and an accumulator of the block's own loop gates
///   its source ([`restrict_to_path`], [`RawSite::gate`]);
/// - in a loop under a branch whose condition reads the value of a site outside the loop, a
///   value over the singleton that a source over the loop's positions cannot carry;
/// - reading, or under a condition reading, a binding in a loop's body or a branch whose value
///   writes, feeds, declares a channel or holds a loop or a block, which a copy would repeat, or
///   a variable declared there, which has no copy. Mutability elimination leaves such a variable
///   only where a loop writes it, or a branch that does not merge in place
///   ([`crate::ccl::mut_elim::eliminate_sequential_variables`]).
///
/// A loop under a branch runs at all of its positions or at none, so a block in it is under the
/// branch's condition too.
///
/// Exception elimination places a block after a statement that may raise in the branch where
/// nothing raised, and a block in a loop an exception escapes in the branch where no earlier
/// iteration raised (`crate::ccl::exceptions`). A block that mentions no root cell
/// is unwrapped where it stands, so the branch still gates it.
pub fn refuse_conditional_sites(
    expr: &Expr,
    root_cells: &HashSet<Name>,
) -> Result<(), Located<String>> {
    struct Walk<'a> {
        root_cells: &'a HashSet<Name>,
        domains: CellDomains,
        /// Names a condition cannot read: induction accumulators, and bindings of the value of a
        /// block that mentions no root cell or of a value reading one.
        opaque: HashSet<Name>,
        /// Those of them holding or reading the exception a loop's earlier iterations raised,
        /// the accumulator exception elimination gives a loop an exception escapes.
        escaping: HashSet<Name>,
        /// The bindings a site copies, in a loop's body or a branch: the names each reads,
        /// and whether its value has an effect a copy would repeat.
        local: HashMap<Name, (HashSet<Name>, bool)>,
        /// Bindings of a site's value, or of a value reading one. Outside a loop such a value is
        /// the one its site commits at the singleton, which a site in a loop cannot carry over
        /// the loop's positions.
        block_values: HashSet<Name>,
        /// The induction accumulators the outermost loop around the walk writes, and the
        /// bindings in it reading only those among the names a condition cannot read. A site
        /// gates its source on them once it carries their values ([`RawSite::gate`]).
        own: HashSet<Name>,
        /// Whether the walk is in a loop.
        in_loop: bool,
    }
    /// Whether a copy of `e` would repeat something: an effect it causes, or a feed it declares,
    /// which is no effect but a channel of its own.
    fn has_effect(e: &Expr) -> bool {
        !e.capabilities.set().causes.is_empty() || crate::ccl::channelize::holds_defer(e)
    }
    impl Walk<'_> {
        /// `names` and the names of the copied bindings they read, through one another.
        fn closure(&self, names: HashSet<Name>) -> HashSet<Name> {
            let mut seen = HashSet::new();
            let mut work: Vec<Name> = names.into_iter().collect();
            while let Some(name) = work.pop() {
                if seen.insert(name.clone())
                    && let Some((reads, _)) = self.local.get(&name)
                {
                    work.extend(reads.iter().cloned());
                }
            }
            seen
        }

        /// Check the block `begin`, whose body is `body`, whose capabilities are `footprint` and
        /// which commits in `domain`, and refuse it at `begin`.
        fn block(
            &self,
            begin: NodeId,
            domain: &Type,
            body: &Expr,
            footprint: &crate::ccl::capabilities::Capabilities,
            conditions: &[HashSet<Name>],
            outside: usize,
        ) -> Result<(), Located<String>> {
            if !is_site(footprint, body, &self.domains.reachable_from(domain)) {
                return Ok(());
            }
            // The first `outside` conditions are those of the branches around the block's loop.
            let around_the_loop =
                self.closure(conditions[..outside].iter().flatten().cloned().collect());
            if around_the_loop
                .iter()
                .any(|name| self.block_values.contains(name))
            {
                return Err(Located::new(
                    "a loop holding a `with begin():` block that reads or writes a root \
                     cell, under a condition on the value of a `with begin():` block outside \
                     the loop, is not compiled yet"
                        .to_string(),
                    begin,
                ));
            }
            let condition = self.closure(conditions.iter().flatten().cloned().collect());
            let mut opaque: Vec<&Name> = condition
                .iter()
                .filter(|name| self.opaque.contains(*name))
                .collect();
            // Exception elimination gates each iteration of a loop an exception escapes on the
            // exception its earlier iterations raised, held in an accumulator of its own.
            if opaque.iter().any(|name| self.escaping.contains(*name)) {
                return Err(Located::new(
                    "a `with begin():` block that reads or writes a root cell, in a \
                     loop an exception escapes, is not compiled yet"
                        .to_string(),
                    begin,
                ));
            }
            // An accumulator of the block's own loop, read inside the loop, is carried.
            opaque.retain(|name| !self.own.contains(*name) || around_the_loop.contains(*name));
            if !opaque.is_empty() {
                return Err(Located::new(
                    "a `with begin():` block that reads or writes a root cell, under \
                     a condition that reads an induction accumulator or the value of a `with \
                     begin():` block that mentions no root cell, is not compiled yet"
                        .to_string(),
                    begin,
                ));
            }
            let copied = self
                .closure(
                    free_names_in_value(body)
                        .into_iter()
                        .collect::<HashSet<_>>(),
                )
                .into_iter()
                .chain(condition);
            if copied
                .filter_map(|name| self.local.get(&name))
                .any(|(_, effect)| *effect)
            {
                return Err(Located::new(
                    "a `with begin():` block that reads or writes a root cell, \
                     reading or under a condition reading a binding in its loop or branch whose \
                     value writes, feeds or holds a loop or a block, or a variable declared there \
                     and written in a loop, or in a branch that also outputs, loops, runs a block \
                     or writes part of a variable, is not compiled yet"
                        .to_string(),
                    begin,
                ));
            }
            Ok(())
        }

        fn walk(
            &mut self,
            e: &Expr,
            local: bool,
            conditions: &mut Vec<HashSet<Name>>,
            outside: usize,
        ) -> Result<(), Located<String>> {
            match &e.node {
                TypedExprNode::Begin { domain, body, .. } => {
                    return self.block(
                        e.node_id(),
                        domain,
                        body,
                        &e.capabilities,
                        conditions,
                        outside,
                    );
                }
                TypedExprNode::MutDecl { binding, init, .. }
                    if !self.root_cells.contains(&binding.name) =>
                {
                    self.opaque.insert(binding.name.clone());
                    if binding.name.is_exception_loop() {
                        self.escaping.insert(binding.name.clone());
                    }
                    // Mutability elimination leaves a variable after inlining only where a loop
                    // or a branch that does not merge in place writes it, so its value has no
                    // copy (`crate::ccl::mut_elim::eliminate_sequential_variables`).
                    if local {
                        let reads = free_names_in_value(init).into_iter().collect();
                        self.local.insert(binding.name.clone(), (reads, true));
                    }
                }
                TypedExprNode::Let {
                    binding,
                    bound_expr,
                    body,
                } => {
                    // The value of a site: a later block reads it from the values its site
                    // commits, which its own source carries.
                    let mut block_value = false;
                    if let TypedExprNode::Begin {
                        domain,
                        body: block,
                        ..
                    } = &bound_expr.node
                    {
                        block_value = is_site(
                            &bound_expr.capabilities,
                            block,
                            &self.domains.reachable_from(domain),
                        );
                        self.block(
                            bound_expr.node_id(),
                            domain,
                            block,
                            &bound_expr.capabilities,
                            conditions,
                            outside,
                        )?;
                    } else {
                        self.walk(bound_expr, local, conditions, outside)?;
                    }
                    let reads = if block_value {
                        HashSet::new()
                    } else {
                        free_names_in_value(bound_expr)
                            .into_iter()
                            .collect::<HashSet<_>>()
                    };
                    if (!block_value && contains_begin(bound_expr))
                        || reads.iter().any(|n| self.opaque.contains(n))
                    {
                        self.opaque.insert(binding.name.clone());
                        if !contains_begin(bound_expr)
                            && reads
                                .iter()
                                .filter(|n| self.opaque.contains(*n))
                                .all(|n| self.own.contains(n))
                        {
                            self.own.insert(binding.name.clone());
                        }
                    }
                    if block_value || reads.iter().any(|n| self.block_values.contains(n)) {
                        self.block_values.insert(binding.name.clone());
                    }
                    if reads.iter().any(|n| self.escaping.contains(n)) {
                        self.escaping.insert(binding.name.clone());
                    }
                    if local {
                        let effect = !block_value && has_effect(bound_expr);
                        self.local.insert(binding.name.clone(), (reads, effect));
                    }
                    return self.walk(body, local, conditions, outside);
                }
                TypedExprNode::Case {
                    scrutinee,
                    branches,
                    ..
                } => {
                    let scrutinee_reads = match scrutinee {
                        Some(s) => {
                            self.walk(s, local, conditions, outside)?;
                            free_names_in_value(s).into_iter().collect::<HashSet<_>>()
                        }
                        None => HashSet::new(),
                    };
                    let mut tests = scrutinee_reads.clone();
                    for branch in branches {
                        self.walk(&branch.guard, local, conditions, outside)?;
                        tests.extend(free_names_in_value(&branch.guard));
                        if let Some(pattern) = &branch.pattern {
                            self.local.insert(
                                pattern.binding.name.clone(),
                                (scrutinee_reads.clone(), false),
                            );
                        }
                        conditions.push(tests.clone());
                        let result = self.walk(&branch.body, true, conditions, outside);
                        conditions.pop();
                        result?;
                    }
                    return Ok(());
                }
                // The branches around a loop run it at all of its positions or at none, so a
                // block in it is under their conditions too. A site in nested loops reads an
                // accumulator of any of them through a snapshot where its condition stands
                // ([`snapshot_accumulator_reads`]), so the conditions inside the outermost loop
                // and the accumulators it writes, its inner loops' included, are its loop's.
                TypedExprNode::For { iter, body, .. } => {
                    self.walk(iter, local, conditions, outside)?;
                    let (outside, writes) = if self.in_loop {
                        (outside, self.own.clone())
                    } else {
                        (
                            conditions.len(),
                            loop_induction_writes(body, self.root_cells),
                        )
                    };
                    let own = std::mem::replace(&mut self.own, writes);
                    let in_loop = std::mem::replace(&mut self.in_loop, true);
                    let result = self.walk(body, true, conditions, outside);
                    self.own = own;
                    self.in_loop = in_loop;
                    return result;
                }
                _ => {}
            }
            let mut result = Ok(());
            e.any_child(|c| {
                result = self.walk(c, local, conditions, outside);
                result.is_err()
            });
            result
        }
    }
    Walk {
        root_cells,
        domains: CellDomains::of(expr, root_cells),
        opaque: HashSet::new(),
        escaping: HashSet::new(),
        local: HashMap::new(),
        block_values: HashSet::new(),
        own: HashSet::new(),
        in_loop: false,
    }
    .walk(expr, false, &mut Vec::new(), 0)
}

/// Strip a `with begin():` block in value position, `let x = Begin{block} in rest`, and return
/// the continuation that reads its value ([`BlockValue`]), with, in a loop, the binding `x` and
/// the `values` it is read from, which a later block reading `x` has its source carry.
///
/// A block that mentions no root cell needs no commit: its value is the value
/// of its chain. A block that mentions one becomes a site whose spine ends in `let __v = tail in
/// __block_value << __v`: the walk merges a tail `Case` that writes as it merges a bound one
/// ([`WriterWalk`]), so the feed sits on the spine and every path commits. Outside a loop the site
/// runs over a singleton source, and the continuation binds `x` to the one value it commits. Inside
/// loops, `x` is the value committed at their tuple of positions, or at the one loop's position,
/// read where the block stood.
fn strip_valued_block(
    expr: Expr,
    root_cells: &HashSet<Name>,
    enclosing: Option<&Enclosing<'_>>,
    path: &mut Path,
    out: &mut Stripped,
) -> (Expr, Option<(TypedBinding, CommittedValues, Expr)>) {
    let stmt_id = expr.node_id;
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body: rest,
    } = expr.node
    else {
        unreachable!("called on a `let`")
    };
    let begin_id = bound_expr.node_id;
    // What the block's transactions read and write, as its capabilities state it (`txn_keys`).
    let footprint = bound_expr.capabilities.clone();
    let additional_accesses = bound_expr.own_capabilities.clone();
    let TypedExprNode::Begin {
        domain,
        body: block,
        commits_on,
        ..
    } = bound_expr.node
    else {
        unreachable!("called on a `let` of a `Begin`")
    };
    let reachable = out.domains.reachable_from(&domain);
    if !is_site(&footprint, &block, &reachable) {
        let g = provenance::enter(
            stmt_id,
            "transact.unwrap_txn",
            provenance::Nature::Machinery,
        );
        g.blame(&[begin_id]);
        return (
            Expr::let_in_preserving(stmt_id, binding, *block, *rest),
            None,
        );
    }
    let g = provenance::enter(
        stmt_id,
        "transact.block_value",
        provenance::Nature::Expansion,
    );
    g.blame(&[begin_id]);
    let value_ty = binding.ty.clone();
    let frame = site_source(enclosing);
    let (dom, _) = fun_parts(&frame.source.ty);
    let defer = Name::fresh("__block_value");
    let values = Name::fresh("__values");
    let block = feed_block_value(*block, &defer, &value_ty);
    let block = crate::ccl::ccl_utils::statement_tag_cases_to_guards(&mut Closed::default(), block);
    let (txn_block, lifted) = partition_txn_by_domain(block, root_cells);
    // In a branch the site runs where the branch's condition holds, and the path lends the block
    // the bindings it reads and the values of earlier blocks ([`restrict_to_path`]).
    let depth = path.lets.len();
    push_lifted_snapshots(path, &out.fed, enclosing, &lifted);
    let (site_target, source, txn_block, gate) = restrict_to_path(
        path,
        &frame.position,
        &frame.target,
        frame.source,
        &frame.parts,
        &frame.positions,
        txn_block,
        &frame.writes,
    );
    path.lets.truncate(depth);
    let (read_keys, write_keys) = txn_keys(&footprint, &txn_block, &reachable);
    out.sites.push(RawSite {
        parent: stmt_id,
        target: site_target,
        position: frame.position,
        loops: frame.positions.len(),
        source,
        block: txn_block,
        read_keys,
        write_keys,
        footprint,
        additional_accesses,
        enclosing_writes: frame.writes,
        value: Some(BlockValue {
            defer,
            values: values.clone(),
            commits_on,
        }),
        gate,
    });
    let (rest, value) = match enclosing {
        // In a loop, `x` is the value committed at the loop's position, or in nested loops at
        // the tuple of their positions, read where the block stands: the site runs at exactly
        // the positions that reach here.
        Some(innermost) => {
            let depth = innermost.levels().len();
            let all = tvar(&values, Type::data_fun(dom.clone(), value_ty.clone()));
            let at = apply_ty(innermost.key(depth, &dom), all, value_ty);
            let committed = CommittedValues {
                values,
                domain: dom,
                depth,
            };
            (*rest, Some((binding, committed, at)))
        }
        // The site commits once, over the singleton: `x` is that commit's value.
        None => {
            let committed = tvar(&values, Type::data_fun(dom, value_ty.clone()));
            let mut sole = Expr::aggregate(committed, crate::ccl::AggregateKind::Sole);
            sole.ty = value_ty;
            (Expr::let_in(binding, sole, *rest), None)
        }
    };
    (prepend_effects(lifted, rest), value)
}

/// The item binder, source and enclosing induction writes of a block's site: the enclosing
/// loops' ([`Enclosing::site`]), or outside a loop a synthesized singleton `[unit]`, one item
/// and so one transaction.
fn site_source(enclosing: Option<&Enclosing<'_>>) -> SiteSource {
    match enclosing {
        Some(innermost) => innermost.site(),
        None => {
            let target = binding(Name::fresh("__txn_item"), Type::Base(BaseType::Unit));
            let mut unit = Expr::lit(Lit::Unit);
            unit.ty = Type::Base(BaseType::Unit);
            let mut source = Expr::list(vec![unit]);
            source.ty = Type::data_fun(Type::UIntRange(1), Type::Base(BaseType::Unit));
            SiteSource {
                position: Name::fresh("__pos"),
                target,
                source,
                writes: HashSet::new(),
                parts: Vec::new(),
                positions: Vec::new(),
            }
        }
    }
}

/// `block`, the body of a block in value position, ending in `let __v = tail in defer << __v`
/// rather than in its value `tail`.
fn feed_block_value(block: Expr, defer: &Name, value_ty: &Type) -> Expr {
    let unit_ty = Type::Base(BaseType::Unit);
    match block.node {
        TypedExprNode::ExprStmt { expr, body } => Expr::expr_stmt_preserving(
            block.node_id,
            *expr,
            feed_block_value(*body, defer, value_ty),
        ),
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => Expr::let_in_preserving(
            block.node_id,
            binding,
            *bound_expr,
            feed_block_value(*body, defer, value_ty),
        ),
        tail => {
            let tail = Expr {
                node: tail,
                ..block
            };
            let v = Name::fresh("__v");
            let mut feed = Expr::feed(
                defer.clone(),
                Occurrence::mint(),
                tvar(&v, value_ty.clone()),
            );
            // The row a feed is fed at is inference's, and this one is built after it: the
            // value is the block's whole row.
            if let TypedExprNode::Feed { row, .. } = &mut feed.node {
                *row = value_ty.clone();
            }
            feed.ty = unit_ty.clone();
            let mut unit = Expr::lit(Lit::Unit);
            unit.ty = unit_ty;
            Expr::let_in(
                binding(v, value_ty.clone()),
                tail,
                Expr::expr_stmt(feed, unit),
            )
        }
    }
}

/// Splice a `with begin():` block's statement chain onto an enclosing spine by replacing the
/// block's terminal `Unit` with `rest`. Used to unwrap a block that mentions no root
/// cell (its feeds/local `let`s become ordinary loop-body statements). Each rebuilt node's type
/// follows its new continuation.
fn splice_txn_body(block: Expr, rest: Expr) -> Expr {
    match block.node {
        TypedExprNode::Lit(Lit::Unit) => rest,
        TypedExprNode::ExprStmt { expr, body } => {
            let node_id = block.node_id;
            let body = splice_txn_body(*body, rest);
            let ty = body.ty.read_value_type().clone();
            let capabilities =
                crate::ccl::capabilities::of_parts(&[&expr.capabilities, &body.capabilities]);
            Expr {
                node: TypedExprNode::ExprStmt {
                    expr,
                    body: Box::new(body),
                },
                ty,
                capabilities,
                own_capabilities: crate::ccl::capabilities::Capabilities::none(),
                user_annotation: None,
                node_id,
                site: None,
            }
        }
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            let node_id = block.node_id;
            let body = splice_txn_body(*body, rest);
            let ty = body.ty.clone();
            let capabilities =
                crate::ccl::capabilities::of_parts(&[&bound_expr.capabilities, &body.capabilities]);
            Expr {
                node: TypedExprNode::Let {
                    binding,
                    bound_expr,
                    body: Box::new(body),
                },
                ty,
                capabilities,
                own_capabilities: crate::ccl::capabilities::Capabilities::none(),
                user_annotation: None,
                node_id,
                site: None,
            }
        }
        // A mutable variable introduced *inside* the block. Unreachable: lowering does not
        // bind a `:=` introduction inside a `with begin():` block at all (the body
        // reference reports `Unbound variable`), so no block spine contains one.
        // When that gap closes this threads `rest` into the body exactly as the
        // `Let` arm above does — written as a `todo!` rather than that one-liner so
        // the first tree that reaches it is loud instead of silently plausible.
        TypedExprNode::MutDecl { .. } => todo!(
            "splice_txn_body: a mutable variable declared inside a `with begin():` block — \
             lowering cannot produce one yet"
        ),
        // A block that mentions no root cell is a `Let`/`ExprStmt`(feed)
        // chain ending in `Unit`;
        // any other terminal is unexpected — sequence it defensively before rest.
        _ => {
            let ty = rest.ty.read_value_type().clone();
            // A freshly-synthesized defensive sequencing wrapper.
            Expr::new(TypedExprNode::ExprStmt {
                expr: Box::new(block),
                body: Box::new(rest),
            })
            .with_ty(ty)
        }
    }
}

/// Partition a writing transaction by mutable variable domain: remove each induction
/// `MutWrite` (a target *not* in `root_cells`) from the spine of its body and return it
/// in the `Vec`, leaving the transactional remainder (mutable variable writes/reads, local
/// `let`s, feeds) as the body returned. The lifted induction writes become
/// siblings on the enclosing loop body (see [`strip`]), keeping the induction
/// accumulator out of the atomic commit. A bare top-level spine induction write is
/// therefore exactly the form outside a transaction (its placement inside one is inert). Only
/// top-level spine writes are lifted; a *guarded* induction write is rejected
/// up front by [`check_no_guarded_induction_write_in_txn`] (it would need commit-gated
/// carry-forward), so it never reaches here.
fn partition_txn_by_domain(block: Expr, root_cells: &HashSet<Name>) -> (Expr, Vec<Expr>) {
    let mut lifted = Vec::new();
    let mut env = HashMap::new();
    let txn_block = partition_spine(block, root_cells, &mut lifted, &mut env);
    (txn_block, lifted)
}

/// `env` carries the block spine's own `let` bindings, so a lifted write leaves
/// with the values it reads *inlined* rather than naming binders it is being
/// moved away from. The lift makes the write a sibling of the block on the
/// enclosing loop, where a block-spine binder is out of scope — and
/// A-normalization puts every mutable-variable read behind one of those binders
/// (`cnt := cnt + 1` arrives as `let __anf ^= cnt in cnt := __anf + 1`;
/// `crate::ccl::anf`, "A mutable-variable read is not atomic"). Inlining is the
/// model the mutability phases already use for a written value
/// (`crate::ccl::mut_elim`'s read-your-writes environment), for the same
/// reason: a value lifted out of a scope has to be self-contained.
///
/// The inlined read is evaluated where the write lands, so a definiens bound
/// before a write the lift crosses would report that write's value.
/// [`check_no_induction_write_reading_past_a_write`] rejects that block before the
/// phase runs, which is what leaves this arm free to discharge unconditionally.
///
/// **A binding the lift leaves with no consumer is dropped.** The transactional
/// remainder is what decides which of the block's writes are conditional ([`txn_keys`]) and
/// which induction accumulators the commit decision reads
/// ([`cross_domain_reads`]), so a read-binding left behind by the write that
/// consumed it claims a read the transaction no longer makes. For `cnt := cnt + 1`
/// that claim is `cnt`, and [`fold_cross_domain_loops`] then folds every loop
/// writing `cnt` into a cross-domain letrec for an accumulator no decision
/// reads.
fn partition_spine(
    expr: Expr,
    root_cells: &HashSet<Name>,
    lifted: &mut Vec<Expr>,
    env: &mut HashMap<Name, Expr>,
) -> Expr {
    let Expr {
        node,
        ty,
        user_annotation,
        capabilities,
        own_capabilities,
        node_id,
        site,
    } = expr;
    match node {
        TypedExprNode::ExprStmt { expr: effect, body } if matches!(&effect.node, TypedExprNode::MutWrite { place: Place { root: PlaceRoot::Binding(name), .. }, .. } if !root_cells.contains(name)) =>
        {
            lifted.push(Subst::discharge_env_in_place(
                *effect,
                env,
                crate::ccl::Ids::Fresh,
            ));
            partition_spine(*body, root_cells, lifted, env)
        }
        TypedExprNode::ExprStmt { expr: effect, body } => {
            let body = partition_spine(*body, root_cells, lifted, env);
            Expr {
                node: TypedExprNode::ExprStmt {
                    expr: effect,
                    body: Box::new(body),
                },
                ty,
                user_annotation,
                capabilities,
                own_capabilities,
                node_id,
                site,
            }
        }
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            // The binding enters `env`, so a write lifted past it carries its
            // value instead of its name, and stays on the block spine for the
            // transactional remainder to read.
            env.insert(
                binding.name.clone(),
                Subst::discharge_env_in_place(
                    bound_expr.as_ref().duplicate(),
                    env,
                    crate::ccl::Ids::Fresh,
                ),
            );
            let body = partition_spine(*body, root_cells, lifted, env);
            // A binding the remainder does not name is one the lift took the last
            // consumer of. Dropping it is what keeps the remainder's reads the
            // transaction's reads. A type naming it counts: a filter reading a mutable
            // variable puts the read's binder in the type of the collection it
            // filters, and dropping the binding would leave that type naming nothing.
            if !is_free(&binding.name, &body) {
                return body;
            }
            Expr {
                node: TypedExprNode::Let {
                    binding,
                    bound_expr,
                    body: Box::new(body),
                },
                ty,
                user_annotation,
                capabilities,
                own_capabilities,
                node_id,
                site,
            }
        }
        // Unreachable for the same reason as in `splice_txn_body`: this walks a
        // *block's* spine, and a mutable variable cannot be declared inside a block.
        // A top-level mutable variable introduction is not this spine — it is above the
        // block, where `walk_spine` handles it.
        TypedExprNode::MutDecl { .. } => todo!(
            "partition_spine: a mutable variable declared inside a `with begin():` block — \
             lowering cannot produce one yet"
        ),
        node => Expr {
            node,
            ty,
            user_annotation,
            capabilities,
            own_capabilities,
            node_id,
            site,
        },
    }
}

/// Prepend a list of effect expressions (lifted induction `MutWrite`s) onto a
/// spine as `ExprStmt` statements, preserving their original order.
fn prepend_effects(effects: Vec<Expr>, rest: Expr) -> Expr {
    effects
        .into_iter()
        .rev()
        .fold(rest, |rest, effect| Expr::expr_stmt(effect, rest))
}

/// Reject an **induction-only transaction**: a `with begin():` block that writes
/// an induction accumulator (`Mut(…)`, non-`Txn`) but no root cell.
///
/// Such a transaction provides no atomicity — its only effect is an induction write
/// that would be lifted onto the enclosing loop anyway (see [`partition_txn_by_domain`]),
/// so the `with begin():` is either a misuse (the user believes the mutable variable is
/// transactional) or dead syntax. An induction write is legal inside a transaction
/// *only alongside* a mutable variable write (the mixed loop), where it rides its own
/// domain. Mutability is a type, so this cannot be caught at lowering; it is
/// caught here, on the inlined, typed tree.
pub fn check_no_induction_only_transactions(
    expr: &Expr,
    root_cells: &HashSet<Name>,
) -> Result<(), Located<String>> {
    if let TypedExprNode::Begin { body, .. } = &expr.node
        && !writes_any(body, root_cells)
        && let Some(name) = first_non_txn_write(body, root_cells)
    {
        // `name` is any non-transactional `MutWrite` target — an induction
        // accumulator, or a plain non-`Mut` binding (itself a type error caught
        // by the later `MutWrite`-target check). Either way the transaction commits no
        // mutable variable, so keep the message neutral on which it is.
        return Err(Located::new(
            format!(
                "`{name}` is written inside a `with begin():` block whose transaction commits no \
             root cell, so the transaction provides no atomicity. If `{name}` is an induction \
             accumulator, move its write outside the block; if it should be a transactional \
             cell, declare it `Cell(V)` and write it alongside a cell in the block"
            ),
            expr.node_id(),
        ));
    }
    let mut result = Ok(());
    expr.walk_children(|c| {
        if result.is_ok() {
            result = check_no_induction_only_transactions(c, root_cells);
        }
    });
    result
}

/// Reject a **guarded** induction write inside a `with begin():` block —
/// `mutable variable := …; if p: cnt += 1`, where `cnt` is an induction accumulator, not a
/// root cell.
///
/// [`partition_spine`] lifts only *top-level spine* induction writes out onto the
/// enclosing loop; a write nested inside a statement-`Case` (an `if`) stays in the
/// block. There, its target is outside [`WriterWalk`]'s `allowed_writes`, which holds
/// only the root cells, so its value would be folded into the env and
/// **silently dropped** from the decision record — the worst failure for a DB
/// substrate, and one a `debug_assert` alone would let through in release. Catch
/// it here as a user-facing error before the phase runs.
pub fn check_no_guarded_induction_write_in_txn(
    expr: &Expr,
    root_cells: &HashSet<Name>,
) -> Result<(), Located<String>> {
    if let TypedExprNode::Begin { body, .. } = &expr.node
        && let Some(name) = guarded_non_txn_write(body, root_cells, false)
    {
        return Err(Located::new(
            format!(
                "`{name}` is written under an `if` or a `match` arm inside a `with begin():` \
             block. A branch-guarded induction write inside a transaction is not supported \
             — move the write outside the block, or (if it should be shared across the \
             transaction) declare it `Cell(V)` and write it directly, not under a branch"
            ),
            expr.node_id(),
        ));
    }
    let mut result = Ok(());
    expr.walk_children(|c| {
        if result.is_ok() {
            result = check_no_guarded_induction_write_in_txn(c, root_cells);
        }
    });
    result
}

/// Reject an induction write whose value reads past a write — a `with begin():`
/// block that binds a value reading a mutable variable, writes that variable, and
/// then writes an induction accumulator from the binding.
///
/// [`partition_spine`] lifts an induction write onto the enclosing loop and
/// discharges the block's `let` definientia into it, so the write leaves holding
/// the values it reads rather than binders it is moving away from. A read inlined
/// that way is evaluated at the lift destination, past every write the transaction makes
/// between the binding and the write carrying it, and reports the crossed write's
/// value rather than the one the binding took. `inline.rs`'s
/// `reads_a_variable_written_in` refuses the same move over the same hazard.
/// Refusing is not available here: the lift is what puts the write outside the
/// block, where a block-spine binder is out of scope.
///
/// Two shapes cross no write and are admitted. A read in the lifted write's own
/// value (`cnt := cnt + 1`) stands where the write stands, and the lift preserves
/// the relative order of the writes it moves. A binding made after the write it
/// reads is already on the far side of it.
pub fn check_no_induction_write_reading_past_a_write(
    expr: &Expr,
    root_cells: &HashSet<Name>,
) -> Result<(), Located<String>> {
    if let TypedExprNode::Begin { body, .. } = &expr.node
        && let Some(var) = induction_write_reading_past_a_write(body, root_cells)
    {
        return Err(Located::new(
            format!(
                "an induction write inside a `with begin():` block reads a value bound before \
                 `{var}` was written in the same block, and that value reads `{var}`. The \
                 induction write is lifted out of the block, so the read would report \
                 `{var}`'s value after the write rather than before it. Move the write to \
                 `{var}` outside the block, or bind the value after it"
            ),
            expr.node_id(),
        ));
    }
    let mut result = Ok(());
    expr.walk_children(|c| {
        if result.is_ok() {
            result = check_no_induction_write_reading_past_a_write(c, root_cells);
        }
    });
    result
}

/// The mutable variable a lifted induction write's value reads past, found by
/// walking the block spine [`partition_spine`] walks and carrying the same `let`
/// bindings.
///
/// A write to a mutable variable invalidates every binding already made whose
/// definiens reads it, and a binding whose definiens reads an invalidated binding
/// is invalidated too: discharge inlines the invalidated read into the new
/// definiens. An induction write reading an invalidated binding is the rejected
/// shape.
fn induction_write_reading_past_a_write(block: &Expr, root_cells: &HashSet<Name>) -> Option<Name> {
    // Binder ⟼ the names its discharged definiens reads, so a write's target can be
    // matched against every binding it invalidates.
    let mut reads: HashMap<Name, HashSet<Name>> = HashMap::new();
    // Binder ⟼ the mutable variable written since it was bound that it reads.
    let mut invalidated: HashMap<Name, Name> = HashMap::new();
    let mut spine = block;
    loop {
        match &spine.node {
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                let mut discharged = HashSet::new();
                let mut inherited = None;
                for n in free_names_in_value(bound_expr) {
                    match reads.get(&n) {
                        Some(r) => discharged.extend(r.iter().cloned()),
                        None => {
                            discharged.insert(n.clone());
                        }
                    }
                    inherited = inherited.or_else(|| invalidated.get(&n).cloned());
                }
                reads.insert(binding.name.clone(), discharged);
                if let Some(var) = inherited {
                    invalidated.insert(binding.name.clone(), var);
                }
                spine = body;
            }
            TypedExprNode::ExprStmt { expr: effect, body } => {
                if let TypedExprNode::MutWrite { place, value } = &effect.node
                    && !root_cells.contains(place.binding_name())
                {
                    let mut free = free_names_in_value(value);
                    for key in place.indices() {
                        free.extend(free_names_in_value(key));
                    }
                    if let Some(var) = free.iter().find_map(|n| invalidated.get(n)) {
                        return Some(var.clone());
                    }
                }
                // Both kinds of write invalidate: a lifted one moves out from under the
                // bindings made before it, and a transactional one takes its variable to
                // a value only the transaction sees.
                let mut targets = HashSet::new();
                collect_write_targets(effect, &mut targets);
                let crossed: Vec<(Name, Name)> = reads
                    .iter()
                    .filter(|(binder, _)| !invalidated.contains_key(*binder))
                    .filter_map(|(binder, r)| {
                        let target = targets.iter().find(|t| r.contains(*t))?;
                        Some((binder.clone(), target.clone()))
                    })
                    .collect();
                invalidated.extend(crossed);
                spine = body;
            }
            _ => return None,
        }
    }
}

/// Every mutable variable `expr` writes, a write under a guard included.
fn collect_write_targets(expr: &Expr, out: &mut HashSet<Name>) {
    if let TypedExprNode::MutWrite {
        place: Place {
            root: PlaceRoot::Binding(name),
            ..
        },
        ..
    } = &expr.node
    {
        out.insert(name.clone());
    }
    expr.walk_children(|c| collect_write_targets(c, out));
}

/// Enforce that `await_final` **consumes** its mutable variable: no mention of a mutable variable
/// may follow its own `await_final`.
///
/// `await_final(x)` declares `x`'s commit history complete, which is what makes "final"
/// name a fixed value: it closes the writer set (the CHL spec,
/// [`await_final`](../../../docs/chl-spec.md#86-await_final)). A later mention
/// uses something already used up — a write would extend a history the program reduced,
/// a read would sample a store nothing can still drive, and a second `await_final(x)` is
/// such a mention too.
///
/// One occurrence check covers every route, because a mention is always a `Var` or a
/// `MutWrite` target:
///
/// - A **write** inside a later block is a `MutWrite` targeting `x`; a **read** inside one
///   is a bare `Var(x)` in the writer body. Outside a transaction both are already refused
///   by inference, since no block supplies the `Transaction` they require.
/// - A **borrowed argument** is the one mention lowering lets through — a
///   `Mut`-typed argument is a bare `Var` by rule, so `lower_call_arg` bypasses the
///   gate — and `inline` beta-reduces it into the callee body, where it becomes one of
///   the two above.
///
/// Two edges of the rule:
///
/// - A callee that *ignores* its mutable variable parameter is accepted against the
///   letter of the spec, because beta-reduction erases the mention: `ignore(x, …)` after
///   `await_final(x)` leaves nothing to find. It denotes no read, write, or operator, so
///   it is inert rather than unsound.
/// - The awaited set is not scoped to a conditional arm, so an await in one arm rejects a
///   mention in the sibling arm, and awaits in two arms read as awaiting twice. Both are
///   conservative: an await under a guard does not close the writer set the way an
///   unconditional one does.
///
/// A block after an await is accepted here. One whose transactions commit only mutable
/// variables of another store is unordered against this one. One that reaches back into the
/// awaited mutable variable's own store is what [`check_store_acyclicity`] rejects, and only
/// through a store-mate, since this rule already forbids naming the awaited mutable variable
/// itself.
///
/// **Why post-inline and not at lowering.** A callee's mention only becomes a read or a
/// write once inlined. It also needs source order, which the
/// continuation spine here supplies ([`Expr::walk_children`] visits `bound_expr` before `body`
/// for every spine node) and lowering's right-to-left statement chain is not.
pub fn check_await_final_linearity(expr: &Expr) -> Result<(), Located<String>> {
    /// A mention of `var` at `at`, after its await.
    fn used_up(var: &Name, at: &Expr) -> Located<String> {
        Located::new(
            format!(
                "`{var}` is unreferenceable after `await_final({var})`: the await consumes \
                 the mutable variable, declaring its commit history complete",
                var = var.base()
            ),
            at.node_id(),
        )
    }
    fn go(e: &Expr, awaited: &mut HashSet<Name>) -> Result<(), Located<String>> {
        match &e.node {
            TypedExprNode::Var(var) if awaited.contains(var) => return Err(used_up(var, e)),
            TypedExprNode::Borrow(Place {
                root: PlaceRoot::Binding(name),
                ..
            })
            | TypedExprNode::MutWrite {
                place:
                    Place {
                        root: PlaceRoot::Binding(name),
                        ..
                    },
                ..
            } if awaited.contains(name) => {
                return Err(used_up(name, e));
            }
            // The await itself. Its operand is a place, not a read, so the `Var` is
            // not descended into — otherwise the await would report itself.
            TypedExprNode::Apply { argument, function }
                if matches!(&function.node, TypedExprNode::Builtin(Builtin::AwaitFinal)) =>
            {
                let TypedExprNode::Var(var) = &argument.node else {
                    return Err(Located::new(
                        "await_final's operand must be a bare mutable variable reference"
                            .to_string(),
                        argument.node_id(),
                    ));
                };
                if !awaited.insert(var.clone()) {
                    return Err(used_up(var, e));
                }
                return Ok(());
            }
            _ => {}
        }
        let mut result = Ok(());
        e.walk_children(|c| {
            if result.is_ok() {
                result = go(c, awaited);
            }
        });
        result
    }
    go(expr, &mut HashSet::new())
}

/// Reject an `await_final` a commit store's **own** bindings depend on — a cycle.
///
/// `await_final(k)` reduces `k`'s store to completion, so nothing that store needs may
/// depend on it. Three positions do, each of them read by the store's own letrec
/// bindings:
///
/// - a **writer's iteration source** — the writer's extent would depend on the completion of
///   a store that cannot complete until that writer has drained;
/// - a **writer's decision body** — the same cycle through the value rather than the
///   extent. Always by *taint*, since lowering rejects an `await_final` written inside a
///   block outright;
/// - a **mutable variable key's seed** — the store's tick-0 value would await the
///   completion of the store it is a key of.
///
/// Every reachable instance reaches the store through a **store-mate** of the awaited
/// key, never through the key itself: [`check_await_final_linearity`] already rejects a
/// later write or read of `k`, so a block after the await whose transactions commit into `k`'s
/// store gets there by writing some other key that the block relates to `k`. `f =
/// await_final(a)` followed by `with begin(): b := b + f`, where an earlier block writes both
/// `a` and `b`, is the shape — one per position, in
/// `writer_body_depending_on_its_own_store_s_await_rejected` and its two siblings.
///
/// The rule is per store. An await of a key in another store is an ordinary
/// dependency between two recurrences — a one-way edge between two letrecs, which
/// [`check_letrec_causal`](crate::ccl::letrec::check_letrec_causal) permits since it
/// forbids only cycles. That is what makes **phase separation** compile; the CHL spec,
/// [`await_final`](../../../docs/chl-spec.md#86-await_final), gives the program.
/// Everything outside a store's own bindings is likewise fine: a block may follow an
/// await, an await may be bound and used (`f = await_final(pool)`), and an **induction**
/// accumulator may be seeded from one (`x := await_final(pool)`) — a different
/// recurrence, so no cycle to have.
///
/// **How the taint is computed.** A pre-order walk of the stripped continuation in source
/// order marks each name with the *keys* whose awaits it depends on, directly or through
/// an already-marked name. "Name" rather than "binder": an induction accumulator written
/// inside a loop picks up the taint of that write, so a dependency laundered through the
/// loop body is caught alongside one written into the seed. (Only induction writes reach
/// here — a mutable variable write lives in a block, which is stripped into a site.)
/// Source order is what makes one pass enough: a name is marked before any statement that
/// could read it is visited. Writer sites are checked against the finished set rather than
/// in place, since they no longer sit on the spine; that over-approximates only in the
/// safe direction, because linearity puts every mention of an awaited mutable variable
/// *above* its await.
fn check_store_acyclicity(
    stripped: &Expr,
    sites: &[RawSite],
    key_init: &HashMap<Name, MutVarDecl>,
    groups: &[Vec<Name>],
) -> Result<(), Located<String>> {
    /// Every awaited key `e` depends on, directly or through a marked binder.
    ///
    /// The marked names are found by looking up `e`'s free names, not by testing each
    /// marked name against `e`: both are one walk of `e`, but the lookup direction keeps
    /// the cost independent of how many names are already marked. `mark` calls this once
    /// per binding *value* — the spine continues through the body — so the whole check
    /// stays linear in the tree. The result is sorted, so the `HashSet` iteration order
    /// does not reach the caller's error message.
    fn awaited_in(e: &Expr, marked: &HashMap<Name, Vec<Name>>) -> Vec<Name> {
        fn direct(e: &Expr, out: &mut Vec<Name>) {
            if let TypedExprNode::Apply { argument, function } = &e.node
                && matches!(&function.node, TypedExprNode::Builtin(Builtin::AwaitFinal))
                && let TypedExprNode::Var(var) = &argument.node
            {
                out.push(var.clone());
            }
            e.walk_children(|c| direct(c, out));
        }
        let mut out = Vec::new();
        direct(e, &mut out);
        for n in free_names_in_value(e) {
            if let Some(keys) = marked.get(&n) {
                out.extend(keys.iter().cloned());
            }
        }
        out.sort();
        out.dedup();
        out
    }
    fn mark(e: &Expr, marked: &mut HashMap<Name, Vec<Name>>) {
        // Every way a name acquires a value, not just the ones that introduce it: an
        // induction accumulator written in a loop (`acc := acc + f`) carries the taint of
        // whatever that write reads, so a store dependency laundered through the loop is
        // the same cycle as one written into the accumulator's seed. A write *adds* to
        // the name's taint rather than replacing it — the accumulator's value after the
        // loop depends on its seed and on every write.
        let bound = match &e.node {
            TypedExprNode::Let {
                binding,
                bound_expr,
                ..
            } => Some((&binding.name, &**bound_expr)),
            TypedExprNode::MutDecl { binding, init, .. } => Some((&binding.name, &**init)),
            TypedExprNode::MutWrite {
                place:
                    Place {
                        root: PlaceRoot::Binding(name),
                        ..
                    },
                value,
                ..
            } => Some((name, &**value)),
            _ => None,
        };
        if let Some((name, value)) = bound {
            let keys = awaited_in(value, marked);
            if !keys.is_empty() {
                let entry = marked.entry(name.clone()).or_default();
                entry.extend(keys);
                entry.sort();
                entry.dedup();
            }
        }
        e.walk_children(|c| mark(c, marked));
    }
    let mut marked: HashMap<Name, Vec<Name>> = HashMap::new();
    mark(stripped, &mut marked);
    if marked.is_empty() {
        return Ok(());
    }

    let store_of = |k: &Name| groups.iter().position(|g| g.contains(k));
    // An await of `awaited` is a cycle for a binding of the store `store` belongs to.
    let clash = |awaited: &[Name], store: Option<usize>| -> Option<Name> {
        let store = store?;
        awaited.iter().find(|k| store_of(k) == Some(store)).cloned()
    };

    // Seeds before sites: a site reading a mutable variable whose *seed* awaits is
    // derivatively in the cycle too, and the seed is the root cause — reporting the site
    // instead would point at the statement that merely inherits the problem.
    // In key order — `groups` is built in `key_names` order — rather than `key_init`'s
    // hash order, so a program with two clashing seeds names the same one every run.
    for k in groups.iter().flatten() {
        if let Some(j) = clash(&awaited_in(&key_init[k].init, &marked), store_of(k)) {
            return Err(Located::new(
                format!(
                    "the seed of root cell `{}` depends on `await_final({})`, and the \
                 two share a commit store — `{}`'s value at commit tick 0 would await that \
                 store's own completion. (An induction accumulator may be seeded from an await: \
                 it is a different recurrence. Two root cells land in one store \
                 only when some transaction mentions them together.)",
                    storage_root(k).base(),
                    storage_root(&j).base(),
                    storage_root(k).base()
                ),
                key_init[k].decl,
            ));
        }
    }
    for s in sites {
        let store = s
            .write_keys
            .first()
            .or_else(|| s.read_keys.first())
            .and_then(store_of);
        for (what, e) in [("iteration source", &s.source), ("body", &s.block)] {
            if let Some(k) = clash(&awaited_in(e, &marked), store) {
                return Err(Located::new(
                    format!(
                        "a `with begin():` block's {what} depends on `await_final({0})`, and the \
                     block's transactions commit into `{0}`'s own store — one store is one \
                     recurrence, so a value read out of it cannot feed a writer back into it. \
                     (Two root cells land in one store only when some transaction mentions them \
                     together, reads included.)",
                        storage_root(&k).base()
                    ),
                    s.parent,
                ));
            }
        }
    }
    Ok(())
}

/// Resolve `await_final(x)` for a mutable variable **no writer site writes**: replace it
/// with `x`'s seed, read off `x`'s own `MutDecl`.
///
/// Such a mutable variable's write history is statically empty, so its final value is its
/// seed and no runtime completion has to be waited on. Two shapes reach here. One no site
/// mentions at all is not a footprint key and gets no history binding. One a transaction only
/// *reads* is a footprint key — `{reads ∪ writes}` is one store, which is why the `limit` a
/// guard consults sits beside the `total` it guards — and its history binding simply goes
/// unread by the await. The `MutDecl` itself is left in place either way, and `mut_elim`
/// turns it into an ordinary `let` as it does any other.
fn resolve_writer_free_awaits(e: &mut Expr, written_keys: &[Name]) {
    let mut awaited: Vec<Name> = Vec::new();
    fn collect(e: &Expr, written_keys: &[Name], out: &mut Vec<Name>) {
        if let TypedExprNode::Apply { argument, function } = &e.node
            && matches!(&function.node, TypedExprNode::Builtin(Builtin::AwaitFinal))
            && let TypedExprNode::Var(var) = &argument.node
            && !written_keys.contains(var)
            && !out.contains(var)
        {
            out.push(var.clone());
        }
        e.walk_children(|c| collect(c, written_keys, out));
    }
    collect(e, written_keys, &mut awaited);
    if awaited.is_empty() {
        return;
    }
    let mut seeds: HashMap<Name, MutVarDecl> = HashMap::new();
    collect_key_inits(e, &awaited, &mut seeds);
    fn rewrite(e: &mut Expr, seeds: &HashMap<Name, MutVarDecl>) {
        if let TypedExprNode::Apply { argument, function } = &e.node
            && matches!(&function.node, TypedExprNode::Builtin(Builtin::AwaitFinal))
            && let TypedExprNode::Var(var) = &argument.node
            && let Some(seed) = seeds.get(var)
        {
            // The marker node is what the seed stands in for, and it is user-written
            // (`await_final(x)` is source text), so the recording names it. The key's
            // `MutDecl` stays on the spine here — this is the writer-free case — so
            // the seed's original is still live and the copy must freshen.
            let _g = provenance::enter(
                e.node_id(),
                "transact.await_final_seed",
                provenance::Nature::Expansion,
            );
            *e = seed.init.duplicate();
            return;
        }
        e.walk_children_mut(|c| rewrite(c, seeds));
    }
    rewrite(e, &seeds);
}

/// Whether `e` contains an [`Builtin::AwaitFinal`] application anywhere.
fn contains_await_final(e: &Expr) -> bool {
    (matches!(&e.node, TypedExprNode::Apply { function, .. }
        if matches!(&function.node, TypedExprNode::Builtin(Builtin::AwaitFinal))))
        || e.any_child(contains_await_final)
}

/// The first non-txn `MutWrite` target that appears **inside a statement-`Case`**
/// (an `if` or `match` arm) within `block` — a guarded induction write. `in_case`
/// marks whether the walk is currently under such an arm; a guard is
/// spine-evaluated, so only arm *bodies* set it.
fn guarded_non_txn_write(block: &Expr, root_cells: &HashSet<Name>, in_case: bool) -> Option<Name> {
    match &block.node {
        TypedExprNode::MutWrite {
            place:
                Place {
                    root: PlaceRoot::Binding(name),
                    ..
                },
            ..
        } if in_case && !root_cells.contains(name) => {
            return Some(name.clone());
        }
        // Both `Case` forms: an `if` arm and a `match` arm are equally
        // conditional, and this walk runs before the tag-to-guard rewrite, so it
        // has to recognize the tag form as it stands.
        TypedExprNode::Case { branches, .. } => {
            for b in branches {
                if let Some(n) = guarded_non_txn_write(&b.body, root_cells, true) {
                    return Some(n);
                }
            }
            return None;
        }
        _ => {}
    }
    let mut found = None;
    block.walk_children(|c| {
        if found.is_none() {
            found = guarded_non_txn_write(c, root_cells, in_case);
        }
    });
    found
}

/// The first `MutWrite` target in a block that is *not* a root cell,
/// in first-occurrence order — the induction accumulator to name in the error above.
fn first_non_txn_write(block: &Expr, root_cells: &HashSet<Name>) -> Option<Name> {
    if let TypedExprNode::MutWrite {
        place: Place {
            root: PlaceRoot::Binding(name),
            ..
        },
        ..
    } = &block.node
        && !root_cells.contains(name)
    {
        return Some(name.clone());
    }
    let mut found = None;
    block.walk_children(|c| {
        if found.is_none() {
            found = first_non_txn_write(c, root_cells);
        }
    });
    found
}

/// Each root cell's commit domain, its history's: `Txn` for a cell of the default realm and
/// `Txn(R)` for one of realm `R` (`src/ccl/design/mutability.md`, "Named realms").
#[derive(Default)]
struct CellDomains(HashMap<Name, Type>);

impl CellDomains {
    /// The domains of the `root_cells` that `expr` declares.
    fn of(expr: &Expr, root_cells: &HashSet<Name>) -> Self {
        fn go(e: &Expr, root_cells: &HashSet<Name>, out: &mut HashMap<Name, Type>) {
            if let TypedExprNode::MutDecl { binding, .. } = &e.node
                && root_cells.contains(&binding.name)
            {
                let (domain, ..) = binding
                    .ty
                    .history_parts()
                    .expect("a root cell has a history");
                out.insert(binding.name.clone(), domain.clone());
            }
            e.walk_children(|c| go(c, root_cells, out));
        }
        let mut out = HashMap::new();
        go(expr, root_cells, &mut out);
        Self(out)
    }

    /// The root cells a block committing in `domain` can reach: those of its own realm. Every
    /// read, write or loan of a cell requires the `Transaction(R)` of the cell's realm `R`, and a
    /// block discharges only its own realm's. So a top in a block's footprint, such as a call's
    /// declared `WriteCell(*)`, reaches no other realm's cell, though it names every cell.
    fn reachable_from(&self, domain: &Type) -> HashSet<Name> {
        self.0
            .iter()
            .filter(|(_, d)| *d == domain)
            .map(|(name, _)| name.clone())
            .collect()
    }
}

/// Each of `root_cells` in the order `expr` declares them.
fn declaration_order(expr: &Expr, root_cells: &HashSet<Name>) -> Vec<Name> {
    fn go(e: &Expr, root_cells: &HashSet<Name>, out: &mut Vec<Name>) {
        if let TypedExprNode::MutDecl { binding, .. } = &e.node
            && root_cells.contains(&binding.name)
        {
            out.push(binding.name.clone());
        }
        e.walk_children(|c| go(c, root_cells, out));
    }
    let mut out = Vec::new();
    go(expr, root_cells, &mut out);
    out
}

/// Select the storage keys among `root_cells`, the root cells of the block's realm
/// ([`CellDomains::reachable_from`]), overlapping the block's read and write capabilities.
/// A key also needs a snapshot if the lowered block reads its value to reconstruct a
/// projected write. A whole-record reconstruction reads its component keys.
fn txn_keys(
    footprint: &crate::ccl::capabilities::Capabilities,
    block: &Expr,
    root_cells: &HashSet<Name>,
) -> (Vec<Name>, Vec<Name>) {
    use crate::ccl::capabilities::{Capability, Effect, Requirement};
    let set = footprint.set();
    assert!(
        set.params.is_empty(),
        "a block's effects hold a clause variable after specialization, which gives each \
         block its use's effects: {}",
        crate::ccl::capabilities::clauses(&mut Closed::default(), Vec::new(), footprint)
    );
    let mut keys: Vec<&Name> = root_cells.iter().collect();
    keys.sort();
    let read_by_block = free_reads(block);
    let mut reads = Vec::new();
    let mut writes = Vec::new();
    for key in keys {
        let region = product_cells::footprint(key);
        let writes_key = set.may_include(&Capability::Causes(Effect::WriteCell(region.clone())));
        let uses_snapshot =
            (writes_key || key.cell_part().is_some()) && read_by_block.contains(key);
        if uses_snapshot
            || set.may_include(&Capability::Requires(Requirement::read_cell_region(region)))
        {
            reads.push(key.clone());
        }
        if writes_key {
            writes.push(key.clone());
        }
    }
    (reads, writes)
}

/// Whether a `with begin():` block, `block` under the type that states `footprint`, reads or
/// writes one of `root_cells`, the root cells of its realm, which makes it a site of its store, a
/// block that only reads included. A block's transactions read and write what its type states
/// they do ([`txn_keys`]).
fn is_site(
    footprint: &crate::ccl::capabilities::Capabilities,
    block: &Expr,
    root_cells: &HashSet<Name>,
) -> bool {
    let (reads, writes) = txn_keys(footprint, block, root_cells);
    !reads.is_empty() || !writes.is_empty()
}

/// Build one [`WriterSite`] from a stripped site: its decision lambda over the snapshot tuple
/// ([`WriterParam`]), plus its footprint and source. The decision reads mutable variable
/// snapshots and the loop item off the tuple, threads read-your-writes ([`WriterWalk`]), and
/// fires each write and feed on the disjunction of the paths it is reached on.
fn build_writer(
    mut site: RawSite,
    key_init: &HashMap<Name, MutVarDecl>,
    feed_counter: &mut usize,
    acc_views: &HashMap<Name, CrossAcc>,
    declared: &Declared,
) -> (WriterSite, Vec<FeedSite>, Option<BlockValue>) {
    let value_ty = |k: &Name| {
        key_init
            .get(k)
            .map(|d| d.value_ty.clone())
            .expect("transact_phase: footprint key must be a mutable variable key")
    };
    let read_tys: Vec<Type> = site.read_keys.iter().map(value_ty).collect();
    let (_, orig_item_ty) = fun_parts(&site.source.ty);

    // Partition the induction accumulators this site reads:
    //
    //  - **Co-indexed** (`site_accs`) — written by this site's *own* loop, so the
    //    read is request-indexed. Threaded through the writer *source*: it becomes
    //    a `zip` of the loop iter and each accumulator's per-position view, so the
    //    item the body sees is `(loop_item, acc(r), …)` and the commit engine
    //    co-iterates the accumulator streams.
    //  - **Broadcast** (`broadcasts`) — written by a *different*, completed loop,
    //    so the read is that accumulator's final value: bind the body's reference
    //    to the `final_or_default` `final_var` (in scope via `cross.reads`), a
    //    scalar op-conversion broadcasts (via `MapResultToConst`, which waits on
    //    the sibling loop's `ExtractFinal`) into every transaction.
    //
    // Both sorted for a deterministic layout (`acc_views` is a `HashMap`).
    let mut site_accs: Vec<(Name, Expr, Type)> = Vec::new();
    let mut broadcasts: Vec<(Name, Name, Type)> = Vec::new();
    let gate_reads = |n: &Name| site.gate.as_ref().is_some_and(|g| mentions_var(g, n));
    for (n, info) in acc_views {
        if !mentions_var(&site.block, n) && !gate_reads(n) {
            continue;
        }
        if site.enclosing_writes.contains(n) {
            // An accumulator's view holds one value per position of its loop. A site in nested
            // loops reads each accumulator of theirs through a snapshot, as the value of an
            // earlier block ([`Stripped::fed`]).
            assert!(
                site.loops <= 1,
                "transact_phase: a site in nested loops reads accumulator `{n}` directly"
            );
            site_accs.push((n.clone(), info.view.duplicate(), info.value_ty.clone()));
        } else {
            broadcasts.push((n.clone(), info.final_var.clone(), info.value_ty.clone()));
        }
    }
    site_accs.sort_by(|a, b| a.0.cmp(&b.0));
    broadcasts.sort_by(|a, b| a.0.cmp(&b.0));

    // A block that reads the loop's position takes it from the item too, in the slot after the
    // accumulators.
    let reads_position = mentions_var(&site.block, &site.position);
    let (mut source, item_ty) = if site_accs.is_empty() && !reads_position {
        (site.source.duplicate(), orig_item_ty.clone())
    } else {
        build_zip_source(&site.source, &orig_item_ty, &site_accs, reads_position)
    };
    // A condition on the loop's accumulators gates the source now that its item carries them
    // ([`RawSite::gate`]): the loop's item from the first slot, each accumulator from its own.
    if let Some(gate) = &site.gate {
        let _g = provenance::enter(
            site.parent,
            "transact.accumulator_gate",
            provenance::Nature::Expansion,
        );
        assert!(
            !site_accs.is_empty(),
            "a site's gate reads an accumulator of its own loop, which its source carries"
        );
        let item = binding(Name::fresh("__gated"), item_ty.clone());
        let at = tvar(&item.name, item_ty.clone());
        let bool_ty = Type::Base(BaseType::Bool);
        let mut condition = gate.duplicate();
        for (i, (acc, _, vty)) in site_accs.iter().enumerate().rev() {
            let value = proj_item(&at, &item_ty, i + 1, vty);
            condition = Expr::let_in(binding(acc.clone(), vty.clone()), value, condition)
                .with_ty(bool_ty.clone());
        }
        let own = proj_item(&at, &item_ty, 0, &orig_item_ty);
        condition = Expr::let_in(site.target.duplicate(), own, condition).with_ty(bool_ty);
        source = gated_source(source, &site.position, &item, condition);
    }

    // Seed the read-your-writes environment: each read key at its snapshot slot, the
    // loop item at the trailing one.
    let param = WriterParam::new(Name::fresh("__txp"), read_tys, item_ty.clone());
    let mut env: HashMap<Name, Expr> = HashMap::new();
    for (i, rk) in site.read_keys.iter().enumerate() {
        env.insert(rk.clone(), param.snapshot(i));
    }
    let item = param.item();
    if site_accs.is_empty() && !reads_position {
        env.insert(site.target.name.clone(), item);
    } else {
        // The item is `(loop_item, acc(r), …)`: the loop var reads slot 0, each
        // threaded accumulator its own slot.
        env.insert(
            site.target.name.clone(),
            proj_item(&item, &item_ty, 0, &orig_item_ty),
        );
        for (i, (acc, _, vty)) in site_accs.iter().enumerate() {
            env.insert(acc.clone(), proj_item(&item, &item_ty, i + 1, vty));
        }
        if reads_position {
            let domain = site
                .source
                .ty
                .domain()
                .expect("transact_phase: writer source must have function type");
            let slot = site_accs.len() + 1;
            env.insert(
                site.position.clone(),
                proj_item(&item, &item_ty, slot, &domain),
            );
        }
    }
    // A cross-domain (different-loop) accumulator read is its completed final
    // value, the same scalar for every transaction: bind it to `final_var` (in
    // scope in the writer body via `cross.reads`). Independent of the source zip,
    // so it applies whether or not there are co-indexed accumulators.
    for (acc, final_var, vty) in &broadcasts {
        env.insert(acc.clone(), tvar(final_var, vty.clone()));
    }

    // Each write and feed records the control-flow path it is reached on; the
    // transaction commits on their disjunction. A spine write's path is `true`, so a
    // write beside a guard commits unconditionally (the guard scopes only its own arm's
    // writes) — the path-scoped deny semantics.
    //
    // The legal `MutWrite` targets inside this block: exactly the site's write
    // keys (root cells `txn_keys` gave the sites), the only
    // ones the decision's write set holds.
    let allowed_writes: HashSet<Name> = site.write_keys.iter().cloned().collect();
    let writes = site
        .write_keys
        .iter()
        .map(|wk| (wk.clone(), value_ty(wk)))
        .collect();
    let mut walk = WriterWalk::new(env, feed_counter, Some(&allowed_writes), writes, declared);
    let mut kept = Vec::new();
    let entry_accesses = entry_accesses::plan(
        &site.footprint.set(),
        &site.additional_accesses.set(),
        &mut site.block,
        &site.read_keys,
        &site.write_keys,
        value_ty,
    );
    crate::ccl::mut_elim::rewrite_projected_writes(&mut site.block, &|name| Some(value_ty(name)));
    walk.walk(site.block, &mut kept);
    if let Some(value) = &site.value
        && let Some(tag) = &value.commits_on
    {
        walk.commit_only_on(&value.defer, tag, &mut kept);
    }

    // The decision record `{writes, __to_<defer>*}`, keyed by the variables written: each
    // write and each feed inside the transaction is `` `fired `` on the positions its own path
    // admits.
    let (body, feeds) = walk.body(kept, param, entry_accesses);

    (
        WriterSite {
            ordered: !site.enclosing_writes.is_empty(),
            read_keys: site.read_keys,
            write_keys: site.write_keys,
            source,
            body,
            // Recognition finds which of the store's own taps the source reads.
            fed_back: Vec::new(),
        },
        feeds,
        site.value,
    )
}

/// Whether `name` occurs as a `Var` anywhere in `expr`.
fn mentions_var(expr: &Expr, name: &Name) -> bool {
    if let TypedExprNode::Var(n) = &expr.node
        && n == name
    {
        return true;
    }
    expr.any_child(|c| mentions_var(c, name))
}

/// `item ▷ .i : elt_ty` — project a slot off the writer item tuple. The projection of a
/// dependent tuple's slot reads the slots before it ([`Type::projection_type`]).
fn proj_item(item: &Expr, item_ty: &Type, i: usize, elt_ty: &Type) -> Expr {
    let mut proj = Expr::proj_index(i);
    proj.ty = match item_ty.peel_refinements() {
        Type::DepTuple(_) => item_ty
            .projection_type(i)
            .expect("a dependent tuple has the slot projected"),
        _ => Type::fun(item_ty.clone(), elt_ty.clone()),
    };
    let mut app = Expr::apply(item.duplicate(), proj);
    app.ty = elt_ty.clone();
    app
}

/// The writer source extended to carry each cross-read accumulator at its request
/// position, and the position itself where `position` holds:
/// `λ x → (source(x), acc-view(x), …, x) : dom ⇒ (item, v0, …, dom)`.
/// `lambda_elim` point-frees it to a `zip`; recognition lifts it verbatim as the
/// writer source, and op-conversion (`build_commit_store`) destructures the `zip`
/// to co-iterate the accumulator streams alongside the loop source.
fn build_zip_source(
    source: &Expr,
    item_ty: &Type,
    accs: &[(Name, Expr, Type)],
    position: bool,
) -> (Expr, Type) {
    let (dom, _) = fun_parts(&source.ty);
    let mut elt_tys = vec![item_ty.clone()];
    elt_tys.extend(accs.iter().map(|(_, _, t)| t.clone()));
    if position {
        elt_tys.push(dom.clone());
    }
    let new_item_ty = Type::Tuple(elt_tys);

    let x = Name::fresh("__zx");
    let mut elts = vec![apply_ty(
        tvar(&x, dom.clone()),
        source.duplicate(),
        item_ty.clone(),
    )];
    for (_, view, vty) in accs {
        elts.push(apply_ty(
            tvar(&x, dom.clone()),
            view.duplicate(),
            vty.clone(),
        ));
    }
    if position {
        elts.push(tvar(&x, dom.clone()));
    }
    let mut tup = Expr::tuple(elts);
    tup.ty = new_item_ty.clone();
    let mut lam = Expr::lambda(x, Occurrence::mint(), dom.clone(), tup);
    // The extended source is the source: a collection, at whatever kind `source`
    // states. `Expr::lambda` stamps `Compute`, and the writer source is the one slot
    // planning asserts is swept.
    lam.ty = Type::fun_like(&source.ty.read_view(), dom, new_item_ty.clone());
    (lam, new_item_ty)
}

/// A mutable variable key's `let` declaration, as the phase folds it away.
struct MutVarDecl {
    domain: Type,
    /// The `let` node that declared the key. [`walk_spine`] **drops** it —
    /// the key's history binding is what stands in its place — so it is the
    /// parent for everything built for this key.
    decl: NodeId,
    /// The declaration's binding occurrence, which each binder standing for the key
    /// copies: its history binding.
    occurrence: NodeId,
    /// The tick-0 initial value, which carries the key's value type (its `.ty`).
    /// It reaches the output **once**, as the `get_prev_txn` default: the
    /// terminal read carries no seed operand because tick 0 of the store is its keys'
    /// seeds. [`final_key`] borrows its value type rather than placing it.
    init: Expr,
    /// The type of one committed value, read off the binder by [`mut_var_value_ty`] —
    /// so refinements above the `Mut` are peeled and the value type's own are kept.
    ///
    /// Off the **binder**, not off the seed. A seed is one contribution to the value
    /// type and the binder carries the join over the seed and every write, so the two
    /// differ wherever a write widens the seed — a keyed mutable variable seeded with two keys
    /// and written at a third is the case where reading the seed rejects the program
    /// (`src/ccl/expr.rs`, [`TypedExprNode::MutDecl`]).
    value_ty: Type,
    /// Where the key is declared, which names its store (`src/ccl/design/sites.md`,
    /// "Stores").
    site: Option<Rc<crate::ccl::site::Site>>,
}

/// Locate each mutable variable key's `let` binding and record it (keeping the outermost
/// when a key is bound more than once).
fn collect_key_inits(expr: &Expr, keys: &[Name], out: &mut HashMap<Name, MutVarDecl>) {
    if let TypedExprNode::MutDecl { binding, init, .. } = &expr.node
        && keys.contains(&binding.name)
        && !out.contains_key(&binding.name)
    {
        // Stash the key's init so a later stage can place it: `walk_spine`
        // drops this whole `MutDecl` for a mutable variable key, so the original
        // is gone by then. The copy freshens and is **recorded** against the
        // `MutDecl` it is taken from — the same node the stash already carries as
        // `decl`, and the one the key's later scaffolding is attributed to.
        //
        // Preserving instead would also be sound (only one of the two is ever
        // live), but it saved 20 ids over the whole pipeline suite — subtrees of
        // 1 to 3 nodes — which does not pay for an opt-out.
        let _g = provenance::enter(
            expr.node_id(),
            "transact.key_init_stash",
            provenance::Nature::Machinery,
        );
        out.insert(
            binding.name.clone(),
            MutVarDecl {
                domain: binding
                    .ty
                    .history_parts()
                    .expect("a transactional key has a history")
                    .0
                    .clone(),
                decl: expr.node_id(),
                occurrence: binding.occurrence.id(),
                init: (**init).duplicate(),
                value_ty: mut_var_value_ty(&binding.ty),
                site: binding.site.clone(),
            },
        );
    }
    expr.walk_children(|c| collect_key_inits(c, keys, out));
}

/// `arg ▷ func : ty`.
fn apply_ty(arg: Expr, func: Expr, ty: Type) -> Expr {
    let mut e = Expr::apply(arg, func);
    e.ty = ty;
    e
}

/// A `Builtin(b)` node stamped with its recorded type. The transaction
/// oracle/guard builtins ([`Builtin::BeginTxn`] / [`Builtin::GetPrevTxn`]) are
/// minted here, **post-inference**, so their type is not inferred: the CHECK-mode
/// `typecheck` between this phase and channelize trusts the recorded type set here,
/// and `recognize` consumes them before op-conversion. `BeginTxn` has no
/// inference scheme at all; `GetPrevTxn` does carry one (its guard-accessor
/// scheme, symmetric with the induction `GetPrevSeq`), but the current pipeline
/// never instantiates it — nothing emits `GetPrevTxn` before this phase — so the
/// scheme is groundwork, not a live inference path.
fn builtin_ty(b: Builtin, ty: Type) -> Expr {
    let mut e = Expr::builtin(b);
    e.ty = ty;
    e
}

/// One site's **per-key commit view** — the point-free projection of its
/// commit-record stream to `{time, write}` for one written key:
///
/// `⟨time: commits_j ≫ .time,
///    write: commits_j ≫ .decision ≫ .writes ≫ .k ≫ variant_project(`fired)⟩`
///
/// The `write` leg is **partial**: ``variant_project(`fired)`` keeps the transactions that
/// write `k`, so the `zip`'s inner-join keeps exactly those, and `get_prev_txn` searches the
/// latest write of `k` `≤ t` with no filter (its declared `{time, write}` codomain — see
/// [`crate::ccl::Builtin::GetPrevTxn`]). A multi-writer key's history unions one view per
/// writing site. The views are pointwise reads of the (guarded) commit stream, so the
/// references to `commits_j` stay guarded (`letrec::is_causal_history_slot` accepts a
/// `variant_project` step).
#[allow(clippy::too_many_arguments)]
fn per_key_view(
    commits_j: &Name,
    dom: &Type,
    rec_ty: &Type,
    decision_ty: &Type,
    key: &Label,
    value_ty: &Type,
    view_rec_ty: &Type,
) -> Expr {
    let fproj = |field: Label, from: &Type, to: &Type| {
        let mut p = Expr::proj_field(field);
        p.ty = Type::fun(from.clone(), to.clone());
        p
    };
    // The commit log is a collection: one decision record per position of the site's
    // extent, stored by the engine and read at positions.
    let commits_ty = Type::data_fun(dom.clone(), rec_ty.clone());

    // time leg: commits_j ≫ .time : dom ⇒ Txn.
    // Each leg is the commit log read through a projection, so it is a collection too,
    // and carries the log's kind.
    let txn = rec_ty
        .product_field(&ProjKey::Field(F_TIME))
        .expect("a commit records its time")
        .1;
    let time_view = crate::ccl::ccl_utils::chain_typed(
        vec![
            tvar(commits_j, commits_ty.clone()),
            fproj(F_TIME, rec_ty, txn),
        ],
        Type::fun_like(&commits_ty, dom.clone(), txn.clone()),
    );

    // write leg: commits_j ≫ .decision ≫ .writes ≫ .k ≫ variant_project(`fired).
    let mut steps = vec![
        tvar(commits_j, commits_ty.clone()),
        fproj(F_DECISION, rec_ty, decision_ty),
    ];
    steps.extend(crate::ccl::ccl_utils::write_view_steps(
        decision_ty,
        key,
        value_ty,
    ));
    let write_view = crate::ccl::ccl_utils::chain_typed(
        steps,
        Type::fun_like(&commits_ty, dom.clone(), value_ty.clone()),
    );

    // ⟨time, write⟩ : dom ⇒ {time, write} — the zip inner-joins, so the
    // total `time` leg is narrowed to the committing positions of the `write` leg.
    let views_rec_ty = Type::Record(vec![
        (F_TIME, time_view.ty.clone()),
        (F_WRITE, write_view.ty.clone()),
    ]);
    let mut views = Expr::new(TypedExprNode::Record(RecordEntry::minted([
        (F_TIME, time_view),
        (F_WRITE, write_view),
    ])));
    views.ty = views_rec_ty.clone();
    let tap_ty = Type::fun_like(&commits_ty, dom.clone(), view_rec_ty.clone());
    let mut zip = Expr::builtin(Builtin::Zip);
    zip.ty = Type::fun(views_rec_ty, tap_ty.clone());
    let mut tap = Expr::apply(views, zip);
    tap.ty = tap_ty;
    tap
}

/// A hoisted feed from inside a transaction: the target defer and the tap binding
/// (``𝐼 ⤇ {`fired{𝑉} | `idle}``, its site's commit records keyed by item) whose per-commit
/// values feed it.
/// `recognize` maps a read of `tap` to the history record's tap field.
struct HoistedFeed {
    defer: Name,
    tap: Name,
    /// The raw tap stream's type — `` Txn ⤇ {`fired{𝑉} | `idle} ``, as the decision
    /// carries it.
    tap_ty: Type,
    /// The fed value type `𝑉`, which the channel carries after `` `fired `` is
    /// eliminated.
    value_ty: Type,
    /// The site of the feed the tap carries ([`crate::ccl::site`]).
    fed_at: Option<Rc<crate::ccl::site::Site>>,
}

/// Assemble the transaction `letrec` from the built writers/keys/feeds and
/// splice it in at the outermost key `let`. Emits, in mutual scope:
///
/// - one **history** binding per key — `hist_k : Txn ⇒ V = λ t →
///   get_prev_txn((view, t, init))`, `view` its writing site's commit stream
///   (guarded — the `hist_k ↔ commits_j` cycle crosses `get_prev_txn`) or
///   `hist_k` itself for a read-only key (a self-guarded constant);
/// - one **commit-record** binding per `with begin():` site — `commits_j : 𝐼 ⇒
///   {time, write_targets, decision}`, whose `decision` is the writer body
///   (verbatim) applied to the mutable variable snapshot `(hist_rk(begin(r)) …,
///   source(r))` at the site's commit time, and whose `write_targets` names the
///   write-set keys' histories so recognition recovers the writer's write-set;
/// - one **tap** binding per feed inside a transaction — `commits_j ≫ .decision ≫ .field`,
///   keyed by item.
///
/// The continuation rebinds each key variable's `let x = init` to a
/// `final_or_default(hist_x, init)` read over its history, hoists each
/// feed inside a transaction to `Feed(defer, tap)`, and binds each block's values. `recognize`
/// inverts this straight into the `Transact{keys, writers, domain: Txn}` node.
///
/// The commit-record binding has a `let t = begin(r) in …` body and the fields
/// `F_TIME`, `F_WRITE_TARGETS` and `F_DECISION`.
/// [`plan_loops`](crate::ccl::planning::plan_loops)'s `recover_writer` destructures that
/// shape, so the two change together: the shared `F_*` constants pin the field names, and a
/// mismatch in the body's shape panics in `recover_writer` instead of failing to compile. It
/// recovers the write targets from the fields and factors the normalized decision at its oracle
/// reads and independent source inputs, so the original snapshot tuple need not survive
/// simplification.
fn plan_store(
    key_names: Vec<Name>,
    all_hist: &HashMap<Name, Name>,
    key_init: &HashMap<Name, MutVarDecl>,
    writers: Vec<(NodeId, WriterSite)>,
    site_feeds: Vec<Vec<FeedSite>>,
    site_values: Vec<Option<BlockValue>>,
) -> StorePlan {
    let txn = &key_init[&key_names[0]].domain;
    debug_assert!(
        key_names.iter().all(|key| key_init[key].domain == *txn),
        "a transaction store contains keys of one realm"
    );
    let hist: HashMap<Name, Name> = key_names
        .iter()
        .map(|k| (k.clone(), all_hist[k].clone()))
        .collect();
    // One commit-record binding name per `with begin():` site.
    let commits: Vec<Name> = (0..writers.len())
        .map(|_| Name::fresh("__commits"))
        .collect();
    let value_ty = |k: &Name| {
        key_init
            .get(k)
            .map(|d| d.value_ty.clone())
            .expect("transact_phase: footprint key must be a mutable variable key")
    };

    // --- commit-record + tap bindings, one commit binding per writer site ---
    let mut commit_bindings: Vec<(TypedBinding, Expr)> = Vec::with_capacity(writers.len());
    let mut tap_bindings: Vec<(TypedBinding, Expr)> = Vec::new();
    let mut hoisted: Vec<HoistedFeed> = Vec::new();
    let mut values: Vec<(TypedBinding, Expr)> = Vec::new();
    // Per site: its source domain 𝐼, commit-record type, decision type, and
    // write-key list — the per-key history views read these back.
    let mut site_dom: Vec<Type> = Vec::with_capacity(writers.len());
    let mut commit_rec_ty: Vec<Type> = Vec::with_capacity(writers.len());
    let mut site_decision_ty: Vec<Type> = Vec::with_capacity(writers.len());
    let mut site_write_keys: Vec<Vec<Name>> = Vec::with_capacity(writers.len());
    // The values of each earlier site's block, as its tap read keyed by item: a later site in
    // this store reads them there, inside the group, since the store's continuation, where
    // `values` is bound, is outside it.
    let mut own_values: Vec<(Name, Expr)> = Vec::new();

    for (j, (((parent, w), feeds), value)) in writers
        .into_iter()
        .zip(site_feeds)
        .zip(site_values)
        .enumerate()
    {
        // This site's commit record, its tap bindings, and the snapshot
        // scaffolding around the writer body all belong to the `with begin():`
        // statement they were built for. The writer `body` passes through
        // verbatim and keeps its own ids.
        let _g = provenance::enter(
            parent,
            "transact.commit_record",
            provenance::Nature::Expansion,
        );
        let WriterSite {
            ordered,
            read_keys,
            write_keys,
            mut source,
            body,
            fed_back: _,
        } = w;
        for (values, tap) in &own_values {
            Subst::discharge_in_place(&mut source, values, tap);
        }
        let (dom, item_ty) = fun_parts(&source.ty);
        let decision_ty = body
            .ty
            .codomain()
            .expect("transact_phase: writer body must be a function");
        site_dom.push(dom.clone());
        site_decision_ty.push(decision_ty.clone());
        site_write_keys.push(write_keys.clone());

        let r = Name::fresh("__r");
        let t = Name::fresh("__t");

        // begin(r) : Txn — the site's commit-time oracle.
        let begin = apply_ty(
            tvar(&r, dom.clone()),
            builtin_ty(
                Builtin::BeginTxn { ordered },
                Type::fun(dom.clone(), txn.clone()),
            ),
            txn.clone(),
        );

        // Snapshot fed to the writer body — each read key's history at the
        // commit time, then the loop item — matching the body's tuple param.
        let mut snap: Vec<Expr> = Vec::with_capacity(read_keys.len() + 1);
        let mut snap_tys: Vec<Type> = Vec::with_capacity(read_keys.len() + 1);
        for rk in &read_keys {
            let v = value_ty(rk);
            snap.push(apply_ty(
                tvar(&t, txn.clone()),
                tvar(&hist[rk], history_ty(txn, &v)),
                v.clone(),
            ));
            snap_tys.push(v);
        }
        snap.push(apply_ty(tvar(&r, dom.clone()), source, item_ty.clone()));
        snap_tys.push(item_ty);
        let mut snap_tuple = Expr::tuple(snap);
        snap_tuple.ty = Type::Tuple(snap_tys);

        // decision = snapshot ▷ body — the writer's `{writes, __to_<defer>*}` decision,
        // body embedded verbatim.
        let decision = apply_ty(snap_tuple, body, decision_ty.clone());

        // write_targets: the write-set keys' history bindings, in write order —
        // the encoding recognition reads the site's `write_keys` off.
        let mut wt: Vec<Expr> = Vec::with_capacity(write_keys.len());
        let mut wt_tys: Vec<Type> = Vec::with_capacity(write_keys.len());
        for wk in &write_keys {
            let ty = history_ty(txn, &value_ty(wk));
            wt.push(tvar(&hist[wk], ty.clone()));
            wt_tys.push(ty);
        }
        // A site that only reads names no target: the empty product, `unit`.
        let wt_tuple = if wt.is_empty() {
            Expr::lit(Lit::Unit).with_ty(Type::Base(BaseType::Unit))
        } else {
            Expr::tuple(wt).with_ty(Type::Tuple(wt_tys))
        };

        let rec_ty = Type::Record(vec![
            (F_TIME, txn.clone()),
            (F_WRITE_TARGETS, wt_tuple.ty.clone()),
            (F_DECISION, decision_ty.clone()),
        ]);
        let rec = Expr::new(TypedExprNode::Record(RecordEntry::minted([
            (F_TIME, tvar(&t, txn.clone())),
            (F_WRITE_TARGETS, wt_tuple),
            (F_DECISION, decision),
        ])))
        .with_ty(rec_ty.clone());
        commit_rec_ty.push(rec_ty.clone());

        // commits_j = λ r → let t = begin(r) in {time, write_targets, decision}
        let commit_body = Expr::let_in(binding(t, txn.clone()), begin, rec);
        let mut commit_lambda = Expr::lambda(r, Occurrence::mint(), dom.clone(), commit_body);
        commit_lambda.ty = Type::data_fun(dom.clone(), rec_ty.clone());
        commit_bindings.push((
            binding(
                commits[j].clone(),
                Type::data_fun(dom.clone(), rec_ty.clone()),
            ),
            commit_lambda,
        ));

        // One tap binding per feed inside a transaction:
        // ``commits_j ≫ .decision ≫ .field``, keyed by the item the transaction ran for, as
        // the commit records are. A reply rides its transaction's commit and answers the
        // iteration that fed it, so a request's reply is keyed by the request. Recognition
        // maps a read of the tap to the history record's `field` tap. Emitted in feed
        // (source) order across sites.
        let commits_ty = Type::data_fun(dom.clone(), rec_ty.clone());
        for f in feeds {
            let tap_name = Name::fresh(f.field.name());
            // The tap is the commit log read through the field, so it is a collection at
            // the log's kind — and `recognize_txn_group` takes the history record's tap
            // field type straight off this binding.
            let tap_value_ty = crate::ccl::ccl_utils::tap_variant_ty(f.value.row.clone());
            let value = value.as_ref().filter(|v| v.defer == f.defer);
            let records = tvar(&commits[j], commits_ty.clone());
            let tap_ty = Type::fun_like(&commits_ty, dom.clone(), tap_value_ty.clone());
            let mut dec_proj = Expr::proj_field(F_DECISION);
            dec_proj.ty = Type::fun(rec_ty.clone(), decision_ty.clone());
            // The decision carries the tap as `` {`fired{𝑉} | `idle} ``, and the
            // binding is that stream verbatim — recognition reads the history
            // record's tap field type off it, and the store holds what the
            // decision put there. The `` `fired `` elimination happens at the feed
            // hoist below, where the channel wants the fed value.
            let mut field_proj = Expr::proj_field(f.field.clone());
            field_proj.ty = Type::fun(decision_ty.clone(), tap_value_ty.clone());
            let tap_expr = crate::ccl::ccl_utils::chain_typed(
                vec![records, dec_proj, field_proj],
                tap_ty.clone(),
            );
            tap_bindings.push((binding(tap_name.clone(), tap_ty.clone()), tap_expr));
            if let Some(value) = value {
                let (bound, read) = block_values(value, &tap_name, &tap_ty, &f.value.row);
                own_values.push((bound.name.clone(), read.clone_preserving_ids()));
                values.push((bound, read));
                continue;
            }
            hoisted.push(HoistedFeed {
                defer: f.defer,
                tap: tap_name,
                tap_ty,
                value_ty: f.value.row.clone(),
                fed_at: f.fed_at,
            });
        }
    }

    // Every site writing key `k` — the merged per-key view below unions these
    // sites' commit streams. The position `k` sits at in a site's write set is
    // not recorded, because the view reads the write set by `k`'s own name.
    let mut writers_of: HashMap<Name, Vec<usize>> = HashMap::new();
    for (j, wks) in site_write_keys.iter().enumerate() {
        for wk in wks {
            writers_of.entry(wk.clone()).or_default().push(j);
        }
    }

    // --- history bindings, one per key ---
    let mut hist_bindings: Vec<(TypedBinding, Expr)> = Vec::with_capacity(key_names.len());
    for k in &key_names {
        // The key's history binding stands in for its `let` declaration, which
        // `walk_spine` drops — so the recording names that `let`, and the merged per-key
        // commit view, the `get_prev_txn` application and the wrapping lambda all
        // parent on it.
        let _g = provenance::enter(
            key_init[k].decl,
            "transact.history",
            provenance::Nature::Expansion,
        );
        let v = value_ty(k);
        let hist_k = hist[k].clone();
        let t = Name::fresh("__t");
        // The init's one placement in the output, as this `get_prev_txn`
        // default. The `let` that held the original is dropped by `walk_spine`,
        // so this copy stands in for it and rows on the same parent.
        let init = key_init.get(k).expect("key init present").init.duplicate();
        // The `get_prev_txn` history slot — the design's denotation: the
        // `⧺`-merged **per-key commit views** of every site writing this key
        // ("multiple writer sites for one variable merge their commit
        // streams... before the search"). Each view projects the site's
        // commit stream pointwise to `{time, write}` — the commit clock and
        // this key's write `decision.writes.k ▷ variant_project(`fired)`, which
        // keeps the transactions that write the key, so `get_prev_txn` searches
        // the latest write `≤ t` with no filter (matching its declared
        // `{time, write}` codomain).
        // A key written by no site is read-only: it self-guards on its own
        // history. The pointwise maps and the union are causal history slots
        // (`letrec::is_causal_history_slot`: they change what is read at each
        // position, never which positions the accessor consults), so the
        // `hist_k ↔ commits_j` cycles still cross the guard.
        let view_rec_ty = Type::Record(vec![(F_TIME, txn.clone()), (F_WRITE, v.clone())]);
        let (view, view_ty) = match writers_of.get(k) {
            Some(sites) => {
                let taps: Vec<Expr> = sites
                    .iter()
                    .map(|&j| {
                        per_key_view(
                            &commits[j],
                            &site_dom[j],
                            &commit_rec_ty[j],
                            &site_decision_ty[j],
                            &k.field_key(),
                            &v,
                            &view_rec_ty,
                        )
                    })
                    .collect();
                if taps.len() == 1 {
                    let tap = taps.into_iter().next().expect("one tap");
                    let ty = tap.ty.clone();
                    (tap, ty)
                } else {
                    let dom = Type::variant(
                        taps.iter()
                            .enumerate()
                            .map(|(i, tap)| {
                                (
                                    FieldKey::Index(i),
                                    tap.ty.domain().expect("tap is a function"),
                                )
                            })
                            .collect(),
                    );
                    let ty = Type::data_fun(dom, view_rec_ty.clone());
                    let mut union = Expr::copair(taps);
                    union.ty = ty.clone();
                    (union, ty)
                }
            }
            None => {
                let ty = history_ty(txn, &v);
                (tvar(&hist_k, ty.clone()), ty)
            }
        };
        let arg_ty = Type::Tuple(vec![view_ty, txn.clone(), v.clone()]);
        let mut arg = Expr::tuple(vec![view, tvar(&t, txn.clone()), init]);
        arg.ty = arg_ty.clone();
        let gpt = apply_ty(
            arg,
            builtin_ty(Builtin::GetPrevTxn, Type::fun(arg_ty, v.clone())),
            v.clone(),
        );
        let mut lam = Expr::lambda(t, Occurrence::mint(), txn.clone(), gpt);
        lam.ty = history_ty(txn, &v);
        // The history binding stands for the key's declaration, so it copies the
        // declaration's occurrence, and it takes the declaration's site.
        let mut history = TypedBinding {
            site: key_init[k].site.clone(),
            ..binding(hist_k, history_ty(txn, &v))
        };
        history.occurrence = Occurrence::copied_from(key_init[k].occurrence);
        hist_bindings.push((history, lam));
    }

    // History bindings first, then commit records, then tap views — order is
    // immaterial to typing and recognition (all names are mutually in scope).
    let mut bindings = hist_bindings;
    bindings.extend(commit_bindings);
    bindings.extend(tap_bindings);

    StorePlan {
        key_names,
        hist,
        bindings,
        hoisted,
        values,
    }
}

/// The binding of a block's values ([`BlockValue::values`]) to its value tap `tap`, keyed by
/// item, whose fed type is `value_ty`: `tap ≫ variant_project(`fired)`. Every path of the block
/// feeds the value, so the tap fires at every item that commits.
fn block_values(
    value: &BlockValue,
    tap: &Name,
    tap_ty: &Type,
    value_ty: &Type,
) -> (TypedBinding, Expr) {
    let dom = tap_ty
        .domain()
        .expect("transact_phase: a tap is a collection");
    let values_ty = Type::fun_like(tap_ty, dom, value_ty.clone());
    let values = crate::ccl::ccl_utils::chain_typed(
        vec![
            tvar(tap, tap_ty.clone()),
            crate::ccl::ccl_utils::fired_project(value_ty.clone()),
        ],
        values_ty.clone(),
    );
    (binding(value.values.clone(), values_ty), values)
}

/// One commit store, planned but not yet placed: the keys it holds, their history
/// bindings, the letrec bindings that realize it, and the feeds inside its transactions to hoist
/// over its body.
///
/// Planning is separate from placement so a program can have more than one store:
/// [`run`] plans each partition of [`partition_keys`] independently, then
/// [`splice_stores`] nests them into the continuation in one walk.
struct StorePlan {
    /// The store's keys, in first-occurrence order.
    key_names: Vec<Name>,
    /// Key → its `Txn` history binding.
    hist: HashMap<Name, Name>,
    /// History, commit-record and tap bindings — the letrec group.
    bindings: Vec<(TypedBinding, Expr)>,
    /// Feeds inside its transactions, to hoist over this store's body in source order.
    hoisted: Vec<HoistedFeed>,
    /// The values of the store's blocks in value position, bound over its body
    /// ([`BlockValue`]).
    values: Vec<(TypedBinding, Expr)>,
}

impl StorePlan {
    /// Whether `e` reads this store — that is, whether it names anything this store's
    /// body binds: a key (the trailing read's binder), a history binding directly, or
    /// the defer of a feed inside a transaction ([`StorePlan::feed_views`] rebinds it to the
    /// tap). A name a refinement predicate in one of `e`'s types reads counts ([`is_free`]),
    /// since that type stands where `e` does.
    ///
    /// The defer has no other binding to fall back on: a key still has its seed
    /// `MutDecl` further out, whereas a defer fed *inside* this store exists nowhere
    /// else, so a consumer left above the letrec is a dangling reference rather than a
    /// stale value.
    fn is_read_by(&self, e: &Expr) -> bool {
        self.key_names.iter().any(|k| is_free(k, e))
            || self.hist.values().any(|h| is_free(h, e))
            || self.hoisted.iter().any(|f| is_free(&f.defer, e))
            || self.values.iter().any(|(b, _)| is_free(&b.name, e))
    }

    /// Assert that `body` reads no key of this store. Every read of a root cell
    /// sits in a block, and every block that reads one is a site of its store, so the code
    /// around the store reads a key only through `await_final`, which
    /// [`resolve_await_finals`] has already made a read of the history binding.
    fn assert_no_key_read(&self, body: &Expr) {
        let read: Vec<&Name> = self
            .key_names
            .iter()
            .filter(|k| is_free_in_value(k, body))
            .collect();
        assert!(
            read.is_empty(),
            "transact_phase: the code around a store reads its keys {read:?} outside every \
             `with begin():` block"
        );
    }

    /// The node this store's `Transact` parents on: the **outermost** declaration among
    /// its keys, in first-occurrence order.
    ///
    /// A store's letrec replaces no single node — it is what those declarations and
    /// their writers collectively became — so there is no node it stands in for. The
    /// first key's dropped `MutDecl` is the honest answer anyway: it is a real node
    /// this phase removed rather than a stand-in, and it is where a reader asking
    /// where the transaction structure came from should land.
    fn transact_parent(&self, key_init: &HashMap<Name, MutVarDecl>, tail: &Expr) -> NodeId {
        self.key_names
            .first()
            .map(|k| key_init[k].decl)
            .unwrap_or_else(|| tail.node_id())
    }

    /// The feed views to hoist over this store's body, in source order.
    fn feed_views(&self) -> Vec<LoopFeed> {
        self.hoisted
            .iter()
            .map(|f| {
                // The channel carries the fed value at the positions the tap
                // fired, so the hoist eliminates `` `fired `` off the raw tap.
                let steps = vec![
                    tvar(&f.tap, f.tap_ty.clone()),
                    crate::ccl::ccl_utils::fired_project(f.value_ty.clone()),
                ];
                let row = crate::ccl::ccl_utils::chain_type_of(
                    &mut Closed::default(),
                    &steps,
                    Type::fun_like(
                        &f.tap_ty,
                        f.tap_ty.domain().expect("a tap is a collection"),
                        f.value_ty.clone(),
                    ),
                );
                let view = Expr::compose(steps).with_ty(row.clone());
                // One value per item: the tap is keyed by the item its transaction ran for.
                LoopFeed {
                    defer: f.defer.clone(),
                    view: crate::ccl::feed_nest::FeedValue::new(view, row),
                    levels: 1,
                    site: f.fed_at.clone(),
                }
            })
            .collect()
    }
}

/// Place the planned stores into the continuation, nesting them and distributing the
/// statements between them.
///
/// **Where a store goes.** A store's letrec must sit *below* everything its bindings
/// need — a writer's iteration source, chiefly — and *above* everything that reads its
/// keys. Cell declarations (`x: Cell(V) := init`, always top-level) are
/// dropped on the way past: their seeds ride `key_init` and are consumed by the history
/// bindings ([`StorePlan::bindings`]). The
/// lower bound is what fixes a key declared *above* a writer's source binding (`pool:
/// Mut(…); reqs = […]; for r in reqs: …`): splicing at the key would leave `reqs` bound
/// below the letrec, a dangling reference the strict typecheck does not catch.
///
/// **Where a statement goes.** Each spine statement gets a **level**: 0 if it reads no
/// store, otherwise one past the index of the last store it reads — transitively, since
/// a statement reading a level-2 binding is itself level 2. Level 0 keeps its place
/// above every letrec; the rest are carried into the store they read. Only `let`s and
/// effect statements move, and the transitive step is what keeps a statement from being
/// reordered past one it depends on.
///
/// A statement cannot read two stores at once, which is what makes a single level
/// well-defined: reading two mutable variables together is a transaction, and
/// [`partition_keys`] put those keys in one store so that the read has one
/// snapshot to come from.
///
/// **Nesting order.** Store 0 is outermost, so store `i`'s bindings are in scope for
/// every later store but not the reverse — a store may only reference the histories of
/// stores that precede it. `partition_keys` orders stores by the first site that mentions
/// each key, and an `await_final` that seeds a later store names a mutable variable every
/// mention of which is above the await ([`check_await_final_linearity`]) — so a store's
/// seeds reference only stores whose sites came first.
///
/// That is an ordering *argument* rather than a construction, as is every placement here:
/// the level assignment, the cross-domain group's own level ([`cross_level`]), and the
/// nesting are three separate reasons a reference stays in scope, none enforced by the
/// shapes being built. One post-condition covers all three — the placed tree may not have
/// gained a free name — as a release assert, because an escape survives the strict
/// typecheck and surfaces much later as an unrecognised variable in op-conversion.
fn splice_stores(
    expr: Expr,
    stores: &[StorePlan],
    key_init: &HashMap<Name, MutVarDecl>,
    cross: CrossDomain,
) -> Expr {
    let free_before = free_names_in_value(&expr);
    // Statements carried into each store's body, in source order. Index `i` holds the
    // statements that ride inside `stores[i]`; level 0 keeps its place and is never
    // collected here.
    let mut carried: Vec<Vec<Expr>> = (0..stores.len()).map(|_| Vec::new()).collect();
    let placed = walk_spine(expr, stores, key_init, cross, &mut carried);
    debug_assert!(
        carried.iter().all(Vec::is_empty),
        "splice_stores: a carried statement was never placed"
    );
    let escaped: Vec<String> = free_names_in_value(&placed)
        .difference(&free_before)
        .map(Name::to_string)
        .collect();
    assert!(
        escaped.is_empty(),
        "splice_stores: {} escaped its binder — a statement was placed outside the scope it \
         reads, or a store outside one it depends on",
        escaped.join(", ")
    );
    placed
}

/// The spine walk of [`splice_stores`]: keep level-0 statements in place, carry the
/// rest, and close every store at the tail.
fn walk_spine(
    expr: Expr,
    stores: &[StorePlan],
    key_init: &HashMap<Name, MutVarDecl>,
    cross: CrossDomain,
    carried: &mut Vec<Vec<Expr>>,
) -> Expr {
    let all_keys = |name: &Name| stores.iter().any(|s| s.key_names.contains(name));
    match expr.node {
        // A variable-key declaration: dropped, its seed already captured in `key_init`.
        TypedExprNode::MutDecl { ref binding, .. } if all_keys(&binding.name) => {
            let TypedExprNode::MutDecl { body, .. } = expr.node else {
                unreachable!("matched a MutDecl")
            };
            walk_spine(*body, stores, key_init, cross, carried)
        }
        TypedExprNode::MutDecl { .. }
        | TypedExprNode::Let { .. }
        | TypedExprNode::ExprStmt { .. } => {
            let mut node = expr;
            let body = take_spine_body(&mut node);
            match level_of(spine_value(&node), stores, carried) {
                Some(level) => {
                    carried[level].push(node);
                    walk_spine(body, stores, key_init, cross, carried)
                }
                None => {
                    let inner = walk_spine(body, stores, key_init, cross, carried);
                    relink_spine_body(node, inner)
                }
            }
        }
        // The tail: close the stores from the inside out, each over its own carried
        // statements, with the folded cross-domain loops at their own level in the nest.
        _ => {
            let cross_level = cross_level(&cross, stores, carried);
            let mut cross = Some(cross);
            let mut inner = expr;
            for (i, store) in stores.iter().enumerate().rev() {
                // Inside store `i` but outside every store nested in it — the same
                // placement a statement carried into store `i` gets.
                if cross_level == Some(i)
                    && let Some(c) = cross.take()
                {
                    inner = wrap_cross_domain(inner, c);
                }
                inner = carried[i]
                    .drain(..)
                    .rev()
                    .fold(inner, |body, node| relink_spine_body(node, body));
                store.assert_no_key_read(&inner);
                let reads: Vec<(TypedBinding, Expr)> = store
                    .values
                    .iter()
                    .map(|(b, e)| (b.clone_preserving_ids(), e.clone_preserving_ids()))
                    .collect();
                // The plan's bindings move out of it rather than being duplicated:
                // `stores` is borrowed and each plan is placed exactly once, so the
                // copy the borrow forces is the only live one. Preserving keeps the
                // ids `plan_store` recorded against each site's `with begin():`
                // statement and each key's declaration; freshening here would
                // re-parent that whole tree on the `Transact` and throw the finer
                // attribution away.
                let bindings: Vec<(TypedBinding, Expr)> = store
                    .bindings
                    .iter()
                    .map(|(b, e)| (b.clone_preserving_ids(), e.clone_preserving_ids()))
                    .collect();
                let _g = provenance::enter(
                    store.transact_parent(key_init, &inner),
                    "transact.store",
                    provenance::Nature::Expansion,
                );
                inner = close_recurrence_group(bindings, reads, store.feed_views(), inner);
            }
            match cross {
                Some(c) => wrap_cross_domain(inner, c),
                None => inner,
            }
        }
    }
}

/// Where the folded cross-domain induction letrecs sit in the store nest — the same
/// **level** a spine statement gets, computed over everything the group references.
///
/// Outermost (`None`) is the usual answer and the one the invariant demands: an
/// accumulator a commit decision reads must be bound outside every store that reads it.
/// But the group can itself depend on a store, through an `await_final`: in
/// `fa = await_final(a)` followed by `for x in xs: acc := acc + fa`, the accumulator's
/// loop reads `fa`, which is carried into `a`'s store — so hoisting the loop outermost
/// would leave it naming a binding below itself.
///
/// The two demands never conflict, because the store an await-derived binding comes
/// from is always *outside* the store that reads the accumulator. Every writer of the
/// awaited mutable variable precedes the await ([`check_await_final_linearity`] rejects a later
/// mention), and a store reading the accumulator commits after the accumulator's loop,
/// hence after the await — so its keys occur later and [`partition_keys`] gives it the
/// higher index. The two cannot be one store either: that is the cycle
/// [`check_store_acyclicity`] rejects.
fn cross_level(cross: &CrossDomain, stores: &[StorePlan], carried: &[Vec<Expr>]) -> Option<usize> {
    if cross.bindings.is_empty() {
        return None;
    }
    cross
        .bindings
        .iter()
        .chain(cross.reads.iter())
        .map(|(_, e)| e)
        .chain(cross.feeds.iter().map(|f| &f.view.value))
        .filter_map(|e| level_of(e, stores, carried))
        .max()
}

/// The innermost store `e` reads, directly or through a statement already carried into
/// one. `None` is level 0 — above every letrec.
///
/// A read in a refinement predicate of one of `e`'s types counts ([`is_free`]): a filter over
/// a collection reads the value its guard compares against through the filtered domain's
/// predicate alone, and left above the store that binds that value, the type names it outside
/// its scope.
fn level_of(e: &Expr, stores: &[StorePlan], carried: &[Vec<Expr>]) -> Option<usize> {
    let direct = stores.iter().rposition(|s| s.is_read_by(e));
    let inherited = carried.iter().enumerate().rev().find_map(|(i, stmts)| {
        stmts
            .iter()
            .any(|c| carried_provides(c).iter().any(|n| is_free(n, e)))
            .then_some(i)
    });
    direct.max(inherited)
}

/// The names a carried spine node makes a later statement depend on it: a `let` or
/// mutable variable introduction's binder, every defer an effect statement feeds, and every
/// mutable variable it writes.
///
/// A loop is carried into a store when it reads a block's value there, and a statement after
/// it that reads or writes a variable the loop writes must stay after it: left above the
/// letrec, `out << total` would read `total` before the loop that sums into it.
///
/// An effect statement binds no name but still provides its defers. A read-only `with
/// begin():` block is unwrapped onto the spine, so `out << a` survives as an effect
/// statement and is carried into the store it reads; `channelize` collects a defer's
/// contributions from wherever they sit, so a consumer of `out` left above the letrec
/// would read a defer whose only contribution is bound below it. Defers are collected
/// from the whole value, not just its head, because a feed may sit under a conditional.
fn carried_provides(node: &Expr) -> Vec<Name> {
    let mut names = match &node.node {
        TypedExprNode::Let { binding, .. } | TypedExprNode::MutDecl { binding, .. } => {
            vec![binding.name.clone()]
        }
        _ => Vec::new(),
    };
    fn feeds(e: &Expr, out: &mut Vec<Name>) {
        if let TypedExprNode::Feed { name, .. } | TypedExprNode::Define { name, .. } = &e.node {
            out.push(name.clone());
        }
        e.walk_children(|c| feeds(c, out));
    }
    feeds(spine_value(node), &mut names);
    let mut written = HashSet::new();
    collect_write_targets(spine_value(node), &mut written);
    names.extend(written);
    names
}

/// The value a spine node holds — a `Let`'s bound expression, a mutable variable
/// introduction's seed, an effect statement's effect.
fn spine_value(node: &Expr) -> &Expr {
    match &node.node {
        TypedExprNode::Let { bound_expr, .. } => bound_expr,
        TypedExprNode::MutDecl { init, .. } => init,
        TypedExprNode::ExprStmt { expr, .. } => expr,
        _ => unreachable!("not a spine node"),
    }
}

/// Detach a spine node's continuation, leaving the reserved placeholder in the slot.
/// Paired with [`relink_spine_body`], which must fill it before the node re-enters a
/// tree.
///
/// A carried statement keeps its recorded type across the round trip even though it is
/// relinked to a *different* body: a spine statement's type is its body's, and every
/// wrapper the placement builds — a store's letrec, another carried statement — likewise
/// takes its type from its body. So every node in the placed nest still ends at the same
/// tail whose type it recorded.
fn take_spine_body(node: &mut Expr) -> Expr {
    match &mut node.node {
        TypedExprNode::Let { body, .. }
        | TypedExprNode::MutDecl { body, .. }
        | TypedExprNode::ExprStmt { body, .. } => std::mem::take(&mut **body),
        _ => unreachable!("not a spine node"),
    }
}

/// Fill the slot [`take_spine_body`] emptied.
fn relink_spine_body(mut node: Expr, inner: Expr) -> Expr {
    match &mut node.node {
        TypedExprNode::Let { body, .. }
        | TypedExprNode::MutDecl { body, .. }
        | TypedExprNode::ExprStmt { body, .. } => **body = inner,
        _ => unreachable!("not a spine node"),
    }
    // The statement stands over another continuation now, and does what it does.
    node.absorbing_children_capabilities()
}

/// Replace every `await_final(x)` marker — `x ▷ await_final` —
/// with `x`'s terminal read over its history binding ([`final_key`]).
///
/// The read is a sample of the key's carried value, at the position `x`'s writers finish:
/// [`Builtin::FinalRead`], reaching op-conversion as
/// [`StoreFinalRead`](crate::interpreter::commit_operator::StoreFinalRead) over the store
/// branch. It carries no seed, tick 0 of the store being its keys' seeds.
///
/// A marker naming a non-key mutable variable cannot occur: one with no writer site is
/// still a footprint key of any site that reads it, and one nothing touches at all is
/// resolved earlier by [`resolve_writer_free_awaits`]. The post-condition assert in
/// [`run`] confirms none survives.
fn resolve_await_finals(
    e: &mut Expr,
    hist: &HashMap<Name, Name>,
    key_init: &HashMap<Name, MutVarDecl>,
) {
    if let TypedExprNode::Apply { argument, function } = &e.node
        && matches!(&function.node, TypedExprNode::Builtin(Builtin::AwaitFinal))
        && let TypedExprNode::Var(var) = &argument.node
        && hist.contains_key(var)
    {
        // The marker is user-written source text, and the terminal read is what it
        // becomes, so the recording names the marker node. Its `Var(x)` operand dies with
        // it — the read names the history binding, not the key — which the boundary
        // difference reports without anything having to declare it.
        let _g = provenance::enter(
            e.node_id(),
            "transact.await_final",
            provenance::Nature::Expansion,
        );
        *e = final_key(var, hist, key_init);
        return;
    }
    e.walk_children_mut(|c| resolve_await_finals(c, hist, key_init));
}

/// `final_read(hist_k)` — key `k`'s **terminal read**: its value at the position its own
/// writers finish. Minted only for a [`Builtin::AwaitFinal`] marker.
///
/// No seed operand: this samples the carried value, and tick 0 of every store is its keys'
/// seeds. The key's recorded value type is
/// still read here — it is the value type of the history the read names. A key no writer
/// site writes never reaches here at all: [`resolve_writer_free_awaits`] has replaced its
/// await with the seed.
fn final_key(k: &Name, hist: &HashMap<Name, Name>, key_init: &HashMap<Name, MutVarDecl>) -> Expr {
    let decl = &key_init[k];
    sampling_read(
        &hist[k],
        &decl.domain,
        decl.value_ty.clone(),
        Builtin::FinalRead,
    )
}

/// `⟨sample⟩(hist_k)` — a read of key `k`'s history that samples its carried value, applied
/// to the history binding and carrying its own recorded type.
///
/// [`Builtin::FinalRead`] samples at the point the key's own writers finish. It takes no seed
/// operand, tick 0 of every store being its keys' seeds.
fn sampling_read(hist: &Name, domain: &Type, value_ty: Type, sample: Builtin) -> Expr {
    let stream = tvar(hist, history_ty(domain, &value_ty));
    let mut sample = Expr::builtin(sample);
    sample.ty = Type::fun(stream.ty.clone(), value_ty.clone());
    let mut app = Expr::apply(stream, sample);
    app.ty = value_ty;
    app
}

/// Wrap the transaction letrec in the folded cross-domain induction loops (see
/// [`CrossDomain`]): the trailing induction reads and feed hoists in the shared
/// body, then one single-binding induction `LetRec` per loop around it (so
/// recognition sees the same shape it does for a standalone induction loop).
fn wrap_cross_domain(txn_letrec: Expr, cross: CrossDomain) -> Expr {
    if cross.bindings.is_empty() {
        return txn_letrec;
    }
    let CrossDomain {
        bindings,
        parents,
        reads,
        feeds,
        ..
    } = cross;
    debug_assert_eq!(
        bindings.len(),
        parents.len(),
        "a folded cross-domain binding must carry the statement it came from"
    );
    let mut inner = txn_letrec;
    {
        // The group-level wrappers — each trailing final read and the feed hoists
        // — sit in the shared body inside *every* folded loop's letrec, so no
        // single loop can be their parent. The outermost folded statement is, by the
        // argument [`StorePlan::transact_parent`] makes for the store's `Transact`: it is
        // a real node this phase removed, and it is the first of the statements
        // this group collectively replaced.
        let outermost = parents.first().copied().unwrap_or_else(|| inner.node_id());
        let _g = provenance::enter(
            outermost,
            "transact.cross_domain_body",
            provenance::Nature::Machinery,
        );
        for (b, def) in reads.into_iter().rev() {
            let mut read = binding(b.name, b.ty);
            read.occurrence = b.occurrence;
            inner = Expr::let_in(read, def, inner);
        }
        inner = hoist_feeds(inner, feeds);
    }
    // One single-binding letrec per folded loop, each parented on the statement
    // that loop was folded out of — the same node `transact.cross_domain_fold`
    // recorded its binding against, so the letrec and its contents agree.
    for ((b, def), parent) in bindings.into_iter().zip(parents).rev() {
        let _g = provenance::enter(
            parent,
            "transact.cross_domain_group",
            provenance::Nature::Expansion,
        );
        let ty = inner.ty.clone();
        inner = Expr::new(TypedExprNode::LetRec {
            bindings: vec![(b, def)],
            body: Box::new(inner),
        })
        .with_ty(ty);
    }
    inner
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::BaseType;
    use crate::ccl::{ArithmeticKind, BinOpKind, letrec::check_letrec_causal, symbolic::symbolic};

    /// A [`RawSite`] with only the fields [`partition_keys`] reads. The rest are
    /// placeholders — the partition is a question about footprints alone.
    fn footprint_site(read_keys: &[&Name], write_keys: &[&Name]) -> RawSite {
        let unit = Expr::new(TypedExprNode::Lit(Lit::Unit));
        RawSite {
            // A placeholder like the rest: the partition reads footprints only, and
            // nothing here records.
            parent: unit.node_id(),
            target: binding(Name::fresh("__r"), Type::Base(BaseType::Unit)),
            position: Name::fresh("__pos"),
            loops: 0,
            source: unit.duplicate(),
            block: unit,
            footprint: crate::ccl::capabilities::Capabilities::none(),
            additional_accesses: crate::ccl::capabilities::Capabilities::none(),
            read_keys: read_keys.iter().map(|n| (*n).clone()).collect(),
            write_keys: write_keys.iter().map(|n| (*n).clone()).collect(),
            enclosing_writes: HashSet::new(),
            value: None,
            gate: None,
        }
    }

    fn base_names(groups: &[Vec<Name>]) -> Vec<Vec<String>> {
        groups
            .iter()
            .map(|g| g.iter().map(|n| n.base().to_string()).collect())
            .collect()
    }

    /// Two mutable variables written by **separate transactions** have no operation relating
    /// them, so they get separate stores.
    #[test]
    fn disjoint_writers_get_separate_stores() {
        let (a, b) = (Name::fresh("a"), Name::fresh("b"));
        let keys = vec![a.clone(), b.clone()];
        let sites = [footprint_site(&[&a], &[&a]), footprint_site(&[&b], &[&b])];
        assert_eq!(
            base_names(&partition_keys(&keys, &sites)),
            vec![vec!["a"], vec!["b"]]
        );
    }

    /// One transaction writing both keys is the atomicity case: they advance at one commit
    /// tick, so they are one store.
    #[test]
    fn keys_written_in_one_transaction_share_a_store() {
        let (a, b) = (Name::fresh("a"), Name::fresh("b"));
        let keys = vec![a.clone(), b.clone()];
        let sites = [footprint_site(&[&a, &b], &[&a, &b])];
        assert_eq!(
            base_names(&partition_keys(&keys, &sites)),
            vec![vec!["a", "b"]]
        );
    }

    /// A transaction that *reads* `b` to decide a write to `a` reads it at that commit's
    /// snapshot, so the read alone forces the shared store.
    #[test]
    fn a_read_in_a_writing_transaction_shares_the_store() {
        let (a, b) = (Name::fresh("a"), Name::fresh("b"));
        let keys = vec![a.clone(), b.clone()];
        let sites = [
            footprint_site(&[&a, &b], &[&a]),
            footprint_site(&[&b], &[&b]),
        ];
        assert_eq!(
            base_names(&partition_keys(&keys, &sites)),
            vec![vec!["a", "b"]]
        );
    }

    /// Snapshot consistency: a transaction that only reads two mutable variables reads them at
    /// one snapshot, so they share a store even though no transaction writes both.
    #[test]
    fn keys_read_together_share_a_store() {
        let (a, b) = (Name::fresh("a"), Name::fresh("b"));
        let keys = vec![a.clone(), b.clone()];
        let sites = [
            footprint_site(&[&a], &[&a]),
            footprint_site(&[&b], &[&b]),
            footprint_site(&[&a, &b], &[]),
        ];
        assert_eq!(
            base_names(&partition_keys(&keys, &sites)),
            vec![vec!["a", "b"]]
        );
    }

    /// Sharing is transitive, and both the stores and the keys within one come out in
    /// first-occurrence order.
    #[test]
    fn sharing_is_transitive_and_order_is_first_occurrence() {
        let (a, b, c, d) = (
            Name::fresh("a"),
            Name::fresh("b"),
            Name::fresh("c"),
            Name::fresh("d"),
        );
        let keys = vec![a.clone(), b.clone(), c.clone(), d.clone()];
        // a–c share a transaction, c–b share another: all three are one store. `d` stands
        // alone, and sorts last because it is mentioned last.
        let sites = [
            footprint_site(&[], &[&a, &c]),
            footprint_site(&[], &[&c, &b]),
            footprint_site(&[], &[&d]),
        ];
        assert_eq!(
            base_names(&partition_keys(&keys, &sites)),
            vec![vec!["a", "b", "c"], vec!["d"]]
        );
    }

    /// The typed direct-mirror tree for `pool: Cell(Int) := 100; for r in
    /// [10]: with begin(): pool = pool - r` as lowering + inference leave it:
    /// `let pool = 100 in ExprStmt(For{r, [10], ExprStmt(Begin{pool := pool - r;
    /// unit}, unit)}, unit)` — the `with begin():` block is a `Begin` marker on
    /// the loop body.
    fn direct_mirror_txn() -> (Expr, Name) {
        let int = Type::Base(BaseType::Int);
        let list_ty = Type::fun(Type::UIntRange(1), int.clone());
        let pool = Name::fresh("pool");
        let r = Name::fresh("r");

        let mut ten = Expr::new(TypedExprNode::Lit(Lit::int(10)));
        ten.ty = int.clone();
        let mut list = Expr::new(TypedExprNode::List(vec![ten]));
        list.ty = list_ty;

        // What inference gives the read and the write of their own.
        let own = |set: crate::ccl::capabilities::CapabilitySet| {
            crate::ccl::capabilities::Capabilities::known(set)
        };
        let read = tvar(&pool, int.clone()).doing_of_its_own(&own(
            crate::ccl::capabilities::CapabilitySet {
                requires: [crate::ccl::capabilities::Requirement::read_cell(
                    pool.clone(),
                )]
                .into(),
                ..Default::default()
            },
        ));
        let mut sub = Expr::new(TypedExprNode::BinOp {
            left: Box::new(read),
            op: BinOpKind::Arithmetic(ArithmeticKind::Sub),
            right: Box::new(tvar(&r, int.clone())),
            obligation: Default::default(),
        });
        sub.ty = int.clone();
        let mut write = Expr::mut_write(pool.clone(), Occurrence::mint(), sub).doing_of_its_own(
            &own(crate::ccl::capabilities::CapabilitySet {
                causes: [crate::ccl::capabilities::Effect::WriteCell(
                    pool.clone().into(),
                )]
                .into(),
                ..Default::default()
            }),
        );
        write.ty = Type::Base(BaseType::Unit);
        let mut unit = Expr::new(TypedExprNode::Lit(Lit::Unit));
        unit.ty = Type::Base(BaseType::Unit);
        let mut block = Expr::expr_stmt(write, unit);
        block.ty = Type::Base(BaseType::Unit);
        // The block sits as a `Begin` marker on the loop body: `ExprStmt(Begin{block}, unit)`.
        let mut begin = Expr::begin(Type::default_txn_for_tests(), block);
        begin.ty = Type::Base(BaseType::Unit);
        let mut body_unit = Expr::new(TypedExprNode::Lit(Lit::Unit));
        body_unit.ty = Type::Base(BaseType::Unit);
        let mut for_body = Expr::expr_stmt(begin, body_unit);
        for_body.ty = Type::Base(BaseType::Unit);

        let mut for_node = Expr::new(TypedExprNode::For {
            position: Box::new(Name::fresh("pos")),
            target: binding(r, int.clone()),
            iter: Box::new(list),
            body: Box::new(for_body),
        });
        for_node.ty = Type::Base(BaseType::Unit);

        let mut cont = Expr::new(TypedExprNode::Lit(Lit::Unit));
        cont.ty = Type::Base(BaseType::Unit);
        let mut stmt = Expr::expr_stmt(for_node, cont);
        stmt.ty = Type::Base(BaseType::Unit);
        let mut init = Expr::new(TypedExprNode::Lit(Lit::int(100)));
        init.ty = int;
        // The mutable variable introduction is a `MutDecl`, not a `let`: that is what makes
        // it findable as a declaration (`place::root_cells`, `collect_key_inits`)
        // without asking whether a `let` happens to carry a `Mut` annotation.
        let mut tree = Expr::storage_decl(
            crate::ccl::StorageKind::Cell,
            pool.clone(),
            Occurrence::mint(),
            Type::mutable(Type::default_txn_for_tests(), Type::Base(BaseType::Int)),
            init,
            stmt,
        );
        tree.ty = Type::Base(BaseType::Unit);
        (tree, pool)
    }

    /// Collect the first `LetRec` node's bindings (depth-first) into `out`.
    fn find_letrec(expr: &Expr, out: &mut Option<Vec<(TypedBinding, Expr)>>) {
        if out.is_some() {
            return;
        }
        if let TypedExprNode::LetRec { bindings, .. } = &expr.node {
            *out = Some(bindings.duplicate());
            return;
        }
        expr.walk_children(|c| find_letrec(c, out));
    }

    /// The phase turns a `with begin():` writer into a `get_prev_txn`-guarded
    /// letrec: a `Txn`-history binding read via `get_prev_txn`, a commit-record
    /// binding minting `begin`, and a guarded `mutable variable ↔ commits` cycle.
    #[test]
    fn phase_emits_guarded_get_prev_txn_letrec() {
        let (tree, pool) = direct_mirror_txn();
        let names = HashSet::from([pool]);
        let out = run(tree, &names).expect("no await, so no store cycle to reject");
        let s = symbolic(&out);
        assert!(s.contains("letrec"), "should emit a letrec: {s}");
        assert!(
            s.contains("get_prev_txn"),
            "the history must read commits via get_prev_txn: {s}"
        );
        assert!(
            s.contains("begin"),
            "each site mints a `begin` commit-time oracle: {s}"
        );
        // No `final_or_default` here, and that is the rule rather than an omission:
        // this program's continuation never reads `pool`, and the key's shared read
        // is bound exactly for the reads that name it (`StorePlan::reads`). Binding it
        // unread would leave an unconsumed `ExtractFinal` branch on the store.
        assert!(
            !s.contains("final_or_default"),
            "an unread mutable variable key gets no history read: {s}"
        );

        let mut bindings = None;
        find_letrec(&out, &mut bindings);
        let bindings = bindings.expect("phase emits a LetRec");
        // The `mutable variable ↔ commits` cycle crosses `get_prev_txn` once, so the group
        // is well-founded.
        assert_eq!(
            check_letrec_causal(&bindings),
            Ok(()),
            "the emitted transaction letrec must be guarded"
        );
    }

    #[test]
    fn splice_txn_body_unexpected_terminal_keeps_its_node() {
        let int = Type::Base(BaseType::Int);
        let terminal = Expr::new(TypedExprNode::Lit(Lit::int(1))).with_ty(int.clone());
        let id = terminal.node_id();
        let out = splice_txn_body(terminal, Expr::new(TypedExprNode::Lit(Lit::Unit)));
        let TypedExprNode::ExprStmt { expr, .. } = out.node else {
            panic!("splice_txn_body sequences an unexpected terminal before `rest`")
        };
        assert_eq!((expr.node_id(), expr.ty), (id, int));
    }
}
