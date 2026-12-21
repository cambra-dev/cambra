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
//! 1. **stages** the program ([`stages`]): every site becomes a request, a write of its block's
//!    inputs that its loop's step feeds to a stage channel, and a loop that reads a block's value
//!    splits into a loop per stage. Each site's source is its request slot of a stage channel.
//!    One [`WriterSite`] per site holds its read/write footprint, its source, and a
//!    `{writes, __to_<defer>*}` decision lambda built from the block by threading
//!    read-your-writes ([`WriterWalk`]). Each `<<` feed inside the transaction rides the
//!    decision as a `__to_<defer>` tap.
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
mod stages;
pub(crate) use product_cells::split as split_product_cells;
pub(crate) use references::materialize_ref_accesses;

use crate::ccl::Label;
use crate::ccl::Occurrence;
use crate::ccl::RecordEntry;
use crate::ccl::infer::solver::Closed;
use crate::ccl::place::{Place, PlaceRoot};
use std::collections::{HashMap, HashSet};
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
        Declared, FeedSite, WriterParam, WriterWalk, binding, close_recurrence_group, fun_parts,
        is_writing_case, tvar,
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
    /// The binder of the item the block runs at: its one input, or the tuple of its inputs
    /// ([`stages`]).
    target: TypedBinding,
    /// The writer's iteration source: the request field of the stage channel the block's
    /// request rides ([`stages`]).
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
    /// Whether a loop around the block writes a variable it carries, which commits the loop's
    /// transactions in the order of its positions.
    ordered: bool,
    /// For a block in value position, the feed its value rides and the binding it is read
    /// back through ([`BlockValue`]).
    value: Option<BlockValue>,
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

/// Why [`run`] refuses a program.
#[derive(Debug)]
pub enum Refusal {
    /// A program that [`run`] does not compile, which the message tells its author how to change.
    Unsupported(Located<String>),
    /// A program the language accepts and [`run`] does not compile yet: a gap in the compiler.
    Gap(Located<String>),
}

impl From<Located<String>> for Refusal {
    fn from(error: Located<String>) -> Self {
        Refusal::Unsupported(error)
    }
}

/// Compile transaction blocks and their cells into guarded histories and commit records.
/// The components of a product cell have separate histories in their cell's store.
///
/// `root_cells` holds the storage keys: the cells' binders, with each product cell replaced by
/// its component keys (`product_cells::split`).
pub fn run(expr: Expr, root_cells: &HashSet<Name>) -> Result<Expr, Refusal> {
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
fn compile_blocks(expr: Expr, root_cells: &HashSet<Name>) -> Result<Expr, Refusal> {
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
        .with_related(statement, "the block reaches it through this")
        .into());
    }
    // Over the tree before its blocks become requests, which leaves each block's body outside it.
    let declared = Declared::of(&expr);
    // Keys are ordered as their variables are declared: a store's keys, and each site's.
    let order = declaration_order(&expr, root_cells);
    let domains = CellDomains::of(&expr, root_cells);
    let stages::Staged {
        expr: stripped,
        mut sites,
    } = stages::run(expr, root_cells, &domains)?;
    // Every `Begin` was consumed (made a request or unwrapped), and no transactional write
    // survives outside a block — a survivor is a write requiring a `Transaction` no block
    // supplies, which inference refuses (`InferError::TransactionOutsideBlock`), and must never
    // silently become a shadowing `let` that hides committed values.
    assert!(
        !contains_begin(&stripped),
        "transact_phase: a `with begin():` block (`Begin`) survived staging"
    );
    assert!(
        !writes_any(&stripped, root_cells),
        "transact_phase: a `MutWrite` to a root cell survived staging — a write outside any \
         transaction, which inference should have refused"
    );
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
        let (writer, feeds, value) = build_writer(s, &key_init, &mut feed_counter, &declared);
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

    let out = splice_stores(stripped, &stores, &key_init);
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

/// The induction accumulators a loop body writes: every `MutWrite` target that is not a root
/// cell, a write inside a `with begin():` block included. A loop that writes one orders its
/// blocks' transactions by position ([`WriterSite`]'s `ordered`).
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

/// Refuse a site, a `with begin():` block that reads or writes a root cell ([`is_site`]), that
/// staging does not key on the loops around it: one under a lambda other than a comprehension's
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

/// Refuse a `with begin():` block an exception escapes ([`TypedExprNode::Begin`]'s
/// `commits_on`) where the abort is not compiled: one that writes a variable that is not
/// transactional, and one that mentions no root cell but sends output. The first's
/// induction writes leave the block onto the enclosing loop, where staging moves them, and the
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

/// Reject an **induction-only transaction**: a `with begin():` block that writes
/// an induction accumulator (`Mut(…)`, non-`Txn`) but no root cell.
///
/// Such a transaction provides no atomicity — its only effect is an induction write
/// that staging would move onto the enclosing loop anyway,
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

/// Refuse a **guarded** induction write inside a `with begin():` block —
/// `mutable variable := …; if p: cnt += 1`, where `cnt` is an induction accumulator, not a
/// root cell.
///
/// Staging moves a block's unguarded writes of variables that are not cells out of the
/// block (`stages::Cx::split_block`). A write nested inside a statement-`Case` (an `if`)
/// stays in the block. There, its target is outside [`WriterWalk`]'s `allowed_writes`,
/// which holds only the root cells, so its value would be dropped from the decision
/// record. The language accepts the write, so the caller refuses it as a compiler gap
/// before the phase runs.
pub fn check_no_guarded_induction_write_in_txn(
    expr: &Expr,
    root_cells: &HashSet<Name>,
) -> Result<(), Located<String>> {
    if let TypedExprNode::Begin { body, .. } = &expr.node
        && let Some(name) = guarded_non_txn_write(body, root_cells, false)
    {
        return Err(Located::new(
            format!(
                "`{name}`, which is not a cell, is written under an `if` or a `match` arm \
                 inside a `with begin():` block, which the compiler does not stage yet"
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
        // A feed of a marked channel, or a write of a marked variable, reads neither.
        for n in crate::ccl::free_names::names(e, crate::ccl::free_names::READS_ONLY) {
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
            // A loop's item is an element of its source, and a channel holds what is fed to it:
            // a block's request reaches its writer's source through both.
            TypedExprNode::For { target, iter, .. } => Some((&target.name, &**iter)),
            TypedExprNode::Feed { name, value, .. } => Some((name, &**value)),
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
        for (what, e) in [("inputs depend", &s.source), ("body depends", &s.block)] {
            if let Some(k) = clash(&awaited_in(e, &marked), store) {
                return Err(Located::new(
                    format!(
                        "a `with begin():` block's {what} on `await_final({0})`, and the \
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
    declared: &Declared,
) -> (WriterSite, Vec<FeedSite>, Option<BlockValue>) {
    let value_ty = |k: &Name| {
        key_init
            .get(k)
            .map(|d| d.value_ty.clone())
            .expect("transact_phase: footprint key must be a mutable variable key")
    };
    let read_tys: Vec<Type> = site.read_keys.iter().map(value_ty).collect();
    let (_, item_ty) = fun_parts(&site.source.ty);
    // Seed the read-your-writes environment: each read key at its snapshot slot, the
    // item at the trailing one.
    let param = WriterParam::new(Name::fresh("__txp"), read_tys, item_ty);
    let mut env: HashMap<Name, Expr> = HashMap::new();
    for (i, rk) in site.read_keys.iter().enumerate() {
        env.insert(rk.clone(), param.snapshot(i));
    }
    env.insert(site.target.name.clone(), param.item());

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
            ordered: site.ordered,
            read_keys: site.read_keys,
            write_keys: site.write_keys,
            source: site.source,
            body,
        },
        feeds,
        site.value,
    )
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
/// That is an ordering argument rather than a construction, as is every placement here:
/// the level assignment and the nesting are two separate reasons a reference stays in
/// scope, and the shapes being built enforce neither. One post-condition covers both: the
/// placed tree may not have gained a free name. It is a release assert, because an escape
/// survives the strict typecheck and surfaces much later as an unrecognised variable in
/// op-conversion.
fn splice_stores(expr: Expr, stores: &[StorePlan], key_init: &HashMap<Name, MutVarDecl>) -> Expr {
    let free_before = free_names_in_value(&expr);
    // Statements carried into each store's body, in source order. Index `i` holds the
    // statements that ride inside `stores[i]`; level 0 keeps its place and is never
    // collected here.
    let mut carried: Vec<Vec<Expr>> = (0..stores.len()).map(|_| Vec::new()).collect();
    let placed = walk_spine(expr, stores, key_init, &mut carried);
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
    carried: &mut Vec<Vec<Expr>>,
) -> Expr {
    let all_keys = |name: &Name| stores.iter().any(|s| s.key_names.contains(name));
    match expr.node {
        // A variable-key declaration: dropped, its seed already captured in `key_init`.
        TypedExprNode::MutDecl { ref binding, .. } if all_keys(&binding.name) => {
            let TypedExprNode::MutDecl { body, .. } = expr.node else {
                unreachable!("matched a MutDecl")
            };
            walk_spine(*body, stores, key_init, carried)
        }
        TypedExprNode::MutDecl { .. }
        | TypedExprNode::Let { .. }
        | TypedExprNode::ExprStmt { .. } => {
            let mut node = expr;
            let body = take_spine_body(&mut node);
            match level_of(spine_value(&node), stores, carried) {
                Some(level) => {
                    carried[level].push(node);
                    walk_spine(body, stores, key_init, carried)
                }
                None => {
                    let inner = walk_spine(body, stores, key_init, carried);
                    relink_spine_body(node, inner)
                }
            }
        }
        // The tail: close the stores from the inside out, each over its own carried
        // statements.
        _ => {
            let mut inner = expr;
            for (i, store) in stores.iter().enumerate().rev() {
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
            inner
        }
    }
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
            source: unit.duplicate(),
            block: unit,
            footprint: crate::ccl::capabilities::Capabilities::none(),
            additional_accesses: crate::ccl::capabilities::Capabilities::none(),
            read_keys: read_keys.iter().map(|n| (*n).clone()).collect(),
            write_keys: write_keys.iter().map(|n| (*n).clone()).collect(),
            ordered: false,
            value: None,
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
}
