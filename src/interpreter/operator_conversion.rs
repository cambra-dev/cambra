use crate::ccl::RecordEntry;
use crate::ccl::infer::solver::Closed;
use crate::ccl::{F_ENTRY_ACCESSES, Label};
use crate::interpreter::commit_operator::StoreOutput;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
use bit_set::BitSet;
use log::trace;
use smol_str::SmolStr;
use std::sync::PoisonError;

use crate::{
    ccl::{
        AggregateKind, Builtin, Expr, FieldKey, Lit, Name, ProjKey, Reading, TagMap, TransactKey,
        Type, TypedExprNode, WriterSite,
        ccl_utils::strip_refinements,
        ccl_utils::{free_names, is_trivially_true_predicate},
        content_hash::{ContentHash, content_hash},
        diff::Diff,
        provenance::NodeId,
        symbolic::symbolic,
    },
    interpreter::{
        BaseType,
        BinOpKind as InterpreterBinOp,
        CurryLevel,
        DataSourceDomainExtentImpl,
        Extent,
        FuncBinding,
        FunctionDef,
        Position,
        Predicate,
        Tile,
        UnaryOpKind,
        Value,
        binop_output_extent,
        // The runtime commit engine. Its `TransactWriter` is the *operator*
        // (aliased `CommitWriter` to avoid clashing with the CCL `TransactWriter`
        // node field imported from `ccl` above).
        commit_operator::{
            CommitOperator, InductionDriver, InductionStore, MapProjection, StoreDenseRead,
            StoreFinalRead, TransactDriver, TransactWriter as CommitWriter, TransactionReplies,
            full_store_tiling, nested_engines_tiling, store_frontier, store_value_now,
        },
        operator_graph::{record_kept_operators, record_sink},
        scalar_expr,
        tile_operators::{
            Aggregate, CheckedLookup, Constant, Converse, CycleSlot, ExtractAggregate,
            ExtractFinal, FanOut, Filter, FlattenTupleDomain, IterateExtent, Lookup, MakeRecord,
            MapAggregate, MapDomain, MapExtractAggregate, MapResult, MapResultToConst,
            MapResultToConstMode, MapResultWithSource, MaterializeValue, Memo, PermuteRecordDomain,
            Product, ReadingSource, Readings, Restrict, SelectField, SlotReader, TileOperator,
            Tiling, Uncurry, UnionOperator, VariantIs, VariantProject, VariantWrap, Version,
            zip_arms_at, zip_arms_named_at,
        },
        tuple_field,
        uint_of_row,
    },
    util::ScopeStack,
};
use std::sync::RwLock;
use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

/// Converts a λ-eliminated CCL expression into an operator graph.
///
/// The expression must be in point-free (λ-free) form, as produced by
/// [`crate::ccl::lambda_elim::run`].
///
/// Additionally, the expression must be composed of the following structures:
///
/// - Scalars:
///   - Constants, tuples of scalars, and applications of functions to scalars are allowed
///   - function ▷ aggregation
/// - Functions:
///   - List literals
///   - Data sources
///   - Scalar-function-typed built-ins: binops, unops, projections
///   - scalar ▷ const
///   - zip of n functions
///   - Compose chains of other functions
///   - Applications of uncurry, map_domain, and converse
/// - Let-bindings of the above
///  
/// For converting to operators, scalars and application of functions to scalars are turned into a dag
/// of Constant, MapResult, and MakeRecord operators.  Functions can only be combined via composition
/// and zip, and every function is lifted over a domain with a Map-style operator (MapResult,
/// MapResultToConst, or MapResultWithSource). The input to each lifted function is carried through
/// conversion as the `input` argument.  Iteration is never inserted implicitly here — every
/// iteration site is explicitly marked by a chain-head `Apply(predicate, Builtin::Iterate)`
/// emitted by [`crate::ccl::planning`]'s `insert_iterate_markers` pass (plus zero or more
/// `Apply(p, Builtin::Restrict)` mid-chain filters, one per refinement).  This module compiles
/// `Iterate` to an `IterateExtent` tile (plus a `Restrict` filter when the predicate is
/// non-trivial) and `Restrict` to a `Restrict` tile over the upstream input.  An arm that needs
/// an upstream input and is reached without one returns `ConversionError::Unsupported`, through
/// `expect_input` or, for a list literal and a nested `Transact`, the arm's own check: a planner
/// bug, not a user error.
/// Let-bindings are compiled by converting the bound expression to an operator, memoising it, and
/// pushing a FanOut into the scope to share it between uses.
///
/// `curry` has no arm. The projecting inner comprehension over a group produces one
/// and is discharged before this pass, by the exponential-eta rule in
/// [`crate::ccl::simplify`]. A `curry` that survives — from a curried function the
/// program never fully applies — reaches the catch-all `Apply` arm and errors there;
/// see `src/ccl/design/optimization.md`, "Limitations". What is missing is the
/// combinator rather than the shape: a curried data function is a tiling
/// (`DataFunction`), which planning's group-by rewrite builds from `converse`. A
/// curried *compute* function has no counterpart, and the kind is why — a tile
/// carries values, not closures, and a compute function has no data behind it to
/// materialize.
///
/// Currently unsupported:
/// - Recursion
pub fn convert_to_operators(
    expr: &Expr,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    [ctx.reading_a_source] = nodes_reaching(expr, [reads_a_source]);
    ctx.prepare_clocks(expr)?;
    let op = convert_root(expr, ctx)?;
    // A pure program has one synthetic output, so its sink belongs to the
    // expression that produced it — the program root.
    {
        let _scope = crate::ccl::provenance::converting(expr.node_id());
        record_sink("main");
    }
    Ok(op)
}

/// One compiled operator per program output.
pub type OutputOperators = Vec<(SmolStr, Arc<dyn TileOperator>)>;

/// The program's value: its top-level bindings, then the value they are bound over, which the
/// main output reads ([`OpConversionContext::bind_output`]).
fn convert_root(
    expr: &Expr,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    match &expr.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            let mut scope = ctx.enter_scope();
            compile_let_binding(expr.node_id(), binding, bound_expr, None, &mut scope)?;
            convert_root(body, &mut scope)
        }
        _ => ctx.bind_output(expr),
    }
}

/// Compile a `Let`'s bound expression into the innermost scope, shared by both
/// conversion entry points, and return the input its body is converted with.
///
/// Extracted because both entry points need it and a duplicate of it is how the
/// second copy goes stale — the record-fields entry point had its own copy, and
/// that copy's operators were minted with no recording open.
///
/// The recording is opened here rather than left to the caller for the same
/// reason: `convert_impl` has a frame for the enclosing `Let` and the
/// record-fields walk has none, so putting it in the shared path makes the
/// invariant hold whoever calls.
///
/// The caller enters the scope, because the body is converted in it.
fn compile_let_binding(
    let_id: NodeId,
    binding: &crate::ccl::TypedBinding,
    bound_expr: &Expr,
    input: Option<Arc<dyn TileOperator>>,
    ctx: &mut OpConversionContext,
) -> Result<Option<Arc<dyn TileOperator>>, ConversionError> {
    let _scope = crate::ccl::provenance::converting(let_id);

    // `let __hist = Transact{…}`: build the shared store once and register it
    // under the binding's name; the reads (`__hist.k`) project keys off it.
    // `__hist` is never a plain `Var` use, so it binds no scope entry. The check
    // precedes the fan because a store consumes no input, so fanning first would
    // hand the body a slot where it expects the original operator.
    if let TypedExprNode::Transact {
        keys,
        writers,
        domain,
        parameter,
    } = &bound_expr.node
    {
        // A **nested** `Transact`'s components all take the enclosing body's parameter, so
        // it consumes that body's input rather than owning a source of its own: one
        // slot feeds the `Transact`, the other carries on to the body that reads it.
        if parameter.is_some() {
            let Some(input) = input else {
                return Err(ConversionError::Unsupported(
                    "a nested `Transact` has no enclosing input to run against — its source, \
                     seed and body are all morphisms of the enclosing body's parameter"
                        .to_string(),
                ));
            };
            // Memoized, as every shared computed input is: a `FanOut` passes each slot's
            // pull to its input, and this input is the enclosing drive, which every reader
            // of the `Transact` pulls once per lap.
            let fan = Arc::new(FanOut::new(Arc::new(Memo::new(input))));
            ctx.bind_nested_store(&binding.name, bound_expr, keys, writers, fan.slot())?;
            return Ok(Some(fan.slot()));
        }
        ctx.bind_store(&binding.name, bound_expr, keys, writers, domain)?;
        return Ok(input);
    }

    let (bound_input, body_input) = match input {
        Some(input) => {
            let fan_out = Arc::new(FanOut::new(input));
            (Some(fan_out.slot()), Some(fan_out.slot()))
        }
        None => (None, None),
    };
    ctx.bind_let(&binding.name, bound_expr, bound_input)?;
    Ok(body_input)
}

/// Compile a `Let* Record{…}` tree into one operator per output, sharing scope
/// (and thus the [`FanOut`]/[`Memo`] handles for upstream `Let` bindings) across
/// every output.
///
/// Used by [`crate::ccl::context::compile_program`] when the program binds a
/// sink: every output's operator subgraph branches off the same memoised
/// upstream operators rather than each sink re-compiling the shared prefix into
/// a fresh, independent subgraph.
///
/// The expression must consist of zero or more `Let` bindings followed by an
/// [`Record`](TypedExprNode::Record); any other shape returns
/// [`ConversionError::Unsupported`].
pub fn convert_outputs_to_operators(
    expr: &Expr,
    ctx: &mut OpConversionContext,
) -> Result<OutputOperators, ConversionError> {
    [ctx.reading_a_source] = nodes_reaching(expr, [reads_a_source]);
    ctx.prepare_clocks(expr)?;
    convert_outputs(expr, ctx)
}

/// [`convert_outputs_to_operators`] past its walk of the whole tree.
fn convert_outputs(
    expr: &Expr,
    ctx: &mut OpConversionContext,
) -> Result<OutputOperators, ConversionError> {
    match &expr.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            let mut scope = ctx.enter_scope();
            // No surrounding iteration here — this entry point compiles a
            // `Let* Record` chain from the top — so every binding is free.
            compile_let_binding(expr.node_id(), binding, bound_expr, None, &mut scope)?;
            convert_outputs(body, &mut scope)
        }
        TypedExprNode::Record(outs) => outs
            .iter()
            .map(
                |RecordEntry {
                     label: name,
                     value: elt,
                     ..
                 }| {
                    let op = ctx.bind_output(elt)?;
                    // The sink is the program's output boundary, so it belongs to the
                    // output expression rather than to the record or the program root.
                    let _scope = crate::ccl::provenance::converting(elt.node_id());
                    // An output is named as its author reads the sink, `a::out` for a
                    // run's, which is how the sink registry keys it.
                    let name = SmolStr::from(name.to_string());
                    record_sink(&name);
                    Ok((name, op))
                },
            )
            .collect(),
        other => Err(ConversionError::Unsupported(format!(
            "convert_outputs_to_operators: expected Let* Record, got {other:?}"
        ))),
    }
}

/// Errors that can occur during CCL → operator-graph compilation.
#[derive(Debug, Clone, PartialEq)]
pub enum ConversionError {
    /// The CCL node or construct is not yet supported by this compilation pass.
    Unsupported(String),
    /// A type-level inconsistency was detected.
    TypeError(String),
}

// ---------------------------------------------------------------------------
// Context types
// ---------------------------------------------------------------------------

/// Whether a let-bound name was bound *inside* an iteration scope (its op
/// already varies in lockstep with the surrounding stream — read it
/// through) or *outside* one (it's a free function — apply it via
/// `MapResult` at each use site).
///
/// The distinction is made structurally at bind time: a `Let` compiled
/// with `Some(input)` is iteration-aligned; one compiled with `None` is
/// free.  Op-conversion stores this with the binding so that
/// [`TypedExprNode::Var`] lookups don't have to re-derive it from
/// tile-domain comparison at use sites.
///
/// **Which** iteration a binding is aligned to is [`LetBinding::depth`], not this. This
/// says only whether it was compiled with an input at all, which is what decides between
/// reading it and applying it pointwise; a binding read deeper than it was made is lifted
/// per level rather than read through
/// ([`lift_into_iteration`], [`OpConversionContext::iterations`]).
///
/// ```python
/// for x in xs:
///     a = x * 2          # aligned to the outer iteration
///     for y in ys:
///         z = a + y      # read inside the inner one
/// ```
///
/// `a`'s tile is keyed by the outer iteration's positions and the reference runs over the
/// inner one's, so it is spread over the keys beneath each of its rows before being read.
/// The depth suffices in place of an iteration identity because loops nest linearly and a
/// binding made inside a loop body leaves scope with it, so two iterations at one depth
/// never have a binding in common.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BindingKind {
    /// The binding's op was compiled with an input stream — its tile-domain
    /// matches the surrounding iteration.  References inside that
    /// iteration compile as passthrough (return the FanOut slot
    /// directly).
    Aligned,
    /// The binding's op was compiled without an input — it's a free
    /// function.  References under an iteration compile as
    /// `MapResult(input, op)` to apply it pointwise.
    Free,
}

/// Which engine backs a transactional store, and so how each per-variable read
/// projects it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum StoreReadKind {
    /// A transaction driver reads a snapshot. Replies are keyed by source item.
    Commit,
    /// An induction store backed by an [`InductionStore`] over a [`Tile::Store`]
    /// changelog: a `__hist.k` read is a [`StoreDenseRead`] folding the changelog at every
    /// position the store decided into the dense history `D ⇀ V`, which a co-iterated read
    /// consumes. The trailing read samples the store instead ([`StoreFinalRead`]).
    InductionChangelog,
    /// A **nested** induction store: the recurrence of an inner loop, run once per
    /// position of the loop around it, as one store per enclosing position. A read is one inner
    /// history per enclosing position, which is what the enclosing body consumes it as.
    NestedInductionChangelog,
}

/// How to read one key (variable) of a transactional store. The trailing read of a key
/// (`final_read` → `StoreFinalRead`) is expressed in the CCL, not here.
#[derive(Clone)]
struct KeyReadInfo {
    /// Whether the key's value **carries forward** across positions that do not write
    /// it — an accumulator, as against a reply tap, which is a per-position event.
    ///
    /// Separate from `carried`, because a **nested** accumulator carries forward like any
    /// other but is handed across versions by the enclosing store rather than by its own.
    /// This is about the fold within a run, `carried` about identity between runs.
    carry_forward: bool,
    /// What identifies this variable across versions, or `None` for a key no version
    /// hands on: a reply tap, and a nested accumulator, whose value the enclosing store
    /// carries.
    ///
    /// Distinct from `runtime_key`, which labels the variable inside *this*
    /// store's record and is the user's spelling alone: a spelling is unique per
    /// record, and an identity has to be unique per program. Assigned by the walk
    /// the guard also reads ([`state_identities`]).
    carried: Option<VarPath>,
    /// The component this key supplies where the carried variable is a product cell.
    cell_part: Option<ProjKey>,
    /// The runtime key the variable's value lives under in the commit store map
    /// (`commit` stores only; `Value::Unit` for induction stores).
    runtime_key: Value,
    /// The extent of one cell or accumulator value.
    value_extent: Extent,
    /// A transaction reply collection keyed by the original source item.
    by_item: Option<ReplyOutput>,
    /// Whether the variable's declared type mentions a nominal type, whose value no
    /// reload carries over yet ([`StateConflict::NominalState`]). Read only for a
    /// `carried` key.
    holds_nominal: bool,
}

/// Feedback uses a weak store edge. External readers share an item-domain fan
/// so a successor inherits its own exact guard, even while a sibling holds rows.
#[derive(Clone)]
struct ReplyOutput {
    readers: Arc<FanOut>,
}

fn carried_extent(keys: &[&KeyReadInfo]) -> Extent {
    match keys {
        [key] if key.cell_part.is_none() => key.value_extent.clone(),
        parts => Extent::Record(
            parts
                .iter()
                .map(|key| {
                    (
                        key.cell_part
                            .as_ref()
                            .expect("a split cell has component keys")
                            .runtime_key(),
                        key.value_extent.clone(),
                    )
                })
                .collect(),
        ),
    }
}

fn carried_value(tile: &Tile, keys: &[&KeyReadInfo]) -> Option<Value> {
    match keys {
        [key] if key.cell_part.is_none() => store_value_now(tile, &key.runtime_key),
        parts => parts
            .iter()
            .map(|key| {
                let component = key
                    .cell_part
                    .as_ref()
                    .expect("a split cell has component keys");
                Some((
                    component.runtime_key(),
                    store_value_now(tile, &key.runtime_key)?,
                ))
            })
            .collect::<Option<_>>()
            .map(Value::Record),
    }
}

impl StoreReadInfo {
    /// This store's keys that carry state, each with the identity it carries it
    /// under.
    fn carried_keys(&self) -> impl Iterator<Item = (&VarPath, &KeyReadInfo)> {
        self.keys
            .values()
            .filter_map(|k| k.carried.as_ref().map(|path| (path, k)))
    }

    fn carried_variables(&self) -> HashMap<&VarPath, Vec<&KeyReadInfo>> {
        let mut variables: HashMap<_, Vec<_>> = HashMap::new();
        for (path, key) in self.carried_keys() {
            variables.entry(path).or_default().push(key);
        }
        variables
    }
}

/// The store and reply outputs registered under a `__hist` binder.
#[derive(Clone)]
struct StoreReadInfo {
    date_commits: Arc<std::sync::atomic::AtomicBool>,
    /// The [`content_hash`] of the `Transact` node this store was built from, in
    /// the version that built it. Compared against the next version's sites to
    /// tell an edited site from one whose state has moved — see [`site_moved`].
    site: ContentHash,
    /// Drivers, induction histories and settled reads share the store fan.
    /// Each transaction reply has its own fan in [`ReplyOutput`].
    fan: Arc<FanOut>,
    /// Per-variable read info, keyed by the variable's [`Name::field_key`].
    keys: HashMap<Label, KeyReadInfo>,
    /// Which engine backs the store (selects the read projection).
    kind: StoreReadKind,
}

/// Each observable realm is a group of logical stores sharing a physical clock.
/// The binding graph gives both feedback edges and transitive reload dependencies.
#[derive(Default)]
struct ClockPlan<'a> {
    realms: Vec<(&'a Type, Vec<&'a Expr>)>,
    observed: Vec<Type>,
    definitions: HashMap<Name, &'a Expr>,
}
impl<'a> ClockPlan<'a> {
    fn collect(&mut self, e: &'a Expr) {
        match &e.node {
            TypedExprNode::Let {
                binding,
                bound_expr,
                ..
            } => {
                self.definitions.insert(binding.name.clone(), bound_expr);
            }
            TypedExprNode::Transact {
                domain,
                parameter: None,
                ..
            } if domain.is_txn() => {
                if let Some((_, stores)) = self.realms.iter_mut().find(|(d, _)| *d == domain) {
                    stores.push(e);
                } else {
                    self.realms.push((domain, vec![e]));
                }
            }
            TypedExprNode::Apply { argument, function }
                if matches!(
                    as_builtin(function),
                    Some(
                        Builtin::HistoryRead
                            | Builtin::EditHistoryRead(_)
                            | Builtin::MapTransitionsRead
                    )
                ) =>
            {
                let component = match &argument.node {
                    TypedExprNode::Tuple(parts) => &parts[0],
                    _ => argument,
                };
                self.observed.push(
                    component
                        .ty
                        .domain()
                        .expect("a history observes a transaction stream"),
                );
            }
            _ => {}
        }
        e.walk_children(|child| self.collect(child));
    }

    fn of(expr: &'a Expr) -> Self {
        let mut plan = Self::default();
        plan.collect(expr);
        plan
    }

    /// A position allocator has a single lifetime. Keep its owner only as a unit,
    /// and only if the same writers still consume the same bindings. A fan shared
    /// across old stores must not keep a removed writer alive.
    fn retained(
        &self,
        predecessor: &OperatorMap,
        correspondence: &Correspondence,
    ) -> HashMap<NodeId, usize> {
        let mut retained = HashMap::new();
        if predecessor.entries.is_empty() {
            return retained;
        }
        let mut sizes = HashMap::<usize, usize>::new();
        for store in predecessor.stores() {
            *sizes.entry(store.fan.id()).or_default() += 1;
        }
        for (domain, stores) in &self.realms {
            let size = if self.observed.contains(domain) {
                stores.len()
            } else {
                1
            };
            for group in stores.chunks(size) {
                let mut owners = HashSet::new();
                let mut inputs = HashSet::new();
                if group.iter().all(|e| {
                    let Some(entry) = correspondence
                        .previous(e.node_id())
                        .and_then(|id| predecessor.entries.get(&id))
                    else {
                        return false;
                    };
                    let Recorded::Store(store) = entry else {
                        return false;
                    };
                    let id = store.fan.id();
                    owners.insert(id);
                    self.inputs(e, &mut inputs);
                    owners.len() == 1 && sizes[&id] == size && !store.fan.released_in_full()
                }) && inputs
                    .into_iter()
                    .all(|id| correspondence.previous(id).is_some())
                {
                    let owner = owners.into_iter().next().expect("nonempty clock");
                    for store in group {
                        retained.insert(store.node_id(), owner);
                    }
                }
            }
        }
        retained
    }
    fn inputs(&self, e: &Expr, seen: &mut HashSet<NodeId>) {
        if !seen.insert(e.node_id()) {
            return;
        }
        if let TypedExprNode::Var(name) = &e.node
            && let Some(bound) = self.definitions.get(name)
        {
            self.inputs(bound, seen);
        }
        e.walk_children(|child| self.inputs(child, seen));
    }
}

/// Compilation context for tile compilation.
///
/// Bundles the variable scope stack with the data-source registry needed to
/// resolve [`Type::DataSource`] names to [`Extent::DataSourceDomain`] extents
/// at compile time.
#[derive(Default)]
pub struct OpConversionContext {
    /// Stores waiting to fill their seed and writer slots, in scope order.
    clocks: HashMap<NodeId, (CommitClock, CommitLayout)>,
    /// Physical owners whose whole input graph survives the handover.
    kept_clocks: HashMap<NodeId, usize>,
    /// A read on a path to its own owner needs a weak fan slot.
    feedback: HashSet<(usize, NodeId)>,
    /// The level the node being converted sits at: how many levels of its input are the
    /// iteration it is lifted over, rather than part of the element it takes. The AST
    /// around the node sets it and no tiling is read for it
    /// (`src/interpreter/design-operators.md`, "The level a node is converted at").
    /// `None` until a root sets it; see [`Self::level`].
    level: Option<CurryLevel>,
    /// Variable bindings in scope, innermost scope last.  Each binding
    /// carries a [`BindingKind`] so [`TypedExprNode::Var`] lookups can
    /// dispatch on it without inspecting tile-level types.
    scopes: ScopeStack<Name, LetBinding>,
    /// What the version this one replaces left behind, to be kept where the
    /// computation is unchanged. Consulted at every `Let` binding
    /// ([`bind_let`](Self::bind_let)), every store
    /// ([`bind_store`](Self::bind_store)) and every iteration input
    /// ([`iteration_input`](Self::iteration_input)); empty for a program's first
    /// compilation.
    offer: Offer,
    /// The fan-outs the offer held, kept past [`release_offer`](Self::release_offer) without
    /// keeping them alive, so the handover settles on each that another branch still holds
    /// ([`FanOut::settle_handover`]).
    offered: Vec<std::sync::Weak<FanOut>>,
    /// The version the offer was a graph of, held past [`release_offer`](Self::release_offer)
    /// until the handover settles, so its reader names stay in the fan-outs while the
    /// replacements subscribe and look their predecessors up by them
    /// ([`FanOut::alias_readers`]). `None` outside a handover.
    offered_version: Option<Version>,
    /// What this compilation binds, for the branch that runs it and the version
    /// that replaces it.
    operator_map: OperatorMap,
    /// Where each node of the tree being converted stood in the version this one
    /// replaces. Empty for a program's first compilation, which keeps nothing.
    correspondence: Correspondence,
    /// The bindings this compilation built rather than kept, by binder name.
    ///
    /// What makes reuse hereditary. A term is eligible for reuse only when none
    /// of the names free in it is here, so a kept operator is never left reading
    /// a subgraph this compilation rebuilt. The node correspondence cannot answer
    /// this on its own: it matches a term's free variables by spelling, so an
    /// unchanged term can read a binding that changed.
    ///
    /// A binding is in here whenever its operator is new, which covers more than
    /// an edited term: a binding under an iteration is always rebuilt, and so is
    /// one the previous version did not have.
    rebuilt: HashSet<Name>,
    /// How much of the previous version's graph this compilation kept.
    reuse: ReuseTally,
    /// Maps source names to their runtime [`DataSourceDomainExtentImpl`].
    sources: HashMap<String, Arc<RwLock<dyn DataSourceDomainExtentImpl>>>,
    /// Every mutable variable's identity, by the `Transact` node that declares
    /// it, from [`state_identities`] over the tree about to be converted.
    /// Installed by [`set_var_paths`](Self::set_var_paths) before conversion
    /// begins; empty for a context converting no `Transact`.
    var_paths: HashMap<NodeId, Vec<VarPath>>,
    /// The value each `@LoadFrom(x)` site of that tree reads, by the node that
    /// reads it, resolved against what the retired version held
    /// ([`Offer::mutable_state`]). Installed by the same call, and empty
    /// for a first compilation — which is why a version containing one is
    /// refused there rather than converted.
    load_from_values: HashMap<NodeId, Value>,
    /// The nodes of that tree a fresh compilation would not reproduce
    /// ([`reads_a_source`]). Installed by the same call, because both answer
    /// about the tree rather than about the compilation.
    unrecomputable: HashSet<NodeId>,
    /// The source of each reading site's values ([`Self::reading_source`]).
    readings: HashMap<std::rc::Rc<crate::ccl::site::Site>, Arc<RwLock<ReadingSource>>>,
    /// A reading inside the body must keep its value across retries of the same item.
    in_attempts: bool,
    /// The nodes of the tree being converted whose value comes from a data source, through the
    /// bindings between ([`nodes_reaching`]), on every compilation: an output reading one is a
    /// reuse boundary ([`bind_output`](Self::bind_output)).
    reading_a_source: HashSet<NodeId>,
    /// The nodes of that tree whose value comes from a `@LoadFrom`
    /// ([`is_a_load`]). Off the same [`nodes_reaching`] walk as the field above,
    /// and read where a store decides whether its seed summarizes positions.
    load_from_derived: HashSet<NodeId>,
    /// Transactional stores in scope, keyed by their `__hist` binder. A
    /// `let __hist = Transact{…}` builds the shared store once and mutable variables
    /// it here; each variable read `__hist.k` projects key `k` off the shared
    /// store fan (see [`StoreReadInfo`]). Names are α-unique, so a flat
    /// (unscoped) map suffices.
    transactional_stores: HashMap<Name, StoreReadInfo>,
    /// How many iterations are open around the term being converted.
    ///
    /// A binding records it ([`LetBinding::depth`]) and a reference compares against it,
    /// which is what tells "aligned to *this* iteration" from "aligned to one outside it".
    /// A **depth** rather than an identity because loops nest linearly and a binding made
    /// inside a loop body leaves scope with it, so two iterations at one depth never have
    /// a binding in common. Only a nested `Transact` opens an iteration inside another
    /// ([`build_nested_induction_store`]), which is the one site that raises this.
    ///
    /// Each entry is what that iteration was opened over, which is what lifts a reference
    /// made under it ([`lift_into_iteration`]).
    iterations: Vec<OpenIteration>,
    /// How many key-narrowing steps ([`narrows_keys`](crate::ccl::simplify::narrows_keys)) of
    /// an enclosing chain stand between
    /// the term being converted and the input it is fed. A binding records it
    /// ([`LetBinding::narrowed`]); a reference made under more of them holds a subset of
    /// the binding's keys, so it reads the binding at those keys only.
    narrowed: usize,
}

/// A nested iteration open around the term being converted.
///
/// A binding made outside it is keyed by the enclosing positions, and a reference made
/// inside it runs over this `Transact`'s own. Lifting one to the other is pairing it with the
/// keys beneath each enclosing position, the construction that built this `Transact`'s pairs
/// with the binding in the enclosing parameter's place ([`lift_into_iteration`]).
#[derive(Clone)]
pub(crate) struct OpenIteration {
    /// The curried source: one inner collection per enclosing position, which is the keys a
    /// binding from outside is spread over.
    source: Arc<FanOut>,
    /// The level the iteration adds beneath its enclosing positions, which a lifted binding is
    /// paired at ([`Product::per_row_at`]).
    paired: CurryLevel,
}

/// The operator behind every node a compilation recorded one for: what a
/// branch's entry holds, and what [`handover`](Self::handover) offers the next
/// compilation.
///
/// It describes the running graph rather than the terms this compilation walked.
/// The two differ wherever a binding is kept, since keeping one does not walk the
/// bound term and so reaches no [`bind_store`](OpConversionContext::bind_store)
/// below it; [`keep_region`](OpConversionContext::keep_region) is what puts such
/// a store in the map anyway.
///
/// Every consumer reads it as the running graph:
/// [`live_state`](Self::live_state) takes a value off each store,
/// [`state_conflicts`](OpConversionContext::state_conflicts) guards each
/// variable, and the next compilation keeps from it.
///
/// A branch's entry holds one of these (`src/ccl/design/program-evolution.md`,
/// "The branch table"). Every [`Recorded`] holds its operator by `Arc`, so a
/// clone builds nothing and the two copies hold the same operators.
#[derive(Default, Clone)]
pub struct OperatorMap {
    /// What the graph holds, by the node it was built from.
    entries: HashMap<NodeId, Recorded>,
    /// The version this map is the graph of, which names its readers in the fan-outs they read
    /// ([`FanOut::slot_read_by`], [`FanOut::alias_readers`]). A clone shares it, so the version
    /// stays held while the branch running it or an offer of it holds a copy.
    version: Version,
}

/// What a compilation is offered by the version it replaces: that version's
/// operator map with every fan reopened, and the value each mutable variable
/// held at handover. Built only by [`OperatorMap::handover`].
#[derive(Default)]
pub struct Offer {
    operators: OperatorMap,
    /// The value each mutable variable hands to the variable that replaces it, by
    /// identity, read off the stores at handover.
    ///
    /// A value and nothing else. Where the recurrence had reached is a property
    /// of the input it was reading rather than of the variable, and the reload
    /// carries that input across itself
    /// ([`OpConversionContext::iteration_input`]), so a position travelling here
    /// would be a second, independently-derived answer to a question the graph
    /// already answers.
    mutable_state: HashMap<VarPath, Value>,
}

impl OperatorMap {
    /// Offer these operators to the next compilation: every fan reopened, and
    /// the value each mutable variable holds read off its store.
    ///
    /// Reopens every fan first. A fan closes when its subscribers go, and the
    /// reloaded branch's are about to; a carried-forward one has to be open for
    /// the replacement to subscribe to it. Reopening drops dead slots and resets
    /// the fan's `inspect` bookkeeping ([`FanOut::reopen`]); a live slot, such as
    /// one another branch still subscribes, keeps its subscription and its
    /// guard. The map lists the same operators afterwards.
    ///
    /// Hands on every entry, including ones whose subscribers released them in
    /// full. Those can no longer produce, so a binding standing behind one is
    /// rebuilt where its term is recomputable
    /// ([`bind_let`](OpConversionContext::bind_let)), but the value a store's
    /// variables hand on is still readable off its fan and the progress a
    /// recurrence continues from is still recorded on it.
    ///
    /// By reference, because the map offered to branch-and-reload is the
    /// parent's, which stays the parent's.
    pub fn handover(&self) -> Offer {
        for fan in self.operators() {
            fan.reopen();
        }
        Offer {
            operators: self.clone(),
            mutable_state: self.live_state(),
        }
    }

    /// Every fan-out this map holds, one per operator however many nodes
    /// record it.
    ///
    /// What an entry holds: an operator is alive while some operator map lists
    /// it, which is what a branch's operator count and its sharing are counted
    /// over.
    pub fn operators(&self) -> Vec<Arc<FanOut>> {
        let mut out: Vec<Arc<FanOut>> = Vec::new();
        for entry in self.entries.values() {
            let mut add = |fan: &Arc<FanOut>| {
                if !out.iter().any(|held| Arc::ptr_eq(held, fan)) {
                    out.push(fan.clone());
                }
            };
            add(entry.fan());
            if let Recorded::Store(store) = entry {
                for output in store.keys.values().filter_map(|key| key.by_item.as_ref()) {
                    add(&output.readers);
                }
            }
        }
        out
    }

    /// The name of every data-source producer the operators this map holds
    /// registered ([`FanOut::source_producers`]).
    pub fn source_producers(&self) -> HashSet<String> {
        self.operators()
            .iter()
            .flat_map(|fan| fan.source_producers())
            .collect()
    }

    /// The value each mutable variable currently holds, by the identity state is
    /// carried under. Readable while the graph runs, so a replacement can be
    /// checked against what it would inherit.
    ///
    /// A store [`state_conflicts`](OpConversionContext::state_conflicts) treated
    /// as carryable is skipped here only when it holds nothing, because a store
    /// with a value that this drops is the one outcome the guard exists to
    /// prevent: the replacement reseeds from the init, the program carries on
    /// answering, and only the history is gone. So the absent cached tile is an
    /// assertion — a store's fan is always cyclic ([`FanOut::new_cyclic`]) and a
    /// cyclic fan always has one — while the two ways of holding nothing are
    /// ordinary cases: a store that has decided no position has no frontier, and
    /// a variable no position has written has no value at the frontier. Either
    /// way its replacement reads its init, which is what it would have read
    /// anyway.
    pub fn live_state(&self) -> HashMap<VarPath, Value> {
        let mut out: HashMap<VarPath, Value> = HashMap::new();
        for info in self.stores() {
            let Some(tile) = info.fan.cached_tile() else {
                debug_assert!(
                    false,
                    "a store's fan is cyclic, so it has a cached tile: {:?}",
                    info.keys.keys().collect::<Vec<_>>()
                );
                continue;
            };
            // What each variable *is*, which is its value at the decided frontier or
            // its seed where the store has decided nothing. A store that has run no
            // position still holds a value to hand on: its own init, or — for one
            // this version already resumed — the value the version before it left.
            for (path, keys) in info.carried_variables() {
                if let Some(value) = carried_value(&tile, &keys) {
                    let prior = out.insert(path.clone(), value);
                    debug_assert!(
                        prior.is_none(),
                        "{path} is declared by two stores, so the walk that assigns \
identities is not distinguishing them",
                    );
                }
            }
        }
        out
    }

    /// The extent the graph's store declares for `path`, which is what a value
    /// read off it is.
    fn declared_extent(&self, path: &VarPath) -> Option<Extent> {
        self.stores().find_map(|store| {
            let keys = store.carried_variables();
            keys.get(path).map(|keys| carried_extent(keys))
        })
    }

    /// Whether the variable at `path` is declared at a type that mentions a nominal type.
    fn holds_nominal(&self, path: &VarPath) -> bool {
        self.stores()
            .flat_map(StoreReadInfo::carried_keys)
            .any(|(p, key)| p == path && key.holds_nominal)
    }

    /// Every `Transact` store the graph holds. The handover is one map over all
    /// three reuse sites, and a store is the one entry a reader projects.
    fn stores(&self) -> impl Iterator<Item = &StoreReadInfo> {
        self.entries.values().filter_map(|e| match e {
            Recorded::Store(info) => Some(info),
            Recorded::Operator(_) => None,
        })
    }

    /// Every mutable variable the graph declares, by identity.
    ///
    /// What a name addresses, as against [`Self::live_state`], which is what
    /// a variable currently holds. The two differ for a store the running
    /// program never drove: it declares its variables and holds no value for
    /// them.
    ///
    /// Indices run dense per chain and spelling, which is what lets
    /// [`LoadFromSite::resolve`] read index `0` as declared-at-all and index `1`
    /// as declared-more-than-once. No one place establishes that:
    /// [`state_identities`] numbers a chain's declarations from `0` as it meets
    /// them, [`OpConversionContext::bind_store`] gives every key that walk
    /// addressed a [`KeyReadInfo`], and [`StoreReadInfo::carried_keys`] drops
    /// only reply taps, which the walk addresses none of. The three meet here,
    /// so the assertion is here.
    fn declared_paths(&self) -> HashSet<VarPath> {
        let paths: HashSet<VarPath> = self
            .stores()
            .flat_map(StoreReadInfo::carried_keys)
            .map(|(path, _)| path.clone())
            .collect();
        debug_assert!(
            paths.iter().all(|p| p.index == 0
                || paths.contains(&VarPath {
                    index: p.index - 1,
                    ..p.clone()
                })),
            "store positions run dense per scope and spelling"
        );
        paths
    }
}

/// Where each node of the tree being converted stood in the version it replaces.
///
/// A node is the identity an operator is kept under. Conversion records what it
/// built for a node under that node, and the next version looks its own nodes up
/// through this map — so an operator is kept exactly where the two versions'
/// trees correspond and the computation is unchanged.
///
/// Only [`Content::Same`](crate::ccl::diff::Content::Same) correspondences are
/// recorded, which is what makes one direction enough. A `Same` node's whole
/// subtree is `Same` (`src/ccl/design/diffing.md`, "The actionable form:
/// divergences and shared roots"), so a kept region's nodes stand one-for-one
/// against the previous version's and every node inside one can be looked up
/// here — see [`keep_region`](OpConversionContext::keep_region).
#[derive(Default)]
pub struct Correspondence {
    previous: HashMap<NodeId, NodeId>,
}

impl Correspondence {
    /// The unchanged correspondences of `diff`, whose `dst` is the tree about to
    /// be converted.
    fn of(diff: &Diff<'_>) -> Self {
        Self {
            previous: diff
                .shared()
                .map(|m| (m.dst.node_id(), m.src.node_id()))
                .collect(),
        }
    }

    /// The node `node` replaces, when the two versions compute the same thing
    /// there.
    fn previous(&self, node: NodeId) -> Option<NodeId> {
        self.previous.get(&node).copied()
    }
}

/// What the graph holds at one node.
///
/// One type for all three reuse sites, and a sum because a node is one thing or
/// the other: `bind_store` is reached exactly when the bound term is a
/// `Transact` and `bind_let` otherwise, so a store's reads and a bare operator
/// never both sit at a node. Two maps keyed the same way, one per site shape, is
/// what this replaces; they meant every traversal was written twice and every
/// field added to one had to be remembered for the other.
///
/// Keeping the entry keeps the whole subgraph under it. What that subgraph holds
/// is not recorded here: the region corresponds node-for-node, so
/// [`keep_region`](OpConversionContext::keep_region) finds it by walking the
/// tree.
#[derive(Clone)]
enum Recorded {
    /// A `Let` binding's operator, or a writer's iteration input.
    Operator(Arc<FanOut>),
    /// A `Transact` store, which every mutable-variable read projects.
    Store(StoreReadInfo),
}

impl Recorded {
    /// The fan-out every use of this node branches off. A store's is its own
    /// cyclic fan, which is why the two arms are not a fan plus a payload.
    fn fan(&self) -> &Arc<FanOut> {
        match self {
            Recorded::Operator(fan) => fan,
            Recorded::Store(info) => &info.fan,
        }
    }
}

/// What a recurrence iterates: the operator, and the first position it will
/// offer.
///
/// The two travel together because a position number means nothing without the
/// input it counts in. A drive told to start below what its input still offers
/// waits for an element that has gone; told to start above, it skips one nothing
/// has decided.
struct IterationInput {
    op: Arc<dyn TileOperator>,
    /// The last position a predecessor drive reached over this input, or `None`
    /// where it offers everything from the beginning. A drive resumes after it.
    resumed_after: Option<Position>,
    /// The positions a predecessor drive released over this input, exactly, or `None` where
    /// it offers everything from the beginning. A drive that finishes items out of order
    /// resumes from it rather than past a position.
    released: Option<Predicate>,
}

/// How much of the previous version's graph a compilation kept.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ReuseTally {
    /// Bindings, stores and iteration inputs taken from the previous version
    /// rather than built.
    pub kept: usize,
    /// Bindings, stores and iteration inputs bound in total.
    pub bound: usize,
}

/// One `Let` binding in scope during conversion.
pub(crate) struct LetBinding {
    /// The fan-out every use of the binding branches off.
    pub(crate) fan: Arc<FanOut>,
    /// Whether the binding was compiled inside an iteration scope.
    pub(crate) kind: BindingKind,
    /// **Which** iteration it was compiled inside, as a depth. A reference made deeper
    /// than this reads a tile keyed by an iteration it is not running over, so it is
    /// lifted rather than read through ([`BindingKind`]).
    pub(crate) depth: usize,
    /// How many key-narrowing steps stood above it
    /// ([`OpConversionContext::narrowed`](field@OpConversionContext::narrowed)).
    pub(crate) narrowed: usize,
    /// The curry level its values stand at, or `None` for a binding made before any root
    /// conversion set one. A reference converted deeper than this, after lifting through the
    /// iterations opened since, stands under a comprehension's map, a `strength_over` or a
    /// `curry_over`, and is lifted over the keys beneath each row ([`lift_into_level`]).
    pub(crate) level: Option<CurryLevel>,
}

/// RAII scope guard for [`OpConversionContext`].
///
/// Created by [`OpConversionContext::enter_scope`]; pops the innermost scope when
/// dropped. Implements [`std::ops::Deref`]/[`std::ops::DerefMut`] targeting
/// [`OpConversionContext`], so `&mut guard` coerces to `&mut OpConversionContext`.
pub(crate) struct OpConversionContextGuard<'a> {
    ctx: &'a mut OpConversionContext,
}

impl std::ops::Deref for OpConversionContextGuard<'_> {
    type Target = OpConversionContext;
    fn deref(&self) -> &OpConversionContext {
        self.ctx
    }
}

impl std::ops::DerefMut for OpConversionContextGuard<'_> {
    fn deref_mut(&mut self) -> &mut OpConversionContext {
        self.ctx
    }
}

impl Drop for OpConversionContextGuard<'_> {
    fn drop(&mut self) {
        self.ctx.scopes.pop_scope();
    }
}

impl OpConversionContext {
    /// Create a new empty context with no registered sources.
    pub fn new() -> Self {
        Self::default()
    }

    /// The level the node being converted sits at ([`Self::level`](field@Self::level)).
    fn level(&self) -> CurryLevel {
        self.level
            .expect("a root conversion sets the level before any node reads it")
    }

    /// Install what the tree about to be converted says about itself: the
    /// identities it declares, and which of its terms a rebuild would reproduce.
    ///
    /// Read off the tree once, before conversion, so a store is built under the
    /// identity the guard checked it against rather than under a second
    /// derivation of one, and so a rebuild is declined against the same reading
    /// of the tree the guard refused against.
    pub fn set_var_paths(&mut self, expr: &Expr) {
        let identities = state_identities(expr);
        self.var_paths = identities.variable_paths();
        self.load_from_values = identities.load_from_values(
            &self.offer.operators.declared_paths(),
            &self.offer.mutable_state,
        );
        [self.unrecomputable, self.load_from_derived] =
            nodes_reaching(expr, [reads_a_source, is_a_load]);
        self.readings.clear();
    }

    /// The source of `reading`'s site, which every copy of the call reads.
    fn reading_source(&mut self, reading: &Reading) -> Arc<RwLock<ReadingSource>> {
        let source = self
            .readings
            .entry(reading.site.clone())
            .or_insert_with(|| Arc::new(RwLock::new(ReadingSource::new(reading.kind))));
        assert_eq!(
            source.read().unwrap_or_else(PoisonError::into_inner).kind(),
            reading.kind,
            "one site is one call, of one kind of reading: {}",
            reading.site,
        );
        Arc::clone(source)
    }

    /// Install where each node of the tree about to be converted stood in the
    /// version it replaces, from the structural diff of the two trees.
    ///
    /// Conversion keeps an operator where the node it is converting corresponds
    /// to one the running graph was built from — see [`Correspondence`]. Called
    /// once, before conversion begins, and not at all for a first compilation.
    pub fn set_correspondence(&mut self, diff: &Diff<'_>) {
        self.correspondence = Correspondence::of(diff);
    }

    /// Register a data-source implementation under `name`.
    ///
    /// After registration, [`Type::DataSource`] resolves to
    /// [`Extent::DataSourceDomain`] in [`Self::extent_of`].
    pub fn register_source(
        &mut self,
        name: impl Into<String>,
        impl_: Arc<RwLock<dyn DataSourceDomainExtentImpl>>,
    ) {
        self.sources.insert(name.into(), impl_);
    }

    pub fn get_source(
        &self,
        name: &str,
    ) -> Result<Arc<RwLock<dyn DataSourceDomainExtentImpl>>, ConversionError> {
        self.sources
            .get(name)
            .cloned()
            .ok_or_else(|| ConversionError::TypeError(format!("Unknown data source: {name}")))
    }

    /// Enter a fresh lexical scope, returning a guard that pops it on drop.
    ///
    /// The guard dereferences to `OpConversionContext`, so it can be passed as
    /// `&mut OpConversionContext` to recursive compile functions.
    pub(crate) fn enter_scope(&mut self) -> OpConversionContextGuard<'_> {
        self.scopes.push_scope();
        OpConversionContextGuard { ctx: self }
    }

    /// Look up `name` from innermost scope outward.
    pub(crate) fn lookup(&self, name: &Name) -> Option<&LetBinding> {
        self.scopes.lookup(name)
    }

    /// Whether a fresh compilation of `term` reproduces the value it holds.
    ///
    /// Read off the walk [`set_var_paths`](Self::set_var_paths) runs, so the
    /// answer is the same one the guard checked this version against. Every term
    /// is recomputable outside a reload, since nothing has been released.
    fn recomputable(&self, term: &Expr) -> bool {
        !self.unrecomputable.contains(&term.node_id())
    }

    /// Compile `term`, a value an output reads, reusing the operator a previous version built for
    /// it where the two versions correspond and nothing it reads was rebuilt, as
    /// [`bind_let`](Self::bind_let) reuses a binding's.
    ///
    /// An output is a reuse boundary for the reason a binding is: what the operator under it holds
    /// may be all there is of what it computed. An operator inside, a [`Memo`] a zip's arms
    /// share among them, releases what its input supplied once it holds it, so a source keeps
    /// only what no retired producer had finished with, and a rebuild over it starts there. Keeping
    /// the output's operator keeps what it holds; rebuilding it would lose the positions it had
    /// taken. No [`Memo`] is interposed: one reader, the output, pulls it.
    fn bind_output(&mut self, term: &Expr) -> Result<Arc<dyn TileOperator>, ConversionError> {
        // A rebuild of a term that reads no source reproduces everything it held, so only one
        // that reads a source needs the fan-out a kept operator is handed on through.
        if !self.reading_a_source.contains(&term.node_id()) {
            return convert_impl(term, None, self);
        }
        let _scope = crate::ccl::provenance::converting(term.node_id());
        self.reuse.bound += 1;
        let correspondent = self
            .reads_only_kept(term)
            .then(|| self.correspondent(term))
            .flatten();
        let spent_but_rebuildable = correspondent
            .as_ref()
            .is_some_and(|e| e.fan().released_in_full() && self.recomputable(term));
        if let Some(entry) = correspondent
            && !spent_but_rebuildable
        {
            self.reuse.kept += 1;
            trace!("keeping operator for an output");
            self.keep_region(term, entry.fan());
            let fan = entry.fan().clone();
            self.record(term.node_id(), entry);
            return Ok(self.slot_read_by(&fan, term));
        }
        let op = convert_impl(term, None, self)?;
        let fan = Arc::new(FanOut::new(op));
        self.record(term.node_id(), Recorded::Operator(fan.clone()));
        Ok(self.slot_read_by(&fan, term))
    }

    /// Whether the operator behind `bound_expr` may be kept — that is, whether
    /// every binding it reads is still the previous version's.
    ///
    /// The correspondence says the term is unchanged, which is not enough on its
    /// own: a term's free variables are matched by spelling, so an unchanged term
    /// can read a binding this compilation rebuilt, and keeping the operator
    /// above it would leave it reading the retired version's subgraph.
    ///
    /// See [`rebuilt`](Self::rebuilt). Bindings are bound in dependency order, so
    /// checking the names free in one term is transitive: a binding that reads a
    /// rebuilt one is itself recorded as rebuilt.
    fn reads_only_kept(&self, bound_expr: &Expr) -> bool {
        self.rebuilt.is_empty()
            || free_names(bound_expr)
                .iter()
                .all(|name| !self.rebuilt.contains(name))
    }

    /// Register a **nested** `Transact`: the recurrence of an inner loop, run once per
    /// position of the loop around it.
    ///
    /// Takes the enclosing body's input, because that is what its components are
    /// morphisms of — the seed is where the enclosing accumulator had got to, the source
    /// is one collection per enclosing position, and the body reads whatever it needs
    /// from the enclosing position as a slot.
    fn bind_nested_store(
        &mut self,
        name: &Name,
        bound_expr: &Expr,
        keys: &[TransactKey],
        writers: &[WriterSite],
        enclosing_input: Arc<dyn TileOperator>,
    ) -> Result<(), ConversionError> {
        let [w] = writers else {
            return Err(ConversionError::Unsupported(format!(
                "a nested `Transact` has exactly one writer (recognition folds a conditional \
                 write to one), got {}",
                writers.len()
            )));
        };
        // Not reused across versions and not recorded under the node: a nested `Transact`
        // is rebuilt with the enclosing body it is a morphism of, and the *enclosing*
        // store is what hands its variables on ([`live_state`](Self::live_state) reads
        // that one). Registering it here is only so `__hist.k` inside the enclosing body
        // resolves to it.
        let info = StoreReadInfo {
            site: content_hash(bound_expr),
            ..build_nested_induction_store(keys, w, bound_expr, enclosing_input, self)?
        };
        self.transactional_stores.insert(name.clone(), info);
        Ok(())
    }

    /// When a realm exposes a history, every transaction in the realm contributes to its
    /// positions. Allocate their common owner before binding the first logical store.
    fn prepare_clocks(&mut self, expr: &Expr) -> Result<(), ConversionError> {
        let plan = ClockPlan::of(expr);
        self.kept_clocks = plan.retained(&self.offer.operators, &self.correspondence);
        for (domain, stores) in &plan.realms {
            if stores.len() < 2
                || !plan.observed.contains(domain)
                || self.kept_clocks.contains_key(&stores[0].node_id())
            {
                continue;
            }
            let _scope = crate::ccl::provenance::converting(stores[0].node_id());
            let mut inputs = CommitInputs::default();
            let mut layouts = Vec::new();
            for store in stores {
                let TypedExprNode::Transact { keys, writers, .. } = &store.node else {
                    unreachable!()
                };
                layouts.push(reserve_store(
                    &mut inputs,
                    keys,
                    writers,
                    &key_value_types(store),
                    &self.var_paths[&store.node_id()],
                    self,
                )?);
            }
            let clock = inputs.finish();
            // A feedback slot must not retain its own owner. Trace through let bindings
            // as well as direct calls, keeping the owner on external reads.
            let mut inputs = HashSet::new();
            for (store, layout) in stores.iter().zip(layouts) {
                plan.inputs(store, &mut inputs);
                self.clocks.insert(store.node_id(), (clock.clone(), layout));
            }
            self.feedback
                .extend(inputs.into_iter().map(|node| (clock.fan.id(), node)));
        }
        Ok(())
    }

    /// Build the store `bound_expr` describes, or keep the one the previous
    /// version built at the node it corresponds to, and register it under `name`.
    ///
    /// The store-shaped counterpart of [`bind_let`](Self::bind_let). A store holds
    /// the program's mutable state, so keeping one is what carries an accumulator
    /// across a reload.
    fn bind_store(
        &mut self,
        name: &Name,
        bound_expr: &Expr,
        keys: &[TransactKey],
        writers: &[WriterSite],
        domain: &Type,
    ) -> Result<(), ConversionError> {
        let node = bound_expr.node_id();
        self.reuse.bound += 1;
        // The identities the guard checked this version against, for the store
        // about to be built. Assigned by one walk of the planned tree
        // ([`state_identities`]) rather than derived here, so a variable is
        // built under the identity it was checked under.
        let paths = self
            .var_paths
            .get(&bound_expr.node_id())
            .cloned()
            .unwrap_or_default();
        debug_assert_eq!(
            paths.len(),
            keys.len(),
            "the identity walk and conversion disagree about how many variables this store declares"
        );

        let keep = if domain.is_txn() {
            self.kept_clocks.contains_key(&node)
        } else {
            self.reads_only_kept(bound_expr)
        };
        let correspondent = keep.then(|| self.correspondent(bound_expr)).flatten();
        // A spent store answers its variable reads with nothing, so it is rebuilt
        // and reseeded from the value it is still holding — the handover carries
        // that value whatever the operator can produce
        // ([`OperatorMap::live_state`]). Rebuilding for that reason does not
        // change what the store computes, so it is not recorded as rebuilt.
        let spent = correspondent
            .as_ref()
            .is_some_and(|e| e.fan().released_in_full());
        let info = if let Some((clock, layout)) = self.clocks.remove(&node) {
            self.rebuilt.insert(name.clone());
            wire_store(clock, layout, keys, writers, &paths, self)?
        } else {
            match correspondent {
                Some(Recorded::Store(info)) if !spent => {
                    self.reuse.kept += 1;
                    trace!("keeping store for binding {name}");
                    // The store's own iteration inputs stay in the running graph and
                    // this compilation does not walk to them, so they are re-recorded
                    // here rather than at `iteration_input`.
                    self.keep_region(bound_expr, &info.fan);
                    for output in info.keys.values().filter_map(|key| key.by_item.as_ref()) {
                        output.readers.with_input(record_kept_operators);
                    }
                    info
                }
                Some(Recorded::Operator(_)) => unreachable!(
                    "a `Transact` node's entry is a store: `bind_store` is the only site that \
records one and the only site a `Transact` reaches"
                ),
                correspondent => {
                    trace!("building store for binding {name}");
                    if correspondent.is_none() {
                        self.rebuilt.insert(name.clone());
                    }
                    build_transact_store(
                        keys,
                        writers,
                        domain,
                        &key_value_types(bound_expr),
                        &paths,
                        self,
                    )?
                }
            }
        };
        let info = StoreReadInfo {
            // The site of the version minting this store, kept or rebuilt, so the
            // next version compares against where its state actually sits.
            site: content_hash(bound_expr),
            ..info
        };
        self.record(node, Recorded::Store(info.clone()));
        self.transactional_stores.insert(name.clone(), info);
        Ok(())
    }

    /// Compile `bound_expr` into the fan-out its uses branch off, reusing the
    /// operator a previous version built for the same computation where there is
    /// one, and bind it to `name`.
    ///
    /// A `Let` is the reuse boundary because it is already the sharing boundary:
    /// the fan-out and [`Memo`] a binding compiles to are what let several uses
    /// draw on one operator, and a new version's use is just one more. A late
    /// branch does not re-subscribe upstream — it pulls the same `MemoProducer`,
    /// so a reused operator hands the new version whatever it still holds.
    ///
    /// What it still holds is not everything it ever produced. A `Memo` drops
    /// what its consumers release, so what a new version inherits is bounded by
    /// what the retired one had finished with, and the new subscriber's release
    /// guard starts at what the fan-out has already released. An operator
    /// released in full holds nothing at all
    /// ([`FanOut::released_in_full`]), so the binding is rebuilt — which
    /// reproduces what the spent one held only where the term is recomputable
    /// ([`recomputable`](Self::recomputable)), and where it is not the spent operator is
    /// still the whole of what this version can have.
    ///
    /// A rebuild for that reason is not a change to what the binding computes,
    /// and is not recorded as one: a recurrence reading it may still take the
    /// retired iteration and continue where it had got to. `rebuilt` names the
    /// bindings whose value this version changed, which is what makes reading one
    /// make progress meaningless
    /// ([`reads_only_kept`](Self::reads_only_kept)).
    ///
    /// Reuse is declined for a binding compiled under an iteration
    /// ([`BindingKind::Aligned`]). Such an operator is parameterized by the
    /// iteration input threaded into it, which the node does not name; keeping it
    /// would keep the input the previous version supplied.
    fn bind_let(
        &mut self,
        name: &Name,
        bound_expr: &Expr,
        bound_input: Option<Arc<dyn TileOperator>>,
    ) -> Result<(), ConversionError> {
        let kind = if bound_input.is_some() {
            BindingKind::Aligned
        } else {
            BindingKind::Free
        };
        let node = bound_expr.node_id();
        self.reuse.bound += 1;
        let correspondent = (kind == BindingKind::Free && self.reads_only_kept(bound_expr))
            .then(|| self.correspondent(bound_expr))
            .flatten();
        let spent_but_rebuildable = correspondent
            .as_ref()
            .is_some_and(|e| e.fan().released_in_full() && self.recomputable(bound_expr));
        if let Some(entry) = correspondent
            && !spent_but_rebuildable
        {
            self.reuse.kept += 1;
            trace!("keeping operator for binding {name}");
            // What is under this binding stays in the running graph, and this
            // compilation does not walk to it, so it is re-recorded here rather
            // than where it was first bound.
            self.keep_region(bound_expr, entry.fan());
            let fan = entry.fan().clone();
            self.record(node, entry);
            let depth = self.iterations.len();
            self.scopes.bind(
                name.clone(),
                LetBinding {
                    fan,
                    kind,
                    depth,
                    narrowed: self.narrowed,
                    level: self.level,
                },
            );
            return Ok(());
        }

        // `bound_expr` is compiled unconditionally — whether or not the body
        // references the binding.  This is why `planning` must make every
        // function-typed bound expr iteration-bearing: an unused,
        // non-iteration-bearing function-typed binding would otherwise reach an
        // `input=None` arm here and error.  It also means a dead iterable
        // binding is materialised rather than dropped; #232 tracks making
        // iteration use-driven (lazy `Let` compilation / DCE) so this eager
        // compile is no longer forced.
        trace!("building operator for binding {name}");
        if !spent_but_rebuildable {
            self.rebuilt.insert(name.clone());
        }
        // A definiens is a chain, so it fuses as a chain's prefix does: a conditional the body
        // matches on is computed in one program even where the arms reading the variable do not
        // fuse with it.
        let bound_op = convert_as_chain(bound_expr, bound_input, self)?;
        let fan = Arc::new(FanOut::new(Arc::new(Memo::new(bound_op))));
        // An `Aligned` operator is offered to the next version even though it
        // will not be kept: the offer is keyed by the node, and declining is the
        // reader's decision, made where the operator would be taken.
        self.record(node, Recorded::Operator(fan.clone()));
        let depth = self.iterations.len();
        self.scopes.bind(
            name.clone(),
            LetBinding {
                fan,
                kind,
                depth,
                narrowed: self.narrowed,
                level: self.level,
            },
        );
        Ok(())
    }

    /// What the previous version holds at the node `term` corresponds to, or
    /// `None` when the two versions do not correspond there.
    ///
    /// The lookup and nothing else: it says the two versions compute the same
    /// thing here, and says nothing about whether the operator can still supply
    /// it. Both callers care about that and neither reads it the same way — a
    /// recurrence continuing over an input wants the progress a spent operator
    /// records as much as a live one's, while a binding wants an operator its
    /// readers can pull — so each asks its own question of what this returns.
    fn correspondent(&self, term: &Expr) -> Option<Recorded> {
        self.offer
            .operators
            .entries
            .get(&self.correspondence.previous(term.node_id())?)
            .cloned()
    }

    /// Whether a store over `keys` at `paths` continues a recurrence the retired version was
    /// running, which is the `continues` argument of [`iteration_input`](Self::iteration_input).
    /// A store whose seed summarizes positions resumes above them; one whose seed summarizes none
    /// reads its input from the beginning.
    ///
    /// A seed summarizes positions when its variable carries its own value
    /// ([`Offer::mutable_state`]) or when a `@LoadFrom` seeded it ([`is_a_load`]). A load's target
    /// has a new identity and carries nothing, so a store asking only the identity would refold the
    /// positions the loaded value already counts.
    ///
    /// The answer is per store, because one store drives one position sequence: see
    /// `src/ccl/design/program-evolution.md`, "A loaded value summarizes positions".
    fn store_continues(&self, keys: &[TransactKey], paths: &[VarPath]) -> bool {
        paths
            .iter()
            .any(|path| self.offer.mutable_state.contains_key(path))
            || keys
                .iter()
                .any(|k| self.load_from_derived.contains(&k.init.node_id()))
    }

    /// The operator a recurrence iterates, and the first position it will offer:
    /// `term` built behind a fan-out this compilation records, or a slot of
    /// the fan-out the previous version recorded at the node `term` corresponds
    /// to.
    ///
    /// The seam a `Let` gets from being a sharing point, made available at a node
    /// that is not one. A fan-out is what carries a producer across a version: it
    /// owns the producer it subscribed and re-points the notification to the new
    /// version's slot, which is why a producer cannot be moved between graphs
    /// any other way — a producer's consumer is fixed at
    /// [`subscribe`](TileOperator::subscribe) and a moved one would go on waking
    /// the retired version's. An iteration is where that matters most:
    /// `IterateExtentProducer` holds the extent it has left as an interval set
    /// that shrinks when a position is released, so how far a drive has got is in
    /// that producer and nowhere else, and a rebuilt one offers every position
    /// again.
    ///
    /// **Which input the recurrence may read.** `continues` says whether it
    /// carries a value from the version being replaced. One that does has folded
    /// every position that value summarizes, so the kept iteration holds exactly
    /// what it has left and the recurrence starts one above its release. One that
    /// carries nothing starts at the value it declares, which summarizes no
    /// position, so it reads its input from the beginning — and a kept iteration
    /// cannot offer one, having released the prefix on behalf of consumers the
    /// new version does not have. Rebuilding recovers those positions where the
    /// term is recomputable ([`recomputable`](Self::recomputable)) and nothing recovers them
    /// where it is not, which
    /// [`unreadable_inputs`](Self::unreadable_inputs) reports before teardown
    /// rather than refusing: the elements are gone, so folding from here is all
    /// that is left, and the source does not say whether it was meant.
    ///
    /// `fresh_start` is what a freshly-built iteration resumes after, and the caller
    /// picks it. An induction store passes [`source_start`], which is `None` for a
    /// collection and a source's carried release for a source; a commit store passes
    /// `None` throughout, because its drive attempts the lowest position the source
    /// still offers rather than the one it is based at
    /// ([`TransactDriver`](crate::interpreter::commit_operator::TransactDriver)).
    ///
    /// Two things differ from [`bind_let`](Self::bind_let):
    ///
    /// - A released-in-full operator is taken rather than rebuilt, for a
    ///   recurrence that continues over it. Released in full is what a finished
    ///   iteration looks like, and a slot of it yields nothing further, which
    ///   is the state the drive is in.
    /// - No [`Memo`] is interposed. One reader pulls this, so there is nothing to
    ///   share, and a memo would drop what a full release told it to drop.
    fn iteration_input(
        &mut self,
        term: &Expr,
        fresh_start: Option<Position>,
        continues: bool,
        build: impl FnOnce(&mut Self) -> Result<Arc<dyn TileOperator>, ConversionError>,
    ) -> Result<IterationInput, ConversionError> {
        let node = term.node_id();
        self.reuse.bound += 1;
        // Reading a rebuilt binding makes the progress meaningless: the positions
        // this got through are positions of something the reload replaced.
        let kept = self
            .reads_only_kept(term)
            .then(|| self.correspondent(term))
            .flatten();
        if let Some(kept) = kept {
            // The recurrence this one replaces read the kept input through the slot its source
            // term minted, so that slot's release is where it got to.
            let predecessor = self.correspondence.previous(node).map(SlotReader::new);
            let released = predecessor.and_then(|p| kept.fan().released_position_of(p));
            let released_region = predecessor.and_then(|p| kept.fan().released_by(p));
            // A recurrence that carries nothing reads its input from the
            // beginning, which a rebuild supplies for a recomputable term. Where
            // it is not recomputable the kept iteration is the whole of what is
            // available, so it is taken and the loop is reported as beginning
            // above its input ([`unreadable_inputs`](Self::unreadable_inputs)).
            // A kept iteration the predecessor released nothing of still offers its beginning.
            let released_any = released_region.as_ref().is_some_and(|g| !g.is_empty());
            if continues || !released_any || !self.recomputable(term) {
                self.reuse.kept += 1;
                self.keep_region(term, kept.fan());
                let fan = kept.fan().clone();
                // Where the kept iteration has got to, read off the fan rather
                // than carried alongside the values: what a recurrence may start
                // on is a property of the input it reads, and the input is right
                // here.
                let resumed_after = released.or(fresh_start.clone());
                trace!("keeping iteration operator: resumed_after={resumed_after:?}");
                self.record(node, kept);
                return Ok(IterationInput {
                    op: self.slot_read_by(&fan, term),
                    resumed_after,
                    released: released_region.map(|guard| guard.whole_keys()),
                });
            }
        }
        let op = build(self)?;
        let fan = Arc::new(FanOut::new(op));
        self.record(node, Recorded::Operator(fan.clone()));
        Ok(IterationInput {
            op: self.slot_read_by(&fan, term),
            resumed_after: fresh_start,
            released: None,
        })
    }

    /// A slot of `fan` for the reader `reader`. It starts at the release of the slot its
    /// correspondent read in the version this one replaces, where `fan` holds one
    /// ([`FanOut::slot_read_by`]).
    fn slot_read_by(&self, fan: &FanOut, reader: &Expr) -> Arc<dyn TileOperator> {
        let node = reader.node_id();
        fan.slot_read_by(
            SlotReader::new(node),
            self.correspondence.previous(node).map(SlotReader::new),
            &self.operator_map.version,
        )
    }

    /// A per-row current-value slot of the nested store `fan` for the reader `reader`, which
    /// starts where [`Self::slot_read_by`] would ([`FanOut::current_slot_read_by`]).
    fn current_slot_read_by(&self, fan: &FanOut, reader: &Expr) -> Arc<dyn TileOperator> {
        let node = reader.node_id();
        fan.current_slot_read_by(
            SlotReader::new(node),
            self.correspondence.previous(node).map(SlotReader::new),
            &self.operator_map.version,
        )
    }

    /// Record `entry` under `node` as this compilation's.
    fn record(&mut self, node: NodeId, entry: Recorded) {
        self.operator_map.entries.insert(node, entry);
    }

    /// Record everything the previous version holds inside `term` as this
    /// compilation's own.
    ///
    /// Keeping an operator keeps the whole subgraph under it, and this
    /// compilation does not walk into that subgraph, so nothing inside reaches
    /// [`bind_let`](Self::bind_let), [`bind_store`](Self::bind_store) or
    /// [`iteration_input`](Self::iteration_input) to be recorded — and the
    /// version after this one would find nothing at those nodes.
    ///
    /// The region corresponds `Content::Same` throughout, so its nodes stand
    /// one-for-one against the previous version's and what it holds is whatever
    /// the previous version recorded at a corresponding node. Walking the tree
    /// for that is what lets an entry carry no list of what sits under it: a list
    /// has to be assembled at every bind site, kept in step with the map, and
    /// re-keyed on the way across, and the omission of any one of those is
    /// silent until the reload after next.
    ///
    /// The kept operators are rowed here too, and for the same reason: nothing
    /// mints them, so without a row they reach the `post-conversion` pane
    /// unexplained — see
    /// [`record_kept_operators`](crate::interpreter::operator_graph::record_kept_operators).
    ///
    /// The caller records the root. This records what is under it.
    ///
    /// `walk_children` visits a subset of the children the differ pairs — it
    /// skips the predicates of a `Cast` target, which live in a `Type` — and that
    /// is sound in both directions here: conversion discards a cast target
    /// (`convert_impl`), so no entry is ever recorded inside one.
    fn keep_region(&mut self, term: &Expr, kept: &Arc<FanOut>) {
        kept.with_input(record_kept_operators);
        fn nodes_below(e: &Expr, out: &mut Vec<NodeId>) {
            e.walk_children(|child| {
                out.push(child.node_id());
                nodes_below(child, out);
            });
        }
        let mut below = Vec::new();
        nodes_below(term, &mut below);
        let mut renamed = HashMap::new();
        for node in below {
            let Some(previous) = self.correspondence.previous(node) else {
                debug_assert!(
                    false,
                    "a kept region corresponds `Content::Same` throughout, so every node \
in it has a correspondent",
                );
                continue;
            };
            renamed.insert(previous, node);
            if let Some(entry) = self.offer.operators.entries.get(&previous).cloned() {
                self.record(node, entry);
            }
        }
        // A reader inside the region is kept with it, slot and all, and the version after this
        // one names it by this version's nodes. The term's own node is no reader inside it: the
        // slot it keys is read from outside the region, and each version mints that one anew.
        for fan in self.offer.operators.operators() {
            fan.alias_readers(&renamed, &self.operator_map.version);
        }
    }

    /// Everything that stops `planned` and the running program's state from
    /// meeting: a variable the running program holds that `planned` cannot take
    /// over, and a `@LoadFrom(x)` in `planned` that no held variable answers.
    ///
    /// Checked before anything is torn down, so a version that would lose a
    /// value or change its type is refused while the running program is whole.
    /// A type change is refused rather than reseeded because the value would
    /// become the seed of a store built for another shape, and the store fails
    /// on its first pull rather than at the swap.
    ///
    /// Both directions are answered here rather than half of them at conversion,
    /// because conversion runs after the teardown: a failure there is a panic
    /// with no running program left to keep serving.
    ///
    /// `predecessor` is the operator map the reload would offer: the reloaded
    /// branch's own, or the parent's for branch-and-reload.
    pub fn state_conflicts(
        &self,
        predecessor: &OperatorMap,
        previous: &Expr,
        planned: &Expr,
    ) -> Vec<StateConflict> {
        let identities = state_identities(planned);
        let declared = identities.declared();
        let held = predecessor.live_state();
        let mut out = Vec::new();

        let mut pending = predecessor
            .stores()
            .filter(|store| store.kind == StoreReadKind::Commit && store.fan.holds_history())
            .map(|store| store.fan.id())
            .collect::<HashSet<_>>();
        if !pending.is_empty() {
            let correspondence = Correspondence::of(&crate::ccl::diff::diff(previous, planned));
            for owner in ClockPlan::of(planned)
                .retained(predecessor, &correspondence)
                .values()
            {
                pending.remove(owner);
            }
            if !pending.is_empty() {
                out.push(StateConflict::PendingHistory);
            }
        }

        // What `@LoadFrom(x)` reads, which decides two things: a site addressing a
        // variable no predecessor holds is refused here rather than at
        // conversion, which runs after the teardown and has nothing to reject
        // to; and a variable a site takes over has somewhere to go, so retiring
        // it is not a drop.
        let declared_by_predecessor = predecessor.declared_paths();
        let mut taken_over: HashSet<VarPath> = HashSet::new();
        for (site, target) in identities.read_load_from(&declared_by_predecessor) {
            let path = match target {
                LoadTarget::Variable(path) => path,
                // Refused rather than resolved by position: which of the
                // declarations holds the value the site means is what the source
                // does not say ([`LoadFromSite::resolve`]). The variables
                // themselves report as dropped alongside, both being true.
                LoadTarget::Anonymous => {
                    out.push(StateConflict::LoadFromAnonymous {
                        name: site.name.clone(),
                    });
                    continue;
                }
                LoadTarget::Absent => {
                    out.push(StateConflict::NoPredecessor {
                        name: site.name.clone(),
                    });
                    continue;
                }
            };
            // Declared by the running program but holding nothing. The name
            // addresses a real variable, so this is not a drop and not a missing
            // predecessor — the value simply is not there to take.
            if !held.contains_key(&path) {
                out.push(StateConflict::Undecided { path: path.clone() });
                taken_over.insert(path);
                continue;
            }
            if predecessor.holds_nominal(&path) || site.ty.mentions_nominal() {
                out.push(StateConflict::NominalState { path: path.clone() });
                taken_over.insert(path);
                continue;
            }
            // The same comparison a declaration gets, for the same reason: a
            // value used at another shape is a constant of the wrong extent, and
            // the operator built around it fails on its first pull rather than
            // at the swap. A type the conversion context cannot resolve is a
            // compile error the real compile raises with its own diagnostic.
            if let (Some(declared), Ok(read_at)) =
                (predecessor.declared_extent(&path), self.extent_of(&site.ty))
                && read_at != declared
            {
                out.push(StateConflict::LoadFromAt {
                    path: path.clone(),
                    held: declared,
                    read: read_at,
                });
            }
            taken_over.insert(path);
        }

        for info in predecessor.stores() {
            for (path, keys) in info.carried_variables() {
                let Some(decl) = declared.get(path) else {
                    // Declared by the new version or read by a `@LoadFrom`: an *or*,
                    // and doing both is ordinary — that is how a program keeps
                    // the old variable live while seeding a new one from it.
                    // A view's cell holds what its sources determine, so a version that
                    // stops declaring it, or declares it with another definition, loses
                    // nothing.
                    if !taken_over.contains(path) && !path.is_view_cell() {
                        out.push(StateConflict::Dropped { path: path.clone() });
                    }
                    continue;
                };
                // A declared type the conversion context cannot resolve to an
                // extent is a compile error the real compile will raise with its
                // own diagnostic; the extent comparison has nothing to add.
                if keys.iter().any(|key| key.holds_nominal) || decl.ty.mentions_nominal() {
                    out.push(StateConflict::NominalState { path: path.clone() });
                } else if let Ok(extent) = self.extent_of(&decl.ty) {
                    let held = carried_extent(&keys);
                    if extent != held {
                        out.push(StateConflict::Retyped {
                            path: path.clone(),
                            held,
                            declared: extent,
                        });
                    }
                }
                if let Some(now) = site_moved(path, info.site, &declared) {
                    out.push(StateConflict::Moved {
                        path: path.clone(),
                        now,
                    });
                }
            }
        }

        // A view's cell this version declares and the running program holds no value for
        // starts from its seed, the definition over its source's initial value. Where the
        // running program holds a value for that source, the seed is not the definition over
        // what the source will hold.
        let mut refused_views = HashSet::new();
        for v in &identities.variables {
            if !v.path.is_view_cell() || held.contains_key(&v.path) {
                continue;
            }
            let Some(site) = v.key.site.as_deref() else {
                continue;
            };
            let Some(source) = v.path.view_source(site) else {
                continue;
            };
            let view = v.path.scope.last().cloned().unwrap_or_default();
            if held.contains_key(&source) && refused_views.insert((view.clone(), source.clone())) {
                out.push(StateConflict::ViewOverHeldState { view, source });
            }
        }
        out
    }

    /// Every variable `planned` declares whose loop begins above the beginning of
    /// what it reads.
    ///
    /// A variable that carries a value has had every position that value
    /// summarizes folded into it, so its loop resumes above them and asks its
    /// input for nothing it has given away. A variable that carries none starts
    /// at the value it declares, which summarizes no position, so it wants its
    /// loop's input from the beginning. The two travel together — one loop drives
    /// one position sequence — so a variable added to a loop that carries another
    /// begins wherever that loop resumes, which is why this answers per variable
    /// rather than per store.
    /// The beginning is available only where the input can be built again: an
    /// operator this version keeps holds what the retired program's readers had
    /// not released, and a source offers a new producer what its retired
    /// producers had not released, which is the same condition read off two
    /// mechanisms.
    ///
    /// Rebuilding recovers those positions where the term is recomputable
    /// ([`recomputable`](Self::recomputable)) and nothing recovers them where it is not. This
    /// reports the second case. It does not refuse it, because there is nothing
    /// better available: the elements are gone, so folding from where the input
    /// starts is all that is left, and whether the author meant a running total
    /// from here or a view of history is not something the source says. The
    /// intended answer is for the declaration to state which
    /// (`src/ccl/design/program-evolution.md`, "A variable that begins above
    /// its loop's input"),
    /// and naming it is what makes the choice visible until then.
    ///
    /// Read off the planned tree before anything is torn down, so `/diff` answers
    /// it as well as `/reload`.
    ///
    /// `predecessor` is the operator map the reload would offer, and `previous`
    /// the tree its graph was built from.
    pub fn unreadable_inputs(
        &self,
        predecessor: &OperatorMap,
        previous: &Expr,
        planned: &Expr,
    ) -> Vec<UnreadableInput> {
        // Diffing two planned trees costs more than the rest of this put together, and
        // only a variable this version adds to a loop that already carries one needs the
        // answer. A reload whose state all carries forward asks for none, so the
        // correspondence is built on the first source that reads it.
        let correspondence = std::cell::OnceCell::new();
        let [unrecomputable, load_from_derived] =
            nodes_reaching(planned, [reads_a_source, is_a_load]);
        let carried = predecessor.live_state();
        let sources = writer_sources(planned);
        let mut out = Vec::new();

        for (node, vars) in state_identities(planned).stores() {
            // Per variable, not per store: one loop drives one position sequence,
            // so a variable this version adds to a loop that carries another
            // begins wherever that loop resumes.
            // Two ways a variable's value already summarizes the positions below where the
            // store resumes, which `store_continues` also reads: it carries its own value,
            // or a `@LoadFrom` seeded it from one the retired version folded positions
            // into. Only a variable with neither begins empty, so only those can be
            // missing a prefix — counting a loaded one as fresh reported a position that
            // was never lost, and taking it as proof the store restarts hid one that was.
            let loaded: HashSet<_> = vars
                .iter()
                .filter(|v| load_from_derived.contains(&v.key.init.node_id()))
                .map(|v| &v.path)
                .collect();
            let resumes = |path: &VarPath| carried.contains_key(path) || loaded.contains(path);
            let mut fresh_paths = HashSet::new();
            let fresh: Vec<&VarPath> = vars
                .iter()
                .map(|v| &v.path)
                .filter(|path| !resumes(path) && fresh_paths.insert(*path))
                .collect();
            if fresh.is_empty() {
                continue;
            }
            let continues = vars.iter().any(|v| resumes(&v.path));
            let Some(writer_sources) = sources.get(&node) else {
                continue;
            };
            for source in writer_sources {
                // A store where nothing carries and whose input this version can
                // build again gets a fresh iteration, which starts at `0`.
                if !continues && !unrecomputable.contains(&source.node_id()) {
                    continue;
                }
                // Where the loop will begin, by the same two answers
                // `iteration_input` chooses between. The kept iteration's
                // release is read from the operator map the reload will offer, which
                // `previous` is the tree of.
                let prev = correspondence
                    .get_or_init(|| Correspondence::of(&crate::ccl::diff::diff(previous, planned)))
                    .previous(source.node_id());
                let kept_fan = prev.and_then(|prev| {
                    predecessor
                        .entries
                        .get(&prev)
                        .map(|entry| (entry.fan(), SlotReader::new(prev)))
                });
                let kept = kept_fan.and_then(|(fan, reader)| fan.released_position_of(reader));
                // The predecessor's release is exact, so where it is no prefix of the input the
                // positions it names are what this loop will not see, holes and all.
                let region = kept_fan.and_then(|(fan, reader)| {
                    let released = fan.released_by(reader)?.whole_keys();
                    let domain = fan.tiling().domain_extent();
                    released
                        .as_prefix_in(domain.as_ref())
                        .is_none()
                        .then_some(released)
                });
                // Where the loop will begin past. A stream index or a list index is reported
                // as an element count; any other domain's positions have no count, so the last
                // one released is what is reported.
                let indexed = kept_fan.is_some_and(|(fan, _)| {
                    matches!(fan.tiling().domain_extent(), Some(Extent::UIntRange(_)))
                });
                let missing = |p: Position| match p.into_value() {
                    Value::UInt(n) => MissingRegion::Elements(n + 1),
                    Value::Int(n) if indexed => MissingRegion::Elements(
                        n.to_u64().expect("a list's index is at least 0") + 1,
                    ),
                    through => MissingRegion::Through(through),
                };
                let missing = match (region, kept) {
                    (Some(region), _) => Some(MissingRegion::Region(region)),
                    (None, Some(released)) => Some(missing(released)),
                    // Read off the input's own domain rather than the store's,
                    // because the two store kinds are told this differently and
                    // both read the same elements. An induction drive is based at
                    // the source's first offered position; a commit drive is
                    // based at `0` and scans up to it. Where the loop begins is
                    // the source's answer either way.
                    (None, None) => source
                        .ty
                        .domain()
                        .and_then(|d| source_start(&strip_refinements(&d), self))
                        .map(missing),
                };
                let Some(missing) = missing else {
                    continue;
                };
                out.extend(fresh.iter().map(|path| UnreadableInput {
                    path: (*path).clone(),
                    missing: missing.clone(),
                }));
            }
        }
        out.sort_by(|a, b| a.path.cmp(&b.path));
        out.dedup();
        out
    }

    /// Hand this compilation's operator map to the branch that runs it, leaving
    /// the context holding none.
    ///
    /// Called once the compilation's outputs are subscribed. The map is what a
    /// branch's entry holds ([`LiveProgram`](crate::live_program::LiveProgram)),
    /// and an entry holding it is what keeps an operator alive, so the context
    /// keeps no second reference: the store table is keyed by this tree's
    /// binders and nothing reads it after conversion.
    pub fn take_operator_map(&mut self) -> OperatorMap {
        debug_assert!(
            self.offer.operators.entries.is_empty(),
            "the offer is released before the operator map is taken, so no operator \
the compilation declined outlives it here"
        );
        self.transactional_stores.clear();
        // Every replacement has subscribed, so the slots the handover retired stop holding
        // the reclamation intersection back ([`FanOut::settle_handover`]).
        // So do the slots of a fan-out the offer held and this version did not take, which
        // another branch may still hold and read.
        for fan in self.operator_map.operators() {
            fan.settle_handover();
        }
        for fan in std::mem::take(&mut self.offered)
            .iter()
            .filter_map(std::sync::Weak::upgrade)
        {
            fan.settle_handover();
        }
        self.offered_version = None;
        std::mem::take(&mut self.operator_map)
    }

    /// Drop what the previous version offered and this compilation did not take.
    ///
    /// Called once conversion is over. Until then the offer holds every operator
    /// the retired version built, including the ones this compilation rebuilt
    /// instead — and an operator holds the producers beneath it, so a source's
    /// release record for a producer nobody reads any more would go on
    /// constraining what that source may drop. Each producer holds the handle that hands its
    /// record back
    /// ([`DataSourceDomainExtentImpl::producer_retirement`](crate::interpreter::DataSourceDomainExtentImpl::producer_retirement)),
    /// so dropping the offer drops the records. What was kept is unaffected: the
    /// compilation that kept it holds its own reference.
    pub fn release_offer(&mut self) {
        self.offered = self
            .offer
            .operators
            .operators()
            .iter()
            .map(Arc::downgrade)
            .collect();
        self.offered_version = Some(self.offer.operators.version.clone());
        self.offer = Offer::default();
    }

    /// Seed this context with what a previous version offered.
    pub fn accept_offer(&mut self, offer: Offer) {
        self.offer = offer;
    }

    /// How much of the previous version's graph this compilation kept. `0` kept
    /// for a first compilation, which inherits nothing.
    pub fn reuse(&self) -> ReuseTally {
        self.reuse
    }

    /// Look up a transactional store by its `__hist` binder.
    fn lookup_store(&self, name: &Name) -> Option<&StoreReadInfo> {
        self.transactional_stores.get(name)
    }

    /// The extent bounding a sum's `domain`: each witness it names by its kind's bound
    /// ([`Self::witness_domain_extent`]), inside the products the domain builds of them. One
    /// generator's sum is its witness alone; a product of conditional generators is a tuple of
    /// one witness per generator, and its keys are records of theirs.
    fn sum_domain_extent(
        &self,
        domain: &Type,
        witnesses: &[crate::ccl::Witness],
        ty: &Type,
    ) -> Result<Extent, ConversionError> {
        match domain.peel_refinements() {
            Type::WitnessRef(w) => match witnesses.iter().position(|candidate| candidate.id() == w)
            {
                Some(index) => self.witness_domain_extent(
                    &witnesses[index].type_kind(),
                    &witnesses[..index],
                    ty,
                ),
                None => Err(ConversionError::TypeError(format!(
                    "a sum's domain names a witness its binders do not: {ty}; this is a \
                     compiler bug"
                ))),
            },
            Type::Tuple(ts) => Ok(Extent::record(
                ts.iter()
                    .enumerate()
                    .map(|(i, t)| Ok((tuple_field(i), self.sum_domain_extent(t, witnesses, ty)?)))
                    .collect::<Result<HashMap<_, _>, ConversionError>>()?,
            )),
            Type::Record(named) => Ok(Extent::record(
                named
                    .iter()
                    .map(|(name, t)| {
                        Ok((
                            name.runtime_key(),
                            self.sum_domain_extent(t, witnesses, ty)?,
                        ))
                    })
                    .collect::<Result<HashMap<_, _>, ConversionError>>()?,
            )),
            other => self.key_extent_of(other),
        }
    }

    /// The extent **bounding** a witness's domain — what the type says about a domain the
    /// value holds.
    ///
    /// A witness stands in domain position and nowhere else
    /// ([`Type::sum_over`](crate::ccl::Type::sum_over)), so every kind answers here the same
    /// way: with a bound on the keys rather than with the key set. Which keys a collection has
    /// is its value's to say, and how much of that is settled is its tile's `domain_predicate`.
    ///
    /// A witness classifying the *element* instead would convert to a union of its candidates.
    /// The type representation has no such position (`src/ccl/design/type-inference.md`,
    /// "Type kinds").
    fn witness_domain_extent(
        &self,
        kind: &crate::ccl::TypeKind,
        witnesses: &[crate::ccl::Witness],
        ty: &Type,
    ) -> Result<Extent, ConversionError> {
        use crate::ccl::infer::solver::{constrain::kind_key_type, type_kinds::ComparisonType};
        match kind_key_type(kind, witnesses) {
            // A range in the key type is a representative, and a list's length is the value's,
            // so each bounds its keys by every index, `0..`.
            ComparisonType::Uniform(key) => Ok(every_range_widened(self.key_extent_of(&key)?)),
            ComparisonType::Empty => Err(ConversionError::TypeError(format!(
                "a sum has no admitted domain: {ty}"
            ))),
            ComparisonType::Undetermined => Err(ConversionError::Unsupported(format!(
                "the domain kind {kind} supplies no comparison type for {ty}"
            ))),
        }
    }

    /// Convert a CCL [`Type`] to an interpreter [`Extent`].
    ///
    /// Refinements are enforced at runtime by [`crate::interpreter::tile_operators::Filter`] operators and are
    /// never materialised as [`Extent::Restricted`] in the tile-operator path.
    /// Every [`Type::Refinement`] wrapper — at any nesting depth — is stripped
    /// so that compound types such as `Tuple([Refinement(...), Refinement(...)])`
    /// never produce empty, unsubscribed [`crate::interpreter::Restriction`] objects that would
    /// panic when iterated.
    pub fn extent_of(&self, ty: &Type) -> Result<Extent, ConversionError> {
        self.extent_in(ty, DependentTuples::Refuse, Role::Value)
    }

    /// [`Self::extent_of`] for a collection's keys of type `ty`: a domain, where a range is the
    /// positions of a list ([`Role::Key`]).
    pub fn key_extent_of(&self, ty: &Type) -> Result<Extent, ConversionError> {
        self.extent_in(ty, DependentTuples::Refuse, Role::Key)
    }

    /// [`Self::extent_of`] for shape checks on a product or a fused zip prefix. These checks
    /// read a bound wherever the type holds a dependent tuple. A component that reads an earlier one does so in which
    /// keys it holds, not in its bound: a projected witness's bound is its kind's (the
    /// `WitnessProjection` arm of [`Self::extent_in`]). So a dependent tuple is bounded as a
    /// tuple is, component by component.
    fn bound_of(&self, ty: &Type) -> Result<Extent, ConversionError> {
        self.extent_in(ty, DependentTuples::Bound, Role::Value)
    }

    /// [`Self::extent_of`], with a dependent tuple treated as `tuples` says, for a type standing
    /// in `role`.
    fn extent_in(
        &self,
        ty: &Type,
        tuples: DependentTuples,
        role: Role,
    ) -> Result<Extent, ConversionError> {
        // A generalized parameter stands for a domain chosen per use, below its bound, and a family
        // for one chosen per use and per value of what it is applied to: the values either
        // ranges over are the bound's (`src/ccl/design/type-parameters.md`, "Generalized types").
        if let Some(p) = ty.generalized_param() {
            let bound = p.bound.as_ref().ok_or_else(|| {
                ConversionError::Unsupported(format!(
                    "a domain generic over a sum's witness (`{}`) has no extent to convert",
                    p.spelling
                ))
            })?;
            return self.extent_in(bound, tuples, role);
        }
        match ty {
            // Strip refinements at every level — Filter handles them instead.
            Type::Refinement(inner, _) => self.extent_in(inner, tuples, role),
            // A nominal value is held as its representation (`Type::structure`).
            Type::Nominal(..) => self.extent_in(&ty.structure(), tuples, role),
            // Look up the runtime impl and wrap it in DataSourceDomain.
            Type::DataSource(name) => self
                .sources
                .get(name.as_str())
                .map(|rc| Extent::DataSourceDomain(rc.clone()))
                .ok_or_else(|| ConversionError::TypeError(format!("Unknown data source: {name}"))),
            // Recurse through compound types so nested refinements are stripped.
            Type::Tuple(ts) => {
                let fields: Result<HashMap<SmolStr, Extent>, _> = ts
                    .iter()
                    .enumerate()
                    .map(|(i, t)| Ok((tuple_field(i), self.extent_in(t, tuples, role)?)))
                    .collect();
                Ok(Extent::record(fields?))
            }
            Type::DepTuple(cs) => match tuples {
                DependentTuples::Bound => {
                    let fields: Result<HashMap<SmolStr, Extent>, _> = cs
                        .iter()
                        .enumerate()
                        .map(|(i, (_, t))| Ok((tuple_field(i), self.extent_in(t, tuples, role)?)))
                        .collect();
                    Ok(Extent::record(fields?))
                }
                // A dependent tuple's entries differ per row, so a site iterating one is planned
                // as a per-row family (`src/ccl/planning/correlated.rs`, `keys_family`), and its
                // extent is never read. Reaching here is a site planning did not rewrite.
                DependentTuples::Refuse => Err(ConversionError::TypeError(format!(
                    "a dependent tuple has no extent: {ty}; this is a compiler bug — planning \
                     rewrites a site iterating one into a family of per-row keys"
                ))),
            },
            Type::Record(named) => {
                let fields: Result<HashMap<SmolStr, Extent>, _> = named
                    .iter()
                    .map(|(name, t)| Ok((name.runtime_key(), self.extent_in(t, tuples, role)?)))
                    .collect();
                Ok(Extent::record(fields?))
            }
            // A sum, whose witness the value carries. The domain converts through
            // [`Self::witness_domain_extent`]; the general function arm below would meet the
            // witness reference standing in the domain and have nothing to convert it to.
            Type::Fun {
                fun_kind,
                domain,
                codomain,
                ..
            } if ty.witness_kind().is_some() => Ok(Extent::Function {
                domain: Box::new(self.sum_domain_extent(domain, fun_kind.witnesses(), ty)?),
                codomain: Box::new(self.extent_in(codomain, tuples, Role::Value)?),
            }),
            Type::Fun {
                domain: a,
                codomain: b,
                ..
            } => Ok(Extent::Function {
                domain: Box::new(self.extent_in(a, tuples, Role::Key)?),
                codomain: Box::new(self.extent_in(b, tuples, Role::Value)?),
            }),
            // Tagged sum — at runtime `UnionOperator` already
            // discriminates by tag position, so the tags carry no
            // additional dispatch information here; payloads lower to an
            // `Extent::Union`. This covers both the anonymous positional
            // sums that `++`/`Copair` produces (all `Index` tags)
            // and named source-level variants. The tags carry through: they are
            // the arm identities every union column and predicate is keyed by.
            Type::Variant(tags, _) => {
                let mut arms = Vec::with_capacity(tags.len());
                for (k, t) in tags {
                    arms.push((k.clone(), self.extent_in(t, tuples, role)?));
                }
                Ok(Extent::Union(TagMap::from_arms(arms)))
            }
            // A generalized type is stored as its body is, each parameter as its bound.
            Type::Poly(p) if p.is_generalized() => self.extent_in(&p.body, tuples, role),
            // Leaf types — no refinements possible, handle inline.
            Type::Base(b) => Ok(Extent::Base(b.clone())),
            // A range among a collection's keys is a list's positions. A value of a range type is
            // an `Int`: a range type sits under `Int`.
            Type::UIntRange(n) => Ok(match role {
                Role::Key => Extent::uint_range(*n),
                Role::Value => Extent::Base(BaseType::Int),
            }),
            // A `Txn` domain enumerates as commit ticks, the runtime's own counter (the
            // prototype's `CommitTime`); its positions are minted at runtime, like a data
            // source's. `transact_phase` emits `Mut(V, Txn)` stores, so this is a
            // live path — a transactional store's history domain converts here.
            Type::Txn(_) => Ok(Extent::UInt),
            // A **bare witness reference**, rejected by name rather than through the catch-all
            // below. A sum converts through [`Self::witness_domain_extent`], which reads the
            // bound off the binder; reaching here instead means the reference stands at a
            // position that no longer holds its binder, so there is no kind to read. A site
            // iterating such a domain is the standing case
            // (`src/ccl/design/collections.md`, "Compiling a conditional collection"), and it
            // is an unimplemented capability rather than a compiler bug.
            Type::WitnessRef(_) => Err(ConversionError::Unsupported(format!(
                "a collection whose domain is a witness with no binder in hand ({ty}) has no \
                 extent: iterating one is not implemented"
            ))),
            // A witness projected through its sum: the bound its kind gives, which the sum's
            // own term carries in its type (`src/ccl/design/collections.md`, "A projection
            // at runtime").
            Type::WitnessProjection(p) => {
                if let Some(witnesses) = p.term.ty.peel_refinements().sum()
                    && let Some(witness) = witnesses.get(p.position)
                {
                    // A projected list index is an integer when a generator hands it to
                    // its body, just as a statically known range's index is.
                    let keys = self.witness_domain_extent(
                        &witness.type_kind(),
                        &witnesses[..p.position],
                        ty,
                    )?;
                    Ok(match role {
                        Role::Key => keys,
                        Role::Value => keys.as_values(),
                    })
                } else {
                    Err(ConversionError::TypeError(format!(
                        "a witness projection through a term binding no witness at its position: \
                        {ty}; this is a compiler bug — erasure rewrites the projection of a \
                        collection whose witness it removes"
                    )))
                }
            }
            other => Err(ConversionError::TypeError(format!(
                "Cannot convert CCL type {other:?} to an interpreter extent; \
                 this is a compiler bug — type inference should have resolved \
                 or rejected this type before compilation"
            ))),
        }
    }
}

/// Where a type stands, which decides how a range converts: a collection's keys, or a value.
///
/// A range among a collection's keys converts to the list's positions (`Extent::UIntRange`),
/// which name the indices the list holds. A value of a range type converts to `Int`. Either holds
/// an index as a `Value::Int` (`src/interpreter/design-operators.md`, "List indices as keys and as
/// values").
#[derive(Clone, Copy)]
enum Role {
    Key,
    Value,
}

/// `extent` with every range in it widened to every list index, `0..`.
fn every_range_widened(extent: Extent) -> Extent {
    match extent {
        Extent::UIntRange(_) => Extent::all_indices(),
        Extent::Function { domain, codomain } => Extent::Function {
            domain: Box::new(every_range_widened(*domain)),
            codomain: Box::new(every_range_widened(*codomain)),
        },
        Extent::Record(fields) => Extent::Record(
            fields
                .into_iter()
                .map(|(name, field)| (name, every_range_widened(field)))
                .collect(),
        ),
        Extent::Union(arms) => Extent::Union(arms.map(|_, arm| every_range_widened(arm.clone()))),
        Extent::Restricted { base, restriction } => Extent::Restricted {
            base: Box::new(every_range_widened(*base)),
            restriction,
        },
        extent @ (Extent::Base(_) | Extent::UInt | Extent::DataSourceDomain(_)) => extent,
    }
}

/// What [`OpConversionContext::extent_of`]'s conversion does with a [`Type::DepTuple`].
#[derive(Clone, Copy)]
enum DependentTuples {
    /// Refuse it as a compiler bug: a site iterating one is planned as a per-row family.
    Refuse,
    /// Bound it component by component, as a tuple, for zip fusion's prefix check.
    Bound,
}

/// Core conversion: translate `expr` into an operator that transforms `input`.
///
/// `input` is the upstream operator providing the domain stream (the result of
/// an enclosing `Lambda`'s [`IterateExtent`] or a prior composition step).
/// `None` means the expression is the start of the pipeline.
///
/// Let-bound variables are stored in `ctx.scopes` as [`FanOut`]
/// entries; each use produces a fresh `FanOutSlot` handle via [`FanOut::slot`].
fn convert_impl(
    expr: &Expr,
    input: Option<Arc<dyn TileOperator>>,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    // One frame per node, sized for the union of every arm below; grow on demand as
    // the other pass-level walks do (`lambda_elim`, `check`, `constrain`,
    // `channelize`).
    crate::util::ensure_sufficient_stack(|| {
        // A conversion with no input is a root: it starts a stream of its own, whose values
        // stand at level 1 when it is a collection and at level 0 when it is a scalar.
        let enclosing = input.is_none().then(|| {
            ctx.level
                .replace(CurryLevel::new(usize::from(expr.ty.is_collection())))
        });
        let converted = convert_impl_inner(expr, input, ctx);
        if let Some(enclosing) = enclosing {
            ctx.level = enclosing;
        }
        converted
    })
}

/// [`convert_impl`] with the node at `level`, restoring the enclosing level afterwards.
fn convert_at(
    expr: &Expr,
    input: Option<Arc<dyn TileOperator>>,
    level: CurryLevel,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let enclosing = ctx.level.replace(level);
    let converted = convert_impl(expr, input, ctx);
    ctx.level = enclosing;
    converted
}

/// [`convert_as_chain`] one level in from the enclosing node: what a node that lifts `expr`
/// over the elements of its input's values converts it at.
///
/// A lone `zip` of element-wise arms, `(.a, .b ≫ …) ▷ zip ▷ map`, is read as a chain of one, so
/// where [`fusable_prefix`] accepts it, it is one scalar program over the elements rather than a
/// fan-out, a map per arm, and a zip.
fn convert_lifted(
    expr: &Expr,
    input: Option<Arc<dyn TileOperator>>,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let level = CurryLevel::new(ctx.level().index() + 1);
    let enclosing = ctx.level.replace(level);
    let converted = convert_as_chain(expr, input, ctx);
    ctx.level = enclosing;
    converted
}

/// `expr` converted as a chain: a `Compose` through its own arm, any other term as a chain of
/// one ([`convert_chain`]), so [`fusable_prefix`] reads both.
fn convert_as_chain(
    expr: &Expr,
    input: Option<Arc<dyn TileOperator>>,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    match &expr.node {
        TypedExprNode::Compose(_) => convert_impl(expr, input, ctx),
        _ => convert_chain(std::slice::from_ref(expr), input, ctx),
    }
}

fn convert_impl_inner(
    expr: &Expr,
    input: Option<Arc<dyn TileOperator>>,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    // Every operator minted while this frame is innermost attributes to `expr`.
    // Nested frames open their own, so a child's operators go to the child; what
    // lands here is what this arm built around them. See
    // `provenance::converting`.
    let _scope = crate::ccl::provenance::converting(expr.node_id());
    trace!("Converting {}", symbolic(expr));
    // A nested store's read, `__hist ≫ .k`: a morphism of the enclosing position, one inner
    // history per row, which is the shape the store's read produces. Its steps take that
    // history's values, as the steps after a top-level store's read do.
    if let Some(read) = as_nested_store_read(expr, ctx) {
        expect_no_input(input, "nested store read")?;
        return convert_nested_store_read(read, ctx);
    }
    let result: Result<Arc<dyn TileOperator>, ConversionError> = match &expr.node {
        // f ≫ g: left-to-right composition.  Apply left first, then right.
        TypedExprNode::Compose(elems) => {
            let mut result = input;
            let mut rest = elems.as_slice();
            // A nested store's read heads the chain as two elements, `__hist ≫ .k` or its
            // zip with the steps on its values, and is the leaf the rest takes.
            if let [head @ .., _] = elems.as_slice()
                && head.len() >= 2
                && let Some(read) = nested_store_read_of(&elems[..2], ctx)
            {
                // `__hist ≫ .k ≫ final_read` — an inner loop's trailing read, a sample of
                // each enclosing position's store as `final_read` of a flat history is of the
                // one store.
                if read.steps.is_empty()
                    && let Some(TypedExprNode::Builtin(Builtin::FinalRead)) =
                        elems.get(2).map(|e| &e.node)
                {
                    result = Some(convert_store_settled_read(
                        read.at,
                        &read.store,
                        &read.field,
                        ctx,
                    )?);
                    rest = &elems[3..];
                } else {
                    result = Some(convert_nested_store_read(read, ctx)?);
                    rest = &elems[2..];
                }
            }
            convert_chain(rest, result, ctx)
        }

        TypedExprNode::Lambda { .. } => {
            panic!("Expected no lambdas, got {}", symbolic(expr));
        }

        // A projection of `__hist` reads an induction history or a transaction reply.
        TypedExprNode::Apply { argument, function }
            if matches!(&function.node, TypedExprNode::Proj(ProjKey::Field(_)))
                && matches!(&argument.node, TypedExprNode::Var(n) if ctx.lookup_store(n).is_some()) =>
        {
            let TypedExprNode::Var(store_name) = &argument.node else {
                unreachable!("guarded above")
            };
            let TypedExprNode::Proj(ProjKey::Field(field)) = &function.node else {
                unreachable!("guarded above")
            };
            expect_no_input(input, "transactional store read")?;
            convert_store_read(argument, store_name, field, ctx)
        }

        // A bare `Transact` never reaches here: `plan_loops` always binds it as
        // `let __hist = Transact{…}`, which the `Let` arm intercepts (building
        // the shared store and registering it) before compiling `bound_expr`.
        TypedExprNode::Transact { .. } => Err(ConversionError::Unsupported(
            "Transact must be bound by a `let __hist = …` (recognition invariant), \
             never compiled as a bare value"
                .into(),
        )),

        // let name = value in body: compile value, push a scope, compile body.
        //
        // After lambda-elim's `λx → let v = def in body  ⟹
        //   let v = (λx→def) in (λx→body[v ↦ x ▷ v])` transformation,
        // `bound_expr` may reference the lambda's parameter (via the
        // point-free `id` builtin) and so needs the surrounding
        // iteration's input stream.  We fan the surrounding `input` out
        // to *both* `bound_expr` and `body` so each can consume it.
        //
        // When `v` is used 0/1 times in `body`, this materialises the
        // iteration twice instead of inlining — a runtime cost we accept
        // for correctness simplicity.  See the matching comment in
        // [`crate::ccl::lambda_elim`]'s let-in-lambda rule.  A `let` inside an
        // element-wise chain is fused into its scalar program instead
        // (`scalar_expr::fuse_prefix`), which reads the definiens once.
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            let mut scope = ctx.enter_scope();
            let body_input =
                compile_let_binding(expr.node_id(), binding, bound_expr, input, &mut scope)?;
            convert_impl(body, body_input, &mut scope)
        }

        // const(c): maps every domain element to the constant value c.
        TypedExprNode::Apply { argument, function }
            if as_builtin(function) == Some(Builtin::Const) =>
        {
            let input = expect_input(input, "const")?;
            let const_op = convert_impl(argument, None, ctx)?;
            Ok(Arc::new(MapResultToConst::new_at(
                input,
                const_op,
                MapResultToConstMode::Replace,
                ctx.level(),
            )))
        }

        // `𝐹 ▷ strength_over`: each input beside each value of the collection `𝐹` gives for
        // it, under that value's key. The input is fanned to the row side and to `𝐹`, and both
        // feed the product directly: no pair is built between them to be taken apart again.
        //
        // With a part, `(𝐹, 𝑝) ▷ strength_over`, the row side is `𝑝` of the input: only the
        // part the values are paired with.
        TypedExprNode::Apply { argument, function }
            if as_builtin(function) == Some(Builtin::StrengthOver) =>
        {
            let input = expect_input(input, "strength_over")?;
            let (source, part) = match &argument.node {
                TypedExprNode::Tuple(operands) => match operands.as_slice() {
                    [source, part] => (source, Some(part)),
                    _ => {
                        return Err(ConversionError::Unsupported(format!(
                            "a `strength_over` with a part takes a source and the part, got `{}`",
                            symbolic(argument)
                        )));
                    }
                },
                _ => (argument.as_ref(), None),
            };
            strength_over_at(input, part, ctx, |slot, ctx| {
                convert_impl(source, Some(slot), ctx)
            })
        }

        // zip(f, g, ...): fan-out — apply each morphism to the same input.
        TypedExprNode::Apply { argument, function }
            if as_builtin(function) == Some(Builtin::Zip) =>
        {
            let input = expect_input(input, "zip")?;
            // The pair sits at the level the zip is converted at. The arms' shapes cannot
            // say: `(sum(g), max(g))` over grouped rows folds the rows within each group, and
            // `(g, [s.qty for s in g])` keeps them, and both pair at the groups' keys.
            let level = ctx.level();
            match &argument.node {
                TypedExprNode::Tuple(elts) => {
                    let consts: Vec<_> = elts.iter().map(is_const).collect();
                    // Zip-with-const fast path: avoid the FanOut+Zip dance
                    // when exactly one arm of a 2-arm zip is a const-lift.
                    // A **leaf** other arm keeps to the generic path: it is a source over
                    // its own domain, so it takes no fanned input, and the pair then sits
                    // at the level the input names rather than under the leaf's own levels
                    // — which is what `zip_arms_at` places and `MapResultToConst` cannot.
                    if elts.len() == 2
                        && let Some(const_idx) = consts.iter().position(|c| c.is_some())
                        && !is_leaf_zip_arm(&elts[1 - const_idx], ctx)
                    {
                        let const_arm = convert_impl(consts[const_idx].unwrap(), None, ctx)?;
                        let mode = if const_idx == 0 {
                            MapResultToConstMode::ZipLeft
                        } else {
                            MapResultToConstMode::ZipRight
                        };
                        let non_const_arm = convert_impl(&elts[1 - const_idx], Some(input), ctx)?;
                        return Ok(Arc::new(MapResultToConst::new_at(
                            non_const_arm,
                            const_arm,
                            mode,
                            level,
                        )));
                    }
                    // Generic path: fan_out the input so every slot shares the
                    // same upstream producer.  The arms' runtime tilings depend
                    // on the upstream `input` — scalar upstream produces scalar
                    // arms, function upstream produces function arms.  `zip_arms_at`
                    // picks the matching combinator.
                    //
                    // A **store-read arm** (`__hist.k`) is a *leaf* source over
                    // its own domain (empty input), not an iteration-driven
                    // morphism — it must not take the fanned input (it would
                    // reject it). This is the cross-domain co-iteration shape: a
                    // commit writer's source `zip((reqs, __cnt.acc))` pairs the
                    // request stream (input-driven) with an induction accumulator
                    // read (leaf) position-by-position; `zip_arms_at` co-aligns them by
                    // domain.
                    let mut readers = ZipReaders::new(input, elts.iter(), ctx);
                    let mut ops = Vec::new();
                    for elt in elts {
                        ops.push(convert_impl(elt, readers.input_for(elt, ctx), ctx)?);
                    }
                    Ok(zip_arms_at(ops, level))
                }
                TypedExprNode::Record(fields) => {
                    // zip(Record({f1: e1, ..., fn: en})) — produced by Record lambda elimination.
                    // Fan the shared input out to each field morphism, then combine into a named Record.
                    // A **leaf** field takes none, on the same rule the tuple arms follow.
                    let mut readers =
                        ZipReaders::new(input, fields.iter().map(|entry| &entry.value), ctx);
                    let ops: Result<Vec<_>, _> = fields
                        .iter()
                        .map(
                            |RecordEntry {
                                 label: name,
                                 value: elt,
                                 ..
                             }| {
                                let arm_input = readers.input_for(elt, ctx);
                                Ok((name.runtime_key(), convert_impl(elt, arm_input, ctx)?))
                            },
                        )
                        .collect();
                    let ops = ops?;
                    Ok(zip_arms_named_at(ops, level))
                }
                other => Err(ConversionError::Unsupported(format!(
                    "zip expects a Tuple or Record argument, got {:?}",
                    other
                ))),
            }
        }

        // `map(𝑓)` applies 𝑓 to the elements of each value, so 𝑓 is converted one level in.
        // The operators themselves apply at any depth, so the input passes straight through.
        TypedExprNode::Apply { argument, function }
            if as_builtin(function) == Some(Builtin::Map) =>
        {
            convert_lifted(argument, Some(expect_input(input, "map")?), ctx)
        }

        // converse translates 1:1 to the Converse operator
        TypedExprNode::Apply { argument, function }
            if as_builtin(function) == Some(Builtin::Converse) =>
        {
            let converse = Arc::new(Converse::new(convert_impl(argument, None, ctx)?));
            if let Some(input) = input {
                Ok(Arc::new(MapResult::new_at(input, converse, ctx.level())))
            } else {
                Ok(converse)
            }
        }

        // N-ary collection union — the value-form node produced by lowering
        // and preserved through lambda elimination (top-level path).
        // Compiles directly to a `UnionOperator` over the N operand
        // collections.
        TypedExprNode::Copair(operands) => {
            if operands.len() < 2 {
                return Err(ConversionError::Unsupported(format!(
                    "copair expects at least 2 inputs, got {}",
                    operands.len()
                )));
            }
            union_operand_ops(
                operands,
                UnionShape::Copair {
                    tags: copair_tags(&expr.ty, operands.len()),
                },
                union_codomain_extent(&expr.ty, ctx)?,
                input,
                ctx,
            )
        }

        // A **disjoint join**: the operands are partial collections over one domain,
        // so the result stays on that domain (`UnionOperator::new_flat`) rather than
        // on a coproduct of their domains. The node says which operation this is, so
        // nothing has to be re-derived here — see [`UnionShape`].
        TypedExprNode::DisjointJoin(operands) => {
            if operands.is_empty() {
                return Err(ConversionError::Unsupported(
                    "disjoint_join expects at least one operand".to_string(),
                ));
            }
            union_operand_ops(
                operands,
                UnionShape::DisjointJoin { over: None },
                union_codomain_extent(&expr.ty, ctx)?,
                input,
                ctx,
            )
        }

        // **A realized conditional keeps the keys of the leg that holds its rows**, under the
        // bound its sum declares: its legs are over the sum's candidates, at most one holds
        // rows, and the value is that leg (`src/ccl/design/collections.md`, "Compiling a
        // conditional collection").
        TypedExprNode::Realized { legs, .. } => realized(legs, expr, input, ctx),

        // `Apply(Tuple(ops), Builtin::Copair)` — the point-free
        // function-form, produced by lambda elimination when a
        // `Copair` appears inside a lambda body whose operands
        // reference the lambda parameter.  Same `UnionOperator` output as
        // the top-level node above.
        TypedExprNode::Apply { argument, function }
            if as_builtin(function) == Some(Builtin::Copair) =>
        {
            let TypedExprNode::Tuple(elts) = &argument.node else {
                return Err(ConversionError::Unsupported(format!(
                    "copair expects a Tuple argument, got {:?}",
                    argument.node
                )));
            };
            if elts.len() < 2 {
                return Err(ConversionError::Unsupported(format!(
                    "copair expects at least 2 inputs, got {}",
                    elts.len()
                )));
            }
            union_operand_ops(
                elts,
                UnionShape::Copair {
                    tags: copair_tags(&expr.ty, elts.len()),
                },
                union_codomain_extent(&expr.ty, ctx)?,
                input,
                ctx,
            )
        }

        // A product of key generators can use each domain both as a source and as
        // a collection read at the product's keys (the general application arm below).
        TypedExprNode::Apply { argument, function }
            if input.is_none() && as_builtin(function) == Some(Builtin::MapDomain) =>
        {
            Ok(Arc::new(MapDomain::new(convert_impl(argument, None, ctx)?)))
        }

        // uncurry(n) flattens n collection levels into one keyed by n-tuples: the outer two
        // levels pair, and each pairing past the first pairs the tuple already built with the
        // next level's key, which `[0] ▷ flatten_domain` splices open. With an input, the
        // flattened collection is read at the input's keys, as every collection-typed
        // application is (the general arm below); a filtered flattening whose keys only the
        // data holds plans that way.
        TypedExprNode::Apply { argument, function }
            if input.is_none()
                && let Some(Builtin::Uncurry(n)) = as_builtin(function) =>
        {
            let mut op = convert_impl(argument, None, ctx)?;
            for step in 0..n - 1 {
                op = Arc::new(Uncurry::new(op));
                if step > 0 {
                    op = Arc::new(FlattenTupleDomain::new(op, vec![0]));
                }
            }
            Ok(op)
        }

        // iterate(p): the chain-head iteration-source marker emitted by
        // planning at every iteration site.
        //
        // `argument` is the predicate `D ⇒ Bool` (a closed combinator chain
        // after lambda elimination), and `function` is `Builtin::Iterate`.
        // The result of `Apply(p, Iterate)` represents the refined-domain
        // iteration source `{D | p} ⤇ {D | p}`.
        //
        // Iterate is strictly chain-head: it asserts `input.is_none()`.
        // Mid-chain filters use the separate `Builtin::Restrict` arm
        // below, which takes the upstream as `input=Some(_)`.
        //
        // The iteration is started by building
        // `IterateExtent::new(extent_of(D))` and either:
        // - returning it directly when the predicate is trivially
        //   `λ _ → true` (recognised by [`is_trivially_true_predicate`])
        //   — no filter tile needed, or
        // - compiling the predicate against that iteration as its input
        //   stream and wrapping in a `Restrict` tile that derives the
        //   surviving-domain identity from the predicate's boolean
        //   codomain.
        TypedExprNode::Apply { argument, function }
            if as_builtin(function) == Some(Builtin::Iterate) =>
        {
            expect_no_input(input, "iterate")?;
            let predicate = argument.as_ref();
            let domain_ty = predicate.ty.domain().ok_or_else(|| {
                ConversionError::TypeError(format!(
                    "iterate predicate must be a function type, got {}",
                    predicate.ty
                ))
            })?;
            let extent = ctx.key_extent_of(&domain_ty)?;
            let pred_input: Arc<dyn TileOperator> = Arc::new(IterateExtent::new(extent));
            if is_trivially_true_predicate(predicate) {
                return Ok(pred_input);
            }
            restrict_domain(predicate, pred_input, ctx)
        }

        // restrict(p): mid-chain filter form.  Requires `input=Some(_)`;
        // compiles the predicate against the upstream input and wraps in
        // a `Restrict` tile.  Chain-head iteration is the separate
        // `Builtin::Iterate` arm above.
        TypedExprNode::Apply { argument, function }
            if as_builtin(function) == Some(Builtin::Restrict) =>
        {
            let upstream = expect_input(input, "restrict")?;
            restrict_domain(argument, upstream, ctx)
        }

        // filter_values(p): the **value-preserving** mid-chain filter. Requires `input=Some(_)`,
        // the collection to filter, and keeps each surviving entry's value, where `restrict`
        // would return the domain identity for a source a map re-indexes. It masks the keys
        // its elements stand at; under `map`, which converts it one level in, those are the
        // keys of each element collection. An element-wise predicate over a column runs inside
        // the `Filter`; any other predicate is a second stream, so the fed input is fanned to
        // the value stream and the predicate.
        TypedExprNode::Apply { argument, function }
            if as_builtin(function) == Some(Builtin::FilterValues) =>
        {
            let upstream = expect_input(input, "filter_values")?;
            let masked = ctx.level().enclosing().ok_or_else(|| {
                ConversionError::TypeError(
                    "`filter_values` filters the keys its elements stand at, and a scalar has \
                     none"
                        .to_string(),
                )
            })?;
            // An element-wise predicate over a column fuses to one program that the filter applies
            // to the input's own values, so the input is read once. A read of a `Bool` in each
            // element is one such program.
            let steps = match &argument.node {
                TypedExprNode::Compose(elems) => elems.as_slice(),
                _ => std::slice::from_ref(&**argument),
            };
            if let Some(fused) = fusable_predicate(steps, upstream.tiling(), ctx)
                .filter(|fused| fused.consumed == steps.len())
            {
                assert!(
                    matches!(fused.codomain, Extent::Base(BaseType::Bool)),
                    "a filter's predicate answers booleans, got {}",
                    fused.codomain
                );
                return Ok(Arc::new(Filter::over_values(
                    upstream,
                    fused.program,
                    masked,
                )));
            }
            // `Memo` the shared upstream: `Filter` pulls it as both the value stream
            // and (through the predicate) the boolean stream, and the transaction
            // writer re-pulls the body once per proposal — without the memo the two
            // fan slots desync (one sees a position the other has already
            // consumed).
            let fan = Arc::new(FanOut::new(Arc::new(Memo::new(upstream))));
            let pred_op = convert_impl(argument, Some(fan.slot()), ctx)?;
            Ok(Arc::new(Filter::new_at(fan.slot(), pred_op, masked)))
        }

        // cast(value): pure type-level assertion — re-views `value` under
        // the (refined) `target` type (set at lowering time by
        // [`crate::ccl::ccl_utils::make_cast`]).  Runtime semantics is
        // identity: compile the value and discard the wrapper.  The
        // refinement encoded in the type has already been consumed by
        // planning to produce any necessary `iterate(predicate)` or
        // specialized join chain — by op-conversion time the cast is
        // value-level inert.
        TypedExprNode::Cast { value, .. } => convert_impl(value, input, ctx),

        // If we are applying an aggregate, then it is a global aggregate that should use the Aggregate operator.
        TypedExprNode::Apply { argument, function }
            if let Some(kind) = as_builtin(function).and_then(|b| b.as_aggregate()) =>
        {
            expect_no_input(input, "scalar aggregate")?;
            let input = convert_impl(argument, None, ctx)?;
            apply_aggregate(input, kind)
        }

        // `FinalOrDefault` is the stream-to-scalar primitive that extracts the
        // codomain value at the final position of an iteration stream. Compiles
        // directly to the `ExtractFinal` tile operator.
        //
        // **Two argument shapes.** A 2-element `Tuple([stream, default])` falls back
        // to `default` when the stream is empty — the guard-`Case` C-form, whose
        // trailing `true` arm supplies it, and the mutation loop whose pre-loop
        // accumulator does. A **bare stream** declares the source *total*: an
        // exhaustive tag partition always covers exactly one position, so there is
        // no empty case and no default value has to be invented.
        TypedExprNode::Apply { argument, function }
            if as_builtin(function) == Some(Builtin::FinalOrDefault) =>
        {
            expect_no_input(input, "final_or_default")?;
            match &argument.node {
                TypedExprNode::Tuple(elts) if elts.len() == 2 => {
                    let stream_op = convert_impl(&elts[0], None, ctx)?;
                    let default_op = convert_impl(&elts[1], None, ctx)?;
                    Ok(Arc::new(ExtractFinal::new(stream_op, default_op)))
                }
                TypedExprNode::Tuple(elts) => Err(ConversionError::Unsupported(format!(
                    "FinalOrDefault with a Tuple argument expects 2 elements, got {}",
                    elts.len()
                ))),
                _ => Ok(Arc::new(ExtractFinal::without_default(convert_impl(
                    argument, None, ctx,
                )?))),
            }
        }

        // `GetPrevSeq` is a letrec guard accessor, never compiled directly:
        // pattern recognition (a `get_prev_seq`-causal self-cycle → the
        // induction-store engine) consumes it before op-conversion. Reaching this
        // arm means a `LetRec` group escaped recognition — a compiler bug,
        // reported explicitly rather than falling through to the generic
        // Apply arm. Recognition lands with the unified phase
        // (`src/ccl/design/mutability.md`).
        TypedExprNode::Apply { function, .. }
            if as_builtin(function) == Some(Builtin::GetPrevSeq) =>
        {
            Err(ConversionError::Unsupported(
                "get_prev_seq reached operator conversion — letrec pattern \
                 recognition (the unified phase, src/ccl/design/mutability.md) \
                 must consume it before this pass"
                    .into(),
            ))
        }

        // `GetPrevTxn` is the transaction-domain guard accessor — like
        // `GetPrevSeq`, letrec pattern recognition (the commit-operator
        // complex) consumes it before op-conversion. Reaching this arm means a
        // transactional `LetRec` group escaped recognition — a compiler bug.
        TypedExprNode::Apply { function, .. }
            if as_builtin(function) == Some(Builtin::GetPrevTxn) =>
        {
            Err(ConversionError::Unsupported(
                "get_prev_txn reached operator conversion — letrec pattern \
                 recognition (the unified phase, src/ccl/design/mutability.md) \
                 must consume it before this pass"
                    .into(),
            ))
        }

        // `begin` is the transaction commit-time oracle — opaque and consumed by
        // letrec pattern recognition (which reads the writer off the commit-record
        // binding and discards the `begin`/`store(t)` plumbing). Reaching this arm
        // means a transactional `LetRec` group escaped recognition — a compiler bug.
        TypedExprNode::Apply { function, .. }
            if matches!(as_builtin(function), Some(Builtin::BeginTxn { .. })) =>
        {
            Err(ConversionError::Unsupported(
                "begin (the transaction commit-time oracle) reached operator \
                 conversion — letrec pattern recognition (the unified phase, \
                 src/ccl/design/mutability.md) must consume it before this pass"
                    .into(),
            ))
        }

        // In function position a history is read at the supplied keys, as for any map.
        TypedExprNode::Apply { argument, function }
            if input.is_none() && as_builtin(function) == Some(Builtin::HistoryRead) =>
        {
            convert_cell_history(argument, None, ctx)
        }

        TypedExprNode::Apply { argument, function }
            if input.is_none()
                && let Some(Builtin::EditHistoryRead(delay)) = as_builtin(function) =>
        {
            let row = expr.ty.codomain().expect("an edit history is a collection");
            convert_cell_history(
                argument,
                Some((ctx.extent_of(&row)?, MapProjection::Edits { delay })),
                ctx,
            )
        }
        TypedExprNode::Apply { argument, function }
            if input.is_none() && as_builtin(function) == Some(Builtin::MapTransitionsRead) =>
        {
            let row = expr
                .ty
                .codomain()
                .expect("a transition history is a collection");
            convert_cell_history(
                argument,
                Some((ctx.extent_of(&row)?, MapProjection::Transitions)),
                ctx,
            )
        }
        TypedExprNode::Builtin(Builtin::TxnOrigin) => {
            expect_no_input(input, "txn_origin")?;
            Ok(Arc::new(Constant::new(Value::UInt(0), Extent::UInt)))
        }

        // `final_read` is the terminal read of a store key: a sample of the key's carried
        // value at the position its own writers finish, a commit key's `await_final` or an
        // induction accumulator's trailing read. The position comes from the store's
        // closure, so it is compiled here, to a `StoreFinalRead` over the store slot.
        TypedExprNode::Apply { argument, function }
            if as_builtin(function) == Some(Builtin::FinalRead) =>
        {
            // A collection-valued key's read stands in function position like any other
            // collection-typed `Apply` (the arm below): an input is a domain to look it up at.
            if let Some(input) = input {
                if !expr.ty.is_collection() {
                    return Err(ConversionError::Unsupported(
                        "final_read requires empty input".into(),
                    ));
                }
                let collection = convert_impl_inner(expr, None, ctx)?;
                return Ok(Arc::new(MapResult::new_at(input, collection, ctx.level())));
            }
            let Some((store_name, field)) = as_store_read(argument, ctx) else {
                return Err(ConversionError::Unsupported(
                    "final_read's operand is not a store history binding — `transact_phase` \
                     and `mut_elim` mint it naming one (src/ccl/design/mutability.md, \
                     \"`await_final`\")"
                        .into(),
                ));
            };
            convert_store_settled_read(argument, &store_name, &field, ctx)
        }

        // `await_final` is a surface marker: `transact_phase` replaces each occurrence
        // with `final_read` over the mutable variable's history binding (or, for a
        // writer-free mutable variable, with its seed). Reaching this arm means a marker
        // escaped that phase — a compiler bug, not an unsupported program, since the
        // phase asserts its own absence on the way out.
        TypedExprNode::Apply { function, .. }
            if as_builtin(function) == Some(Builtin::AwaitFinal) =>
        {
            Err(ConversionError::Unsupported(
                "await_final (the terminal mutable variable read) reached operator conversion — \
                 `transact_phase` must resolve it to a terminal read over the mutable variable's \
                 history binding (src/ccl/design/mutability.md, \"`await_final`\") before this pass"
                    .into(),
            ))
        }

        TypedExprNode::Apply { function, argument } if is_applied_flatten_domain(function) => {
            expect_no_input(input, "flatten_domain")?;
            convert_flatten_domain(function, argument, ctx)
        }

        TypedExprNode::Apply { function, argument } if is_applied_permute_domain(function) => {
            expect_no_input(input, "permute_domain")?;
            convert_permute_domain(function, argument, ctx)
        }

        // A **partially applied** checked lookup: `𝑐 ▷ curry(lookup?)` is the morphism "look a
        // key up in `𝑐`", so this node arrives with the keys as its input. `simplify`'s
        // `try_partial_lookup` mints it wherever the collection does not vary, which is what
        // lets the collection be compiled once and read per key — a streamed collection
        // cannot be replicated into every row, since broadcasting copies a single value.
        TypedExprNode::Apply { argument, function }
            if as_curried_builtin(function) == Some(Builtin::LookupChecked) =>
        {
            let keys = expect_input(input, "partial checked lookup")?;
            let key_ty = expr.ty.domain().ok_or_else(|| {
                ConversionError::TypeError(format!(
                    "`c ▷ curry(lookup?)` must have function type, got {}",
                    expr.ty
                ))
            })?;
            let keys = if ctx.extent_of(&key_ty)?.holds_a_collection() {
                MaterializeValue::when_needed(keys, ctx.level())
            } else {
                keys
            };
            let option_ty = expr.ty.codomain().ok_or_else(|| {
                ConversionError::TypeError(format!(
                    "`c ▷ curry(lookup?)` must have function type, got {}",
                    expr.ty
                ))
            })?;
            let option_extent = ctx.extent_of(&option_ty)?;
            let collection = convert_impl(argument, None, ctx)?;
            Ok(Arc::new(
                CheckedLookup::split(collection, keys, &option_extent)
                    .map_err(ConversionError::Unsupported)?,
            ))
        }

        // The **checked lookup** with both operands syntactic: `(𝑐, 𝑘) ▷ lookup?` where the
        // pair is still a term, so each leg compiles as its own source and the collection is
        // read once rather than lifted into every row. This is the shape a lookup at a point
        // takes. Where the pair has already been assembled into a collection of `(collection,
        // key)` rows, the bare-`lookup?` arm below takes over.
        TypedExprNode::Apply { argument, function }
            if matches!(
                &function.node,
                TypedExprNode::Builtin(Builtin::LookupChecked)
            ) && matches!(&argument.node, TypedExprNode::Tuple(_)) =>
        {
            expect_no_input(input, "checked lookup")?;
            let TypedExprNode::Tuple(pair) = &argument.node else {
                unreachable!("guarded above")
            };
            let [coll_expr, key_expr] = pair.as_slice() else {
                return Err(ConversionError::Unsupported(format!(
                    "`lookup?` takes exactly a collection and a key, got {} operands",
                    pair.len()
                )));
            };
            let option_extent = ctx.extent_of(&expr.ty)?;
            let collection = convert_impl(coll_expr, None, ctx)?;
            let keys = MaterializeValue::when_needed(
                convert_impl(key_expr, None, ctx)?,
                CurryLevel::OUTERMOST,
            );
            Ok(Arc::new(
                CheckedLookup::split(collection, keys, &option_extent)
                    .map_err(ConversionError::Unsupported)?,
            ))
        }

        // A correlated inner comprehension whose type is dependent, which planning keeps as
        // one node because the chain it rewrites other sites to has no spelling for a domain
        // narrowed by its input (`src/ccl/planning/correlated.rs`). It converts to the
        // operators that chain does.
        TypedExprNode::Apply { argument, function }
            if as_builtin(function) == Some(Builtin::CurryOver) =>
        {
            let outer = expect_input(input, "curry_over")?;
            let TypedExprNode::Tuple(operands) = &argument.node else {
                return Err(ConversionError::Unsupported(format!(
                    "`curry_over` takes its source and its morphism as a pair, got `{}`",
                    symbolic(argument)
                )));
            };
            let [source, morphism] = operands.as_slice() else {
                return Err(ConversionError::Unsupported(format!(
                    "`curry_over` takes exactly a source and a morphism, got {} operands",
                    operands.len()
                )));
            };
            // The source is the **family** of key collections, one per enclosing value: a
            // dependent tuple's second component (`src/ccl/planning/correlated.rs`,
            // `keys_family`), or `const(𝐾)` where every row reads one collection. Each row
            // goes beside its own collection, `𝐹 ▷ strength_over`.
            let pairs = strength_over_at(outer, None, ctx, |slot, ctx| {
                convert_impl(source, Some(slot), ctx)
            })?;
            // The morphism runs once per pair, over the iteration `strength_over` appends.
            convert_lifted(morphism, Some(pairs), ctx)
        }

        // A curried morphism composed onto a collection is a correlated inner comprehension,
        // which planning rewrites through `strength_over` (`src/ccl/planning/correlated.rs`). One
        // reaching here is a site planning did not rewrite.
        TypedExprNode::Apply { argument, function }
            if as_builtin(function) == Some(Builtin::Curry)
                && input.is_some()
                && as_builtin(argument).is_none() =>
        {
            Err(ConversionError::Unsupported(format!(
                "a curried morphism planning did not rewrite through `strength_over`: `{}`",
                symbolic(expr)
            )))
        }

        TypedExprNode::Apply { argument, function } => {
            // An `Apply` whose type is a collection sits in function position as a free
            // [`TypedExprNode::Var`] does below, whatever its function: an input reaching it
            // is a domain to look the collection up at, `λ 𝑥 → (arg ▷ f)(𝑥)`. A filter over a
            // product's component plans as `iterate ▷ (𝑠 ≫ 𝑝) ▷ restrict ≫ 𝑠` with `𝑠` such an
            // `Apply`, and its second `𝑠` reaches here. An input reaching any other `Apply`
            // is an iteration planning left out.
            //
            // `box` is the identity, and `unbox` re-views the keys of the `box` it is given, so
            // an input passes through either to the collection beneath, which looks itself up
            // at it.
            if input.is_some() {
                let boxes = |e: &Expr| {
                    matches!(&e.node, TypedExprNode::Apply { function, .. }
                        if as_builtin(function) == Some(Builtin::Box))
                };
                match as_builtin(function) {
                    Some(Builtin::Box) => return convert_impl(argument, input, ctx),
                    Some(Builtin::Unbox) if boxes(argument) => {
                        return convert_impl(argument, input, ctx);
                    }
                    _ => {}
                }
            }
            if let Some(input) = input {
                if !expr.ty.is_collection() {
                    return Err(ConversionError::Unsupported(format!(
                        "Only higher-order combinators (map, const, zip) can take an input \
                         operator; found input for non-combinator {}",
                        symbolic(function)
                    )));
                }
                let collection = convert_impl_inner(expr, None, ctx)?;
                return Ok(Arc::new(MapResult::new_at(input, collection, ctx.level())));
            }
            // The argument is a root, a stream of its own, so the function applied to it
            // runs over the root's iteration rather than the enclosing node's. An applied
            // `variant_wrap` takes its argument whole as the payload, so none of the
            // argument's levels stand above it.
            let arg = convert_impl(argument, None, ctx)?;
            let whole_payload = matches!(as_builtin(function), Some(Builtin::VariantWrap(_)));
            let level = CurryLevel::new(usize::from(argument.ty.is_collection() && !whole_payload));
            convert_at(function, Some(arg), level, ctx)
        }

        // Standalone projection morphism: project field _n from codomain of input.
        TypedExprNode::Proj(ProjKey::Index(n)) => proj_named_field(
            expect_input(input, &format!("Proj({n})"))?,
            &tuple_field(*n),
            ctx.level(),
        ),

        TypedExprNode::Proj(ProjKey::Field(name)) => proj_named_field(
            expect_input(input, &format!("Proj({name})"))?,
            &name.runtime_key(),
            ctx.level(),
        ),

        TypedExprNode::Var(name) => {
            let Some(binding) = ctx.lookup(name) else {
                return Err(ConversionError::Unsupported(format!(
                    "unrecognised Var({name}) in λ-free CCL"
                )));
            };
            let op = ctx.slot_read_by(&binding.fan, expr);
            let depth = binding.depth;
            match binding.kind {
                // A free binding is a standalone function: under an iteration it is applied
                // pointwise via `MapResult`.
                BindingKind::Free => Ok(match input {
                    None => op,
                    Some(input) => Arc::new(MapResult::new_at(input, op, ctx.level())),
                }),
                BindingKind::Aligned => {
                    // Aligned to an iteration outside this one: the tile is keyed by that
                    // iteration's positions where the consumer here runs over these, so it is
                    // lifted once per iteration between the two. Read through, the two
                    // domains disagree at whatever pairs them.
                    let op = ctx.iterations[depth..]
                        .iter()
                        .try_fold(op, lift_into_iteration)?;
                    let lifted_level = binding
                        .level
                        .map(|bound_at| bound_at.index() + (ctx.iterations.len() - depth));
                    match input {
                        // Deeper still, the reference stands under a comprehension's map,
                        // whose input holds a collection beneath each of the binding's rows.
                        // Read through, the binding is one level short of whatever pairs it
                        // with the map's values.
                        Some(input)
                            if let Some(from) = lifted_level
                                && ctx.level().index() > from =>
                        {
                            lift_into_level(op, input, CurryLevel::new(from), ctx.level())
                        }
                        // Under a key-narrowing step it was not bound under — a `Case` arm's
                        // `filter_values`, a `variant_project` — the binding holds keys the
                        // reader's input does not. Pairing the two keeps the binding's values
                        // at the input's keys, which `Zip` intersects.
                        Some(input)
                            if depth == ctx.iterations.len() && ctx.narrowed > binding.narrowed =>
                        {
                            let level = ctx.level();
                            proj_named_field(
                                zip_arms_at(vec![input, op], level),
                                &tuple_field(1),
                                level,
                            )
                        }
                        // Read through: the binding already varies in lockstep with the
                        // surrounding iteration, so the slot the enclosing `Let` fanned for
                        // this position is surplus. Dropping it is all it takes: the graph is
                        // walked from the sinks, and nothing holds this slot.
                        _ => Ok(op),
                    }
                }
            }
        }

        // The empty map is a **producer**, so it takes no input to compose with — unlike
        // every other standalone builtin below, which transforms one.
        //
        // Its extent comes from its type, for the reason `Constant::new` states: a value
        // does not determine one, and here there is not even an entry to read a key or a
        // value off. Realization has resolved the witness by now, so the type names the
        // key and value the annotation supplied, and the two columns are born at those.
        TypedExprNode::Builtin(Builtin::EmptyMap) => {
            expect_no_input(input, "empty_map")?;
            // `Constant::from_bindings` panics unless the extent is a function, so the shape is
            // decided here and a non-collection one is reported rather than aborting the
            // compile — the same treatment the `LoadFrom` arm gives it.
            let extent = ctx.extent_of(&expr.ty)?;
            if !matches!(extent, Extent::Function { .. }) {
                return Err(ConversionError::TypeError(format!(
                    "`empty_map()` is a collection, so its type is a function; this one is \
                     {extent:?}"
                )));
            }
            Ok(Arc::new(Constant::from_bindings(
                Value::Function(Vec::new()),
                extent,
            )))
        }

        // Standalone reference to a built-in primitive — composed with an
        // input rather than applied directly.
        TypedExprNode::Builtin(b) => {
            let input = expect_input(input, &format!("Builtin({})", b.name()))?;
            match b {
                Builtin::Id => Ok(input),
                // `strength_over` takes its function as an argument, converted where it is
                // applied; a bare one has none to pair with.
                Builtin::StrengthOver => Err(ConversionError::Unsupported(
                    "`strength_over` takes the function to a collection it pairs with".into(),
                )),
                // Entering a sum is the identity at runtime. A sum's value is a domain paired
                // with a collection over it, and a collection carries its own domain, so the
                // witness is recoverable from the value and nothing represents it separately
                // (`src/ccl/design/mutability.md`, "A mutable collection's key set varies with
                // the position"). Every `box` reaches here except a realized arm's.
                Builtin::Box => Ok(input),
                // **`unbox(𝑐)` is tiled at its witness's bound**, the extent its type
                // `σ₁(𝑐) ⤇ 𝑉` converts to, so a key typed by the witness applies to it: a
                // `[1, 2]` bound as a `List(Int)` ranges over `UInt`, not `0..2`. A one-leg
                // flat merge at the bound is that re-view, as realization's merge of several
                // legs is (`src/ccl/design/collections.md`, "A projection at runtime"). An
                // input already at the bound, a keyed sum's, is passed through.
                Builtin::Unbox => {
                    let unboxed = expr.ty.codomain().ok_or_else(|| {
                        ConversionError::TypeError(format!(
                            "`unbox` is a function to a collection; its type is {}",
                            expr.ty
                        ))
                    })?;
                    // A witness ranging over every type bounds no key type, so there is nothing
                    // to re-view the keys at: they keep the extent the input gives them, which
                    // is the value's own.
                    if let Some(Type::WitnessProjection(p)) =
                        unboxed.domain().as_ref().map(Type::peel_refinements)
                        && p.witness()
                            .is_some_and(|w| matches!(w.type_kind(), crate::ccl::TypeKind::Type))
                    {
                        return Ok(input);
                    }
                    let Extent::Function { domain, .. } = ctx.extent_of(&unboxed)? else {
                        unreachable!("an unboxed sum converts to a function extent: {unboxed}")
                    };
                    // Only the keys are re-viewed: the values keep the extent the input gives
                    // them, rows of a jagged collection included. A collection materialized
                    // into a value carries its keys in the value, which a column's extent bounds
                    // without enumerating, so it passes through.
                    let Tiling::DataFunction {
                        codomain: values, ..
                    } = input.tiling().values_at(ctx.level())
                    else {
                        return Ok(input);
                    };
                    let values = values.extent();
                    if input.tiling().domain_extent().as_ref() == Some(&*domain) {
                        Ok(input)
                    } else if let Some(keys) = input
                        .tiling()
                        .values_at(ctx.level())
                        .domain_extent()
                        .filter(|keys| !domain.includes(keys))
                    {
                        // A flat merge re-views keys at a bound that includes them. A witness
                        // erased to its one candidate can bound them more tightly than a
                        // collection read out of a row of collections tiles them, and
                        // narrowing is not a re-view.
                        Err(ConversionError::Unsupported(format!(
                            "`unbox` narrowing keys tiled as {keys} to its witness's bound \
                             {domain} is not supported yet"
                        )))
                    } else {
                        Ok(Arc::new(UnionOperator::new_flat_over(
                            vec![input],
                            Some(*domain),
                            values,
                            ctx.level(),
                        )))
                    }
                }
                // `insert(m, k, v)` — pointwise over the zipped `(collection, key, value)`
                // triple, one map in and one map out, the same shape a binop takes over its
                // pair. The output extent is the node's own codomain: a keyed sum's extent
                // is its key type mapped to its value type, so the cell it describes is the
                // map this produces.
                // `remove(m, k)` takes the same shape over the `(collection, key)` pair.
                Builtin::Insert | Builtin::Remove => {
                    let out_extent = expr.ty.codomain().ok_or_else(|| {
                        ConversionError::TypeError(format!(
                            "{} must have function type, got {}",
                            b.name(),
                            expr.ty
                        ))
                    })?;
                    let codomain = ctx.extent_of(&out_extent)?;
                    let function = if matches!(b, Builtin::Insert) {
                        FunctionDef::Insert
                    } else {
                        FunctionDef::Remove
                    };
                    Ok(map_function(input, function, codomain, ctx.level()))
                }
                // `lookup?` over an assembled collection of `(collection, key)` rows — what the
                // point-free form of a lookup inside an iteration composes to. The two
                // collection layouts arrive at field 0 as a function tile or boxed map cells.
                Builtin::LookupChecked => {
                    let option_ty = expr.ty.codomain().ok_or_else(|| {
                        ConversionError::TypeError(format!(
                            "`lookup?` must have function type, got {}",
                            expr.ty
                        ))
                    })?;
                    let option_extent = ctx.extent_of(&option_ty)?;
                    Ok(Arc::new(
                        CheckedLookup::paired(input, &option_extent)
                            .map_err(ConversionError::Unsupported)?,
                    ))
                }
                // Both act on the collection each row of the input holds, beneath the levels
                // it is converted under: a group-by whose key or source varies with an enclosing row
                // inverts each row's collection on its own.
                Builtin::MapDomain => Ok(Arc::new(MapDomain::new_at(input, ctx.level()))),
                Builtin::Converse => Ok(Arc::new(Converse::new_at(input, ctx.level()))),
                // `variant_project(c)` consumes the fed scrutinee stream and
                // narrows it to that tag's restricted sub-domain, yielding the
                // arm's inner payload column. The union extents come from the fed
                // input's `Scalar(Union)` tiling, and the arms are keyed by tag all
                // the way through — nothing is erased to a position here.
                Builtin::VariantProject(tag) => {
                    // The scrutinee is either a bare `Scalar(Union)` (the
                    // `VariantCtor` shape) or a union *stream* `DataFunction {
                    // D ⇒ Scalar(Union) }` (a variant field of a record stream);
                    // `VariantProject` derives its output domain from whichever.
                    let ok = match input.tiling() {
                        t @ (Tiling::Scalar(_) | Tiling::Union(_)) => is_a_union(t),
                        // The union sits under the levels the scrutinee stands at, however
                        // many: a decision stream inside a nest carries one per innermost
                        // position, and the projection leaves the levels above it alone.
                        t @ Tiling::DataFunction { .. } => is_a_union(t.deepest_values()),
                        _ => false,
                    };
                    if !ok {
                        return Err(ConversionError::TypeError(format!(
                            "variant_project({tag}) expects a union scrutinee, got {}",
                            input.tiling()
                        )));
                    }
                    // `VariantProject` reads its level off the scrutinee's tiling, where the
                    // union stands beneath every level. A step taking each element of the
                    // levels it is converted under sees that union at its own level, so a
                    // mismatch is a step converted at the wrong level.
                    debug_assert_eq!(
                        CurryLevel::values_of(input.tiling()),
                        ctx.level(),
                        "variant_project({tag}) converted at a level other than its scrutinee's \
                         union, {}",
                        input.tiling()
                    );
                    // The projected arm's extent comes from this node's codomain:
                    // the scrutinee may be a width-subtype that never carries the
                    // tag, in which case its extent has no arm to read it from.
                    let payload_ty = expr.ty.codomain().ok_or_else(|| {
                        ConversionError::TypeError(format!(
                            "variant_project({tag}) node must have a function type, got {}",
                            expr.ty
                        ))
                    })?;
                    let payload_extent = ctx.extent_of(&payload_ty)?;
                    Ok(Arc::new(VariantProject::new(
                        input,
                        tag.clone(),
                        payload_extent,
                    )))
                }
                // A reading at each position its input holds: the run records one value per
                // position and call path.
                Builtin::Reading(reading) => {
                    let source = ctx.reading_source(reading);
                    Ok(Arc::new(if ctx.in_attempts {
                        Readings::in_attempts(input, source, ctx.level())
                    } else {
                        Readings::at(input, source, ctx.level())
                    }))
                }
                // `variant_is(c)` — the total tag test. Same scrutinee shapes as
                // `variant_project(c)`, but every key of the domain is answered,
                // which is what a writer decision's guard position takes.
                Builtin::VariantIs(tag) => {
                    if !is_a_union(input.tiling().deepest_values()) {
                        return Err(ConversionError::TypeError(format!(
                            "variant_is({tag}) expects a union scrutinee, got {}",
                            input.tiling()
                        )));
                    }
                    Ok(Arc::new(VariantIs::new(input, tag.clone())))
                }
                // `variant_wrap(c)` — the point-free constructor. Consumes the fed
                // payload stream and injects it at tag `c`. The union extents come
                // from the node's codomain (`P_c ⇒ Union`); the
                // existing `VariantWrap` tile wraps the payload stream element-wise
                // (preserving its domain), so it composes as `payload ≫ variant_wrap`.
                Builtin::VariantWrap(tag) => {
                    let codomain = expr.ty.codomain().ok_or_else(|| {
                        ConversionError::TypeError(format!(
                            "variant_wrap({tag}) node must have a function type, got {}",
                            expr.ty
                        ))
                    })?;
                    let union_ty = codomain.peel_refinements().structure();
                    let Type::Variant(variants, _) = &*union_ty else {
                        return Err(ConversionError::TypeError(format!(
                            "variant_wrap({tag}) codomain must be a Variant, got {codomain}"
                        )));
                    };
                    // Keep the tags: they are the arm identities the constructed
                    // column is keyed by.
                    let mut variant_extents = Vec::with_capacity(variants.len());
                    for (k, t) in variants {
                        variant_extents.push((k.clone(), ctx.extent_of(t)?));
                    }
                    // The levels above the payload stand; the payload's own are what becomes
                    // one union column. The tiling cannot say which is which, since a
                    // collection of payloads and a payload that is itself a collection are
                    // both collections, so the level is the one the wrap is converted at.
                    Ok(Arc::new(VariantWrap::new_at(
                        input,
                        tag.clone(),
                        TagMap::from_arms(variant_extents),
                        ctx.level(),
                    )))
                }
                Builtin::Primitive(p) => {
                    let codomain = match expr.ty.codomain() {
                        Some(codomain) => ctx.extent_of(&codomain)?,
                        None => {
                            return Err(ConversionError::TypeError(format!(
                                "{} must have a function type, got {}",
                                p.spelling(),
                                expr.ty
                            )));
                        }
                    };
                    apply_primitive(input, *p, codomain, ctx.level())
                }
                b if let Some(op) = builtin_to_binop(b.clone()) => {
                    apply_binop(input, op, ctx.level())
                }
                b if let Some(op) = builtin_to_unaryop(b.clone()) => {
                    apply_unaryop(input, op, ctx.level())
                }
                // If we have reached here, we are composing with sum, not applying it, so we are doing a MapAggregate
                b if let Some(kind) = b.as_aggregate() => Ok(Arc::new(MapExtractAggregate::new(
                    Arc::new(MapAggregate::new(input, kind)),
                    kind,
                ))),
                // Composed rather than applied would be a reduction per enclosing position, which
                // nothing mints: a loop's trailing read is `final_read`, and a guard-`Case`
                // is applied to its stream and its default.
                Builtin::FinalOrDefault => Err(ConversionError::Unsupported(format!(
                    "final_or_default composed over {} — only its applied form is a reduction",
                    input.tiling()
                ))),
                // Composed, `uncurry(n)` flattens each row's nested collection beneath the levels
                // that stand above it: a flattening an enclosing comprehension maps over its rows.
                // It pairs and splices as the applied form does, each step at those levels.
                Builtin::Uncurry(n) => {
                    let mut op: Arc<dyn TileOperator> = input;
                    for step in 0..n - 1 {
                        op = Arc::new(Uncurry::new_at(op, ctx.level()));
                        if step > 0 {
                            op = Arc::new(FlattenTupleDomain::new_at(op, vec![0], ctx.level()));
                        }
                    }
                    Ok(op)
                }
                // `apply` over `(key, collection)` rows reads each key in its row's collection.
                // A collection is a data function, so applying one at a key its type keeps in
                // the domain is the total lookup. A compute function has no compiled form as a
                // value, so applying one stays unsupported.
                Builtin::Apply if applies_a_collection(&expr.ty) => Ok(Arc::new(
                    Lookup::new_at(input, ctx.level()).map_err(ConversionError::Unsupported)?,
                )),
                // Composed, `copair` concatenates the pair of collections each row of its input
                // holds: a `++` whose operands read a transaction's or a loop's row, which lambda
                // elimination lifts to `(f, g) ▷ zip ≫ copair`. That is a copairing beneath a
                // standing level, and the tagged union merges only at the outermost one.
                Builtin::Copair => Err(ConversionError::Unsupported(format!(
                    "a `++` whose operands depend on the row of an enclosing loop or \
                     transaction: a copairing beneath a standing level over {} is not built yet",
                    input.tiling()
                ))),
                _ => Err(ConversionError::Unsupported(format!(
                    "unsupported Builtin({}) in λ-free CCL",
                    b.name()
                ))),
            }
        }

        // List literal: materialise as Function(UIntRange(n), T).
        TypedExprNode::List(elts) => {
            // The element extent comes from the list's own type — see
            // `compile_list_fn` for why a value cannot supply it.
            let elt_extent = match ctx.extent_of(&expr.ty)? {
                Extent::Function { codomain, .. } => *codomain,
                other => {
                    return Err(ConversionError::TypeError(format!(
                        "a list literal's type is a function from its index set to its \
                         element type, got extent {other}"
                    )));
                }
            };
            let fn_const = compile_list_fn(elts, elt_extent)?;
            let index_stream = input.ok_or_else(|| {
                ConversionError::Unsupported(
                    "list literal reached op-conversion without an input — planning \
                     should have inserted iterate(_) before any standalone List"
                        .into(),
                )
            })?;
            Ok(Arc::new(MapResult::new_at(
                index_stream,
                fn_const,
                ctx.level(),
            )))
        }

        // Tuple: compile to a record.
        //
        // Zipped tuples are handled by the zip rule earlier; this case fires when a
        // `Tuple` appears as the argument of a non-Zip Apply (e.g.
        // `Apply(Tuple([acc, i]), Builtin(BinOp(Add)))` after lambda-elim of
        // `acc + i`). Each component compiles as the term it is, and
        // [`build_product`] assembles them by the node's extent.
        TypedExprNode::Tuple(elts) => {
            expect_no_input(input, "tuple literal")?;
            let ops: Result<Vec<_>, _> = elts
                .iter()
                .map(|elt| convert_impl(elt, None, ctx))
                .collect();
            build_product(
                ops?.into_iter()
                    .enumerate()
                    .map(|(i, op)| (tuple_field(i), op))
                    .collect(),
                expr,
                ctx,
            )
        }

        TypedExprNode::Record(fields) => {
            expect_no_input(input, "record literal")?;
            let ops: Result<Vec<_>, _> = fields
                .iter()
                .map(
                    |RecordEntry {
                         label: name,
                         value: elt,
                         ..
                     }| Ok((name.runtime_key(), convert_impl(elt, None, ctx)?)),
                )
                .collect();
            build_product(ops?, expr, ctx)
        }

        // Literal constant: produce a scalar.
        TypedExprNode::Lit(lit) => {
            expect_no_input(input, "literal")?;
            compile_lit(lit)
        }

        // A scalar tagged-variant value `.Tag(payload)`. Inference width-subtypes
        // the singleton up to its consumer's full tag set, so `expr.ty` is the
        // whole `Type::Variant`: the constructed tag names a fixed position, and
        // the payload op feeds that variant column while the others stay empty.
        // Compiles to a `Scalar(Union)` tile via `VariantWrap` — the net-new
        // runtime construct that mirrors `Tile::Union`, reusing the union
        // column machinery already built for `iterate`/`++`.
        // A nominal constructor builds the same column: its value is the union row of its
        // type's representation (`Type::structure`).
        ctor @ (TypedExprNode::VariantCtor { .. } | TypedExprNode::NominalCtor { .. }) => {
            let (tag, payload) = match ctor {
                TypedExprNode::VariantCtor {
                    tag_occurrence: _,
                    tag,
                    payload,
                } => (tag.clone(), payload),
                TypedExprNode::NominalCtor {
                    decl,
                    ctor,
                    payload,
                } => (decl.tag(ctor), payload),
                _ => unreachable!("matched as a constructor"),
            };
            expect_no_input(input, "variant constructor")?;
            let ty = expr.ty.peel_refinements().structure();
            let Type::Variant(variants, _) = &*ty else {
                return Err(ConversionError::TypeError(format!(
                    "VariantCtor `{tag}` has non-variant type {}; inference should have \
                     width-subtyped it to a Type::Variant before op-conversion",
                    expr.ty
                )));
            };
            // No arm position to resolve: `VariantWrap` names the tag it injects,
            // and the column it builds is keyed the same way.
            let tag_key = FieldKey::Name(tag.clone());
            let mut variant_extents = Vec::with_capacity(variants.len());
            for (k, t) in variants {
                variant_extents.push((k.clone(), ctx.extent_of(t)?));
            }
            let variant_extents = TagMap::from_arms(variant_extents);
            let payload_op = convert_impl(payload, None, ctx)?;
            // Applied rather than composed: one payload becomes one variant value, a
            // collection-valued one included, which the arm holds materialized in one cell.
            // The node's type is one variant value, so the wrap acts on the payload whole.
            let level = CurryLevel::OUTERMOST;
            Ok(Arc::new(VariantWrap::new_at(
                payload_op,
                tag_key,
                variant_extents,
                level,
            )))
        }

        // Data source: produces MapResultWithSource(IterateExtent(domain), source).
        TypedExprNode::Source(name, projection) => {
            let input = expect_input(input, &format!("Source({name})"))?;
            let source = ctx.get_source(name)?;
            let field = |key: &ProjKey| match key {
                ProjKey::Index(n) => tuple_field(*n),
                ProjKey::Field(name) => name.runtime_key(),
            };
            let fields = projection
                .iter()
                .map(|path| path.iter().map(field).collect())
                .collect();
            Ok(Arc::new(MapResultWithSource::projecting(
                source, input, fields,
            )))
        }

        // A reading with no position operand stands outside every loop, at the one position
        // with no keys (`src/ccl/observe_world.rs`). Under a lambda it is constant in the
        // binder, so `lambda_elim` has made it a `const` and it is converted with no input.
        TypedExprNode::Reading(reading) => {
            assert!(
                input.is_none(),
                "a reading with no position operand is converted outside every loop: {}",
                reading.site,
            );
            Ok(Arc::new(Readings::once(ctx.reading_source(reading))))
        }

        // `@LoadFrom(x)`: the value the retired version held, as a constant.
        //
        // Which variable `x` addresses, and whether this site reads it at all,
        // are answered by the walk `set_var_paths` runs — the same one that
        // assigns the identities stores are built under, so the site and the
        // variable cannot disagree.
        //
        // The missing value is the cold start: a first compilation inherits
        // nothing, and nothing guards it, because there is no running program to
        // refuse on behalf of. A *reload* never arrives here without one —
        // `state_conflicts` has already refused that version while the running
        // program was whole ([`StateConflict::NoPredecessor`]), which it must,
        // since conversion runs after the teardown and its caller turns a failure
        // here into a panic.
        TypedExprNode::LoadFrom(name) => {
            expect_no_input(input, "@LoadFrom")?;
            let Some(value) = ctx.load_from_values.get(&expr.node_id()) else {
                return Err(ConversionError::Unsupported(format!(
                    "`@LoadFrom({name})` has no previous version to read from. This source is an \
                     upgrade of a running program and cannot be started from nothing."
                )));
            };
            let extent = ctx.extent_of(&expr.ty)?;
            // A loaded value is a CHL value of the type the declaration states, so a
            // function extent here is a `Map` — a collection, which is what decides
            // whether a comprehension over the binding transforms the table or its
            // outputs. Nothing applies this constant the way a list literal's table
            // is applied, which is the distinction `Constant` cannot read off the
            // value and takes from the call site instead.
            let op: Arc<dyn TileOperator> = match extent {
                Extent::Function { .. } => Arc::new(Constant::from_bindings(value.clone(), extent)),
                _ => Arc::new(Constant::new(value.clone(), extent)),
            };
            Ok(op)
        }

        // A raw `LetRec` never compiles directly: op-conversion *recognizes
        // patterns* in the group (a `get_prev_seq`-causal self-cycle → the
        // induction-store engine, commit-record shapes → the commit operator) and
        // an unrecognized group is a compile error, never a silent fallback.
        // Recognition lands with the unified phase
        // (`src/ccl/design/mutability.md`).
        TypedExprNode::LetRec { .. } => Err(ConversionError::Unsupported(
            "LetRec reached operator conversion without pattern recognition — \
             the unified phase and its recognizers \
             (src/ccl/design/mutability.md) land in a later step"
                .into(),
        )),

        other => Err(ConversionError::Unsupported(format!(
            "CCL node {other:?} is not yet supported in operator_conversion"
        ))),
    };
    result
}

/// Unwrap an upstream input or report a planner bug.
///
/// Called by op-conversion arms (`Const`, `Zip`) that need an input stream
/// but do not internalise iteration themselves.  After
/// [`crate::ccl::planning`]'s `insert_iterate_markers` pass, every
/// iteration site is preceded by an explicit `Apply(_, Iterate)` term —
/// so reaching one of these arms without an input is a planner bug, not
/// a user error.
fn expect_input(
    input: Option<Arc<dyn TileOperator>>,
    name: &str,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    input.ok_or_else(|| ConversionError::Unsupported(format!("{name} requires an input operator")))
}

/// Whether `apply_ty`, the type of an `apply` node, applies a data function: its domain is
/// the `(key, function)` pair, and the function is a collection.
fn applies_a_collection(apply_ty: &Type) -> bool {
    let Some(Type::Tuple(pair)) = apply_ty.domain().map(|d| d.peel_refinements().clone()) else {
        return false;
    };
    matches!(
        pair.get(1).map(Type::peel_refinements),
        Some(Type::Fun {
            fun_kind: crate::ccl::FunKind::Data(..),
            ..
        })
    )
}

fn expect_no_input(
    input: Option<Arc<dyn TileOperator>>,
    name: &str,
) -> Result<(), ConversionError> {
    if input.is_some() {
        Err(ConversionError::Unsupported(format!(
            "{name} requires empty input"
        )))
    } else {
        Ok(())
    }
}

/// Compile a list literal to a [`Constant`] holding the table it denotes.
///
/// `elt_extent` is the element extent taken from the list's **declared type**, not
/// re-derived from the element values. Two reasons it has to be:
///
/// - A value does not determine its own extent for a sum: it knows the arm it
///   occupies, not the arm set it belongs to. A list of variants needs the whole
///   `Extent::Union` — the merged tag set — which only the type has.
/// - The declared element type already *is* the join inference computed over the
///   elements, so it covers a mixed-tag list correctly by construction. Deriving from
///   the values instead means picking one element's extent and hoping it speaks for
///   the rest.
///
/// **A nested literal is a level per nesting.** An element that is itself a collection
/// contributes its own keys as the level below, so the constant is the whole table rather
/// than a column of materialized values an adapter would have to open. That is what lets a
/// chain of aggregates collapse one level each.
fn compile_list_fn(
    elts: &[Expr],
    elt_extent: Extent,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let elts: Vec<&Expr> = elts.iter().collect();
    let (values, values_tiling) = list_levels(&elts, &elt_extent)?;
    let domain = Extent::uint_range(uint_of_row(elts.len()));
    let tiling = Tiling::data_function(domain.clone(), values_tiling);
    let tile = Tile::data_function(
        Tile::from_values(
            (0..elts.len()).map(Value::index_from_row).collect(),
            &domain,
        ),
        Box::new(values),
        // Every key a literal writes down is present, and no more are coming.
        Predicate::True,
        BitSet::new(),
    );
    debug_assert!(
        tile.check_from(&tiling),
        "a list literal's tile is its tiling's: {tile:?} vs {tiling}"
    );
    Ok(Arc::new(Constant::collection(tile, tiling)))
}

/// `expr` with a `box` around it removed. `box` has no runtime content: at the element
/// position of a jagged collection it states the one candidate the element is, while the
/// position binds a witness over all of them.
fn without_box(expr: &Expr) -> &Expr {
    match &expr.node {
        TypedExprNode::Apply { argument, function }
            if matches!(function.node, TypedExprNode::Builtin(Builtin::Box)) =>
        {
            argument
        }
        _ => expr,
    }
}

/// The tile a list literal's elements denote, one row per element, and its tiling.
///
/// Recursion is on the element **extent**, not on the values. A collection element
/// contributes its own keys as the level below, and a record element holding a collection
/// contributes one sub-tile per field — which is what keeps a tuple's collection component a
/// level, where one column would have to materialize the whole record into a cell. A record holding
/// no collection stays a column, so an ordinary list of tuples tiles as it always has.
///
/// The base case is one entry per element, so `list_levels(&[], e)` is the empty tile at
/// this extent and needs no case of its own.
fn list_levels(elts: &[&Expr], elt_extent: &Extent) -> Result<(Tile, Tiling), ConversionError> {
    let unboxed: Vec<&Expr> = elts.iter().map(|elt| without_box(elt)).collect();
    let elts: &[&Expr] = &unboxed;
    match elt_extent {
        // A collection element: its own keys are the level below, and the elements' tables
        // run together under one `row_starts` naming where each element's keys begin.
        Extent::Function {
            domain: keys,
            codomain: values,
        } => {
            let mut row_starts = Vec::with_capacity(elts.len());
            let mut level: Vec<Value> = Vec::new();
            let mut inner: Vec<&Expr> = Vec::new();
            for elt in elts {
                let TypedExprNode::List(part) = &elt.node else {
                    return Err(ConversionError::Unsupported(format!(
                        "a collection-valued list element must be written out as a list \
                         literal, but this one is a computation: {}",
                        symbolic(elt)
                    )));
                };
                row_starts.push(level.len());
                level.extend((0..part.len()).map(Value::index_from_row));
                inner.extend(part.iter());
            }
            let (values_tile, values_tiling) = list_levels(&inner, values)?;
            Ok((
                Tile::grouped(
                    row_starts,
                    Tile::from_values(level, keys),
                    Box::new(values_tile),
                    // Every key a literal writes down is present, and no more are coming.
                    Predicate::True,
                    BitSet::new(),
                ),
                Tiling::data_function((**keys).clone(), values_tiling),
            ))
        }
        // A record element holding a collection somewhere: one sub-tile per field, each
        // over the same rows, so the collection-valued field keeps its levels.
        Extent::Record(fields) if elt_extent.holds_a_collection() => {
            let mut tiles = HashMap::with_capacity(fields.len());
            let mut tilings = HashMap::with_capacity(fields.len());
            for (name, field_extent) in fields {
                let parts = elts
                    .iter()
                    .map(|elt| record_field(elt, name))
                    .collect::<Result<Vec<_>, _>>()?;
                let (tile, tiling) = list_levels(&parts, field_extent)?;
                tiles.insert(name.clone(), tile);
                tilings.insert(name.clone(), tiling);
            }
            Ok((Tile::record(tiles), Tiling::Record(tilings)))
        }
        _ => {
            let mut values = Vec::with_capacity(elts.len());
            for elt in elts {
                values.push(expr_to_value(elt)?);
            }
            Ok((
                Tile::from_values(values, elt_extent),
                Tiling::cells(elt_extent.clone()),
            ))
        }
    }
}

/// The sub-expression a record or tuple literal writes at `name`.
///
/// A record element is destructured rather than evaluated, because its collection-valued
/// field has to reach [`list_levels`] as the list literal it is written as.
fn record_field<'a>(elt: &'a Expr, name: &str) -> Result<&'a Expr, ConversionError> {
    match &elt.node {
        TypedExprNode::Tuple(parts) => parts
            .iter()
            .enumerate()
            .find(|(i, _)| tuple_field(*i) == name)
            .map(|(_, part)| part),
        TypedExprNode::Record(parts) => parts
            .iter()
            .find(|RecordEntry { label: field, .. }| field.runtime_key() == name)
            .map(|entry| &entry.value),
        _ => None,
    }
    .ok_or_else(|| {
        ConversionError::Unsupported(format!(
            "a list element holding a collection must be written out as a record or tuple \
             literal with a field {name}, but this one is: {}",
            symbolic(elt)
        ))
    })
}

/// Whether two extents have the same constructor skeleton.
///
/// Coarser than equality in the two ways an operator's extent legitimately
/// differs from its node's type: an index extent carries a different bound
/// (`extent_of` strips the refinement that names one), and a constructed variant
/// inhabits a subset of the arms its type declares.
fn extent_shapes_agree(got: &Extent, want: &Extent) -> bool {
    match (got, want) {
        (Extent::Restricted { base, .. }, w) => extent_shapes_agree(base, w),
        (g, Extent::Restricted { base, .. }) => extent_shapes_agree(g, base),
        (
            Extent::UIntRange(_) | Extent::DataSourceDomain(_) | Extent::UInt,
            Extent::UIntRange(_) | Extent::DataSourceDomain(_) | Extent::UInt,
        ) => true,
        // A list's indices are `Int`s, and its domain ranges over every `Int`.
        (Extent::UIntRange(_), Extent::Base(BaseType::Int)) => true,
        (Extent::Base(a), Extent::Base(b)) => a == b,
        (
            Extent::Function {
                domain: gd,
                codomain: gc,
            },
            Extent::Function {
                domain: wd,
                codomain: wc,
            },
        ) => extent_shapes_agree(gd, wd) && extent_shapes_agree(gc, wc),
        (Extent::Record(a), Extent::Record(b)) => {
            a.len() == b.len()
                && a.iter()
                    .all(|(k, v)| b.get(k).is_some_and(|w| extent_shapes_agree(v, w)))
        }
        (Extent::Union(a), Extent::Union(b)) => a
            .iter()
            .all(|(k, v)| b.get(k).is_some_and(|w| extent_shapes_agree(v, w))),
        _ => false,
    }
}

/// Assemble a product from its compiled components, by the node's own extent.
///
/// A record extent is built by [`MakeRecord`] (`src/interpreter/design-operators.md`, "A
/// product value is a record of tiles"). A function extent `𝐷 ⤇ {…}` is a collection of
/// records, such as `Tuple([acc, i])` under a binop, which [`zip_arms_named_at`] pairs over
/// the shared iteration. Both arrive as the same node with the same operands, so the
/// extent is the only thing that separates them.
///
/// The built operator's extent is checked against the node's, and a disagreement is a
/// [`ConversionError::TypeError`]. Function-tiled components under a record extent would
/// otherwise build a record of collections where the consumer reads a collection of records.
fn build_product(
    components: Vec<(SmolStr, Arc<dyn TileOperator>)>,
    expr: &Expr,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    // Only the shape is checked here. Components carry the concrete key set,
    // including dependent domains whose fibres vary with the earlier keys.
    let want = ctx.bound_of(&expr.ty)?;
    let product: Arc<dyn TileOperator> = if matches!(want, Extent::Record(_)) {
        Arc::new(MakeRecord::new_named(components))
    } else {
        // The components pair at the domains the node's type is curried over, which is where
        // it takes its argument: a component whose values are collections keeps them as
        // values, rather than having them read as more of the iteration.
        let level = CurryLevel::new(curried_levels(&expr.ty));
        zip_arms_named_at(components, level)
    };
    let got = product.tiling().extent();
    if !extent_shapes_agree(&got, &want) {
        return Err(ConversionError::TypeError(format!(
            "the product {} compiled to {got}, but its type's extent is {want}",
            symbolic(expr),
        )));
    }
    Ok(product)
}

/// How many domains `ty` is curried over before its value: the levels a morphism of that
/// type takes its argument through.
fn curried_levels(ty: &Type) -> usize {
    let mut ty = ty.clone();
    let mut levels = 0;
    while let Some(codomain) = ty.peel_refinements().codomain() {
        levels += 1;
        ty = codomain;
    }
    levels
}

/// Evaluate a constant CCL expression to a [`Value`].
///
/// The constant *value* formers, each recursing on its children so a constant
/// nests: a literal, a tuple, a record, and a variant constructor. A computation over
/// them is already a literal by the time it arrives, planning having folded it
/// (`src/ccl/planning/const_fold.rs` states which shapes it folds and which it leaves);
/// what reaches the fallback arm is what the fold declined, and a list literal's element
/// position cannot express it.
pub(super) fn expr_to_value(expr: &Expr) -> Result<Value, ConversionError> {
    match &expr.node {
        TypedExprNode::Lit(lit) => Ok(match lit {
            Lit::Int(n) => Value::Int(n.clone()),
            Lit::String(s) => Value::String(s.clone()),
            Lit::Bool(b) => Value::Bool(*b),
            Lit::Unit => Value::Unit,
        }),
        TypedExprNode::Tuple(elts) => {
            let fields: Result<HashMap<SmolStr, Value>, _> = elts
                .iter()
                .enumerate()
                .map(|(i, e)| Ok((tuple_field(i), expr_to_value(e)?)))
                .collect();
            Ok(Value::Record(fields?))
        }
        TypedExprNode::Record(fields) => {
            let map: Result<HashMap<SmolStr, Value>, _> = fields
                .iter()
                .map(
                    |RecordEntry {
                         label: name,
                         value: e,
                         ..
                     }| Ok((name.runtime_key(), expr_to_value(e)?)),
                )
                .collect();
            Ok(Value::Record(map?))
        }
        // A variant value is constant exactly when its payload is, so this recurses
        // like the product formers above — `` `some(`none) `` is as constant as `1`.
        // Without it, a list literal of variants (``[`a(1), `b(2)]``) is rejected even
        // though `Tile::from_values` builds a union column from a `Union`
        // extent perfectly well.
        TypedExprNode::VariantCtor {
            tag_occurrence: _,
            tag,
            payload,
        } => Ok(Value::Union {
            tag: FieldKey::Name(tag.clone()),
            inner: Box::new(expr_to_value(payload)?),
        }),
        TypedExprNode::NominalCtor {
            decl,
            ctor,
            payload,
        } => Ok(Value::Union {
            tag: FieldKey::Name(decl.tag(ctor)),
            inner: Box::new(expr_to_value(payload)?),
        }),
        // A nested collection is constant exactly when its elements are, and its
        // value is the bindings table. A list literal's elements are values, so a
        // collection among them is a table written down rather than an operator's
        // output. Without this arm `[(a=1, b=[1, 2])]` is rejected for holding a
        // computation, though nothing in it computes.
        TypedExprNode::List(elts) => Ok(Value::Function(
            elts.iter()
                .enumerate()
                .map(|(i, e)| {
                    Ok(FuncBinding {
                        input: Value::index_from_row(i),
                        output: expr_to_value(e)?,
                    })
                })
                .collect::<Result<Vec<_>, ConversionError>>()?,
        )),
        TypedExprNode::Apply { function, .. }
            if matches!(function.node, TypedExprNode::Builtin(Builtin::Box)) =>
        {
            expr_to_value(without_box(expr))
        }
        // The element may well *be* a constant and still arrive here: what reaches this
        // point is what constant folding declined. Saying only "is a computation" reads as
        // a demand to write a constant where one is already written, so the message names
        // the fold instead and leaves the enumeration to it.
        _ => Err(ConversionError::Unsupported(format!(
            "a list element has to be a value here, and constant folding did not reduce \
             this one: {}. See `src/ccl/planning/const_fold.rs`, \"What does not fold\"",
            symbolic(expr)
        ))),
    }
}

/// Compile a CCL literal to a [`Constant`] scalar operator.
fn compile_lit(lit: &Lit) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let (value, extent) = match lit {
        Lit::Int(n) => (Value::Int(n.clone()), Extent::Base(BaseType::Int)),
        Lit::String(s) => (Value::String(s.clone()), Extent::Base(BaseType::String)),
        Lit::Bool(b) => (Value::Bool(*b), Extent::Base(BaseType::Bool)),
        Lit::Unit => (Value::Unit, Extent::Base(BaseType::Unit)),
    };
    Ok(Arc::new(Constant::new(value, extent)))
}

/// Build the store and return the outputs that `bind_store` registers under `__hist`.
///
/// [`convert_store_read`] projects induction histories and transaction replies.
/// [`convert_store_settled_read`] reads a final value from the store itself.
///
/// Op-conversion dispatches on the store's sequencing `domain`: a concrete
/// iteration extent → the position-driven [`InductionStore`] changelog (an
/// induction / `mut`-loop store, [`build_induction_store`]); [`Type::Txn`] → the
/// concurrent [`CommitOperator`] (below). They are *not* interchangeable: the
/// commit operator is built for an open commit clock (concurrent writers,
/// serialize + retry), while the induction store is the loop recurrence (each
/// position reads the previous accumulator and streams in order — no conflicts).
fn build_transact_store(
    keys: &[TransactKey],
    writers: &[WriterSite],
    domain: &Type,
    value_tys: &HashMap<Label, Type>,
    paths: &[VarPath],
    ctx: &mut OpConversionContext,
) -> Result<StoreReadInfo, ConversionError> {
    if !domain.is_txn() {
        return build_induction_store(keys, writers, domain, value_tys, paths, ctx);
    }
    build_commit_store(keys, writers, value_tys, paths, ctx)
}

/// The reply taps on a writer body's decision record `{writes, __to_<defer>*}`
/// are the fields other than `writes`. A transaction writer includes fired taps
/// in its proposal. The store separates the replies from the writes before
/// validation and publishes them at the original source item on acceptance.
///
/// The type is the tap's `` {`fired{𝑉} | `idle} ``
/// ([`tap_variant_ty`](crate::ccl::ccl_utils::tap_variant_ty)) as the decision
/// carries it. A store holds the tag alongside the value, and the IR's
/// ``variant_project(`fired)`` on the read eliminates it — so the *stream's*
/// restriction to fired positions is a typed step rather than a decode the type
/// cannot see.
fn body_tap_fields(body_ty: &Type) -> Vec<(Label, Type)> {
    let Some(codom) = body_ty.codomain() else {
        return Vec::new();
    };
    let Type::Record(fields) = codom.peel_refinements() else {
        return Vec::new();
    };
    fields
        .iter()
        .filter(|(f, _)| crate::ccl::ccl_utils::is_decision_tap(f))
        .cloned()
        .collect()
}

/// Each key's value type as a `Transact` states it: the codomain of the key's history in the
/// node's history record, which is under the enclosing parameter for a nested one. Letrec
/// recognition builds that record from the variable's declared type, the join of its seed and
/// every write, so it is what a key's extent is read off. The seed is one value of that type,
/// and its own type may lack a tag a later write carries.
fn key_value_types(transact: &Expr) -> HashMap<Label, Type> {
    let stated = transact.ty.peel_refinements();
    let record = match stated {
        Type::Record(_) => stated.clone(),
        _ => stated
            .codomain()
            .unwrap_or_else(|| panic!("a `Transact` is a history record, got {}", transact.ty))
            .peel_refinements()
            .clone(),
    };
    let Type::Record(fields) = record else {
        panic!("a `Transact` is a history record, got {}", transact.ty)
    };
    fields
        .iter()
        .map(|(field, history)| {
            let value_ty = history.codomain().unwrap_or_else(|| {
                panic!(
                    "every key of a `Transact` has an overwrite history, but `{field}` has {history}"
                )
            });
            (field.clone(), value_ty)
        })
        .collect()
}

/// The store key of mutable variable `reg`: `` `reg(unit) ``.
///
/// A store holds one changelog per mutable variable. An entry index belongs to the write
/// within that changelog. The tag names the variable and the payload is `unit`.
///
/// The tag is also the name a decision's write set is keyed by, which `body_decision_at`
/// reads back — so the engine's own tests build their keys here rather than restating
/// the shape.
///
/// The tag is the variable's label ([`Name::field_key`]). A store's state is a run-time
/// record, so it keys the variable's changelog by the label's [`Label::runtime_key`]
/// ([`store_key_name`]), and [`Label::from_runtime_key`] rebuilds the key from a store's
/// state.
pub(crate) fn store_key(reg: &Label) -> Value {
    Value::Union {
        tag: FieldKey::Name(reg.clone()),
        inner: Box::new(Value::Unit),
    }
}

/// The field a store key's changelog sits at in a [`Tile::Store`](crate::interpreter::Tile)'s
/// state: the [`Label::runtime_key`] of the mutable variable the key names, the tag half of
/// [`store_key`]. `None` for a value that is not a store key.
pub(crate) fn store_key_name(key: &Value) -> Option<SmolStr> {
    match key {
        Value::Union {
            tag: FieldKey::Name(reg),
            ..
        } => Some(reg.runtime_key()),
        _ => None,
    }
}

/// The extent of a store's key space — one arm per mutable variable, plus one per reply tap (a tap
/// occupies a write-only arm of its own).
///
/// Each arm holds `Unit`. For `m[k] := v`, the store key names `m` and the assignment
/// selects `k` within its value.
fn store_key_extent(arms: Vec<(Label, Extent)>) -> Extent {
    Extent::Union(TagMap::from_arms(
        arms.into_iter()
            .map(|(f, e)| (FieldKey::Name(f), e))
            .collect(),
    ))
}

/// Build a cyclic [`FanOut`] around the [`CommitOperator`] for a transactional store.
/// Each driver captures one snapshot per attempt and supplies its values to the body.
/// The writer submits the resulting writes with the original snapshot tick and item position.
/// Each writer has one consumer because its proposal positions must stay in step with the driver.
fn build_commit_store(
    keys: &[TransactKey],
    writers: &[WriterSite],
    value_tys: &HashMap<Label, Type>,
    paths: &[VarPath],
    ctx: &mut OpConversionContext,
) -> Result<StoreReadInfo, ConversionError> {
    let mut inputs = CommitInputs::default();
    let layout = reserve_store(&mut inputs, keys, writers, value_tys, paths, ctx)?;
    wire_store(inputs.finish(), layout, keys, writers, paths, ctx)
}

/// A logical store retains the extents of its own proposals and the numbering of its
/// reply taps. Only writer slots and the position counter are numbered across the realm.
struct CommitLayout {
    offset: usize,
    per_writer_taps: Vec<Vec<(Label, Type)>>,
    key_extent: Extent,
    value_extent: Extent,
    keys_map: HashMap<Label, KeyReadInfo>,
    seed_slots: Vec<CycleSlot<dyn TileOperator>>,
    reply_taps: Vec<Arc<TransactionReplies>>,
    fans: Vec<Arc<FanOut>>,
    read_keys: Vec<Vec<Value>>,
}

#[derive(Default)]
struct CommitInputs {
    previous: u64,
    seeds: Vec<super::commit_operator::CellSeed<CycleSlot<dyn TileOperator>>>,
    values: HashMap<SmolStr, Tiling>,
    reads: Vec<Vec<Value>>,
    writes: Vec<Vec<Value>>,
    completion: Vec<Vec<Value>>,
    taps: Vec<Arc<TransactionReplies>>,
    outputs: Vec<crate::interpreter::dispatcher::Output>,
}

#[derive(Clone)]
struct CommitClock {
    commit: Arc<CommitOperator>,
    fan: Arc<FanOut>,
}

impl CommitInputs {
    fn finish(self) -> CommitClock {
        let commit = Arc::new(
            CommitOperator::with_seed_slots(self.seeds, self.values, self.reads, self.writes)
                .resume_after(self.previous)
                .with_completion_keys(Some(self.completion))
                .with_taps(self.taps, self.outputs),
        );
        let fan = Arc::new(FanOut::new_cyclic(commit.clone()));
        CommitClock { commit, fan }
    }
}

/// Reserve the keys and slots without converting any initializer or writer yet.
fn reserve_store(
    inputs: &mut CommitInputs,
    keys: &[TransactKey],
    writers: &[WriterSite],
    value_tys: &HashMap<Label, Type>,
    paths: &[VarPath],
    ctx: &OpConversionContext,
) -> Result<CommitLayout, ConversionError> {
    // Each variable becomes an arm of the store's key space, tagged by its
    // `field_key`; the store is one `CommitOperator` over them all (one commit
    // clock, so writes to different keys commit atomically and disjoint
    // footprints concurrently).
    //
    // The reply taps join that key space, so their arms are collected before the
    // operator is built — the extent it carries has to describe every key the
    // store will hold, and a tap key is written from the first commit on.
    let per_writer_taps: Vec<Vec<(Label, Type)>> = writers
        .iter()
        .map(|w| body_tap_fields(&w.body.ty))
        .collect();
    let mut key_arms: Vec<(Label, Extent)> = keys
        .iter()
        .map(|k| (k.name.field_key(), Extent::Base(BaseType::Unit)))
        .collect();
    for taps in &per_writer_taps {
        for (field, _) in taps {
            key_arms.push((field.clone(), Extent::Base(BaseType::Unit)));
        }
    }
    let key_extent = store_key_extent(key_arms);
    let mut keys_map: HashMap<Label, KeyReadInfo> = HashMap::with_capacity(keys.len());
    // Per scalar key, the stream giving its seed, the value it holds before any commit (a
    // literal init is a constant; a computed init streams to its value).
    let mut seed_ops = Vec::new();
    let mut cell_indices = HashMap::new();
    let mut seed_slots = Vec::new();

    // The store-wide per-commit value extent types a *proposal's* write set
    // cell (`proposal_stream_tiling`). It can hold a replacement for any key, so
    // the extent must describe them all: for a heterogeneous multi-key store
    // (`Cell(String)` + `Cell(Int)`) it is the union of the distinct per-key
    // extents, not whichever key was iterated last. A homogeneous store collapses the
    // union to its single extent. The store's own state carries each key's tiling
    // instead (`store_values` below), which is what makes the union unnecessary there.
    let mut value_extents: Vec<Extent> = Vec::new();
    for (i, k) in keys.iter().enumerate() {
        let field = k.name.field_key();
        let runtime_key = store_key(&field);
        let value_ty = &value_tys[&field];
        let key_value_extent = ctx.extent_of(value_ty)?;
        if !value_extents.contains(&key_value_extent) {
            value_extents.push(key_value_extent.clone());
        }
        let seed_op = CycleSlot::new();
        seed_slots.push(seed_op.clone());
        // The identity used at handover also groups a split cell's initializers.
        let cell = *cell_indices.entry(&paths[i]).or_insert_with(|| {
            seed_ops.push(Vec::new());
            seed_ops.len() - 1
        });
        seed_ops[cell].push((runtime_key.clone(), seed_op));
        let prior = keys_map.insert(
            field,
            KeyReadInfo {
                by_item: None,
                carry_forward: true,
                carried: Some(paths[i].clone()),
                cell_part: k.name.cell_part().map(|(_, component)| component.clone()),
                runtime_key,
                value_extent: key_value_extent,
                holds_nominal: value_ty.mentions_nominal(),
            },
        );
        debug_assert!(
            prior.is_none(),
            "commit-store key labels are distinct within one store; `Name::field_key` \
             carries no uid, so distinctness is by spelling",
        );
    }
    for (_, ty) in per_writer_taps.iter().flatten() {
        let extent = ctx.extent_of(ty)?;
        if !value_extents.contains(&extent) {
            value_extents.push(extent);
        }
    }
    let mut value_extents: Vec<_> = value_extents
        .iter()
        .map(crate::interpreter::types::Change::extent)
        .collect();
    let value_extent = match value_extents.len() {
        0 => Extent::Base(BaseType::Unit),
        1 => value_extents.pop().expect("len == 1"),
        _ => Extent::Union(TagMap::from_positional(value_extents)),
    };
    // Resolve a footprint key's runtime value from its `field_key`.
    let runtime_key = |n: &Name| store_key(&n.field_key());

    // Each writer's static write footprint, so the store can close a key once the
    // writers that may touch it have finished rather than only when every writer
    // has. Tap keys ride here too: a reply tap is written by exactly the writer
    // whose body fires it, so it closes with that writer.
    let writer_write_keys: Vec<Vec<Value>> = writers
        .iter()
        .map(|w| {
            w.write_keys
                .iter()
                .map(runtime_key)
                .chain(
                    body_tap_fields(&w.body.ty)
                        .into_iter()
                        .map(|(f, _)| store_key(&f)),
                )
                .collect()
        })
        .collect();

    // Each field gives the corresponding key's folded value extent. The changelog tiling is
    // derived from these value extents (`TODO(store-key-levels)` covers the writers, which
    // still carry a collection whole). The writers' bodies give the tap extents because
    // conversion adds the taps to `keys_map` after creating the store.
    let mut store_values: HashMap<SmolStr, Tiling> = keys_map
        .iter()
        .map(|(field, info)| {
            (
                field.runtime_key(),
                Tiling::cells(info.value_extent.clone()),
            )
        })
        .collect();
    let mut reply_taps = Vec::new();
    for (w, taps) in writers.iter().zip(&per_writer_taps) {
        let progress = Arc::new(crate::interpreter::commit_operator::WriterProgress::default());
        for (field, tap_ty) in taps {
            let domain = w.source.ty.domain().ok_or_else(|| {
                ConversionError::TypeError("a transaction writer has an item domain".into())
            })?;
            let payload = ctx.extent_of(tap_ty)?;
            // The item domain's positions are keys: a list's are its indices.
            reply_taps.push(TransactionReplies::new(
                store_key(field),
                ctx.key_extent_of(&domain)?,
                payload.clone(),
                progress.clone(),
            ));
            store_values.insert(field.runtime_key(), Tiling::cells(payload));
        }
    }

    let mut cells: HashMap<&Name, Vec<Value>> = HashMap::new();
    let mut roots = HashMap::new();
    for key in keys {
        if let Some((root, _)) = key.name.cell_part() {
            let key = runtime_key(&key.name);
            cells.entry(root).or_default().push(key.clone());
            roots.insert(key, root);
        }
    }
    let completion = (!cells.is_empty()).then(|| {
        writer_write_keys
            .iter()
            .map(|writes| {
                let mut keys = Vec::new();
                let mut seen = HashSet::new();
                for k in writes {
                    let group = roots
                        .get(k)
                        .map_or(std::slice::from_ref(k), |root| cells[root].as_slice());
                    keys.extend(group.iter().filter(|k| seen.insert(*k)).cloned());
                }
                keys
            })
            .collect()
    });
    let fans: Vec<_> = reply_taps.iter().map(TransactionReplies::fan).collect();
    let read_keys: Vec<Vec<Value>> = writers
        .iter()
        .map(|w| w.read_keys.iter().map(runtime_key).collect())
        .collect();
    // Read the accepted frontier off the same publication as the carried
    // values. An input release says which item to drive, never which tick a
    // successful decision may take. Several logical stores can share this fan.
    for store in ctx.offer.operators.stores() {
        if store.kind == StoreReadKind::Commit
            && store.carried_keys().any(|(path, _)| paths.contains(path))
            && let Some(tile) = store.fan.cached_tile()
            && let Some(frontier) = store_frontier(&tile)
        {
            inputs.previous = inputs.previous.max(frontier.value().as_uint());
        }
    }
    let offset = inputs.reads.len();
    inputs.seeds.extend(seed_ops);
    for (label, tiling) in store_values {
        if inputs.values.insert(label.clone(), tiling).is_some() {
            return Err(ConversionError::Unsupported(format!(
                "two transaction stores share key {label} in one realm"
            )));
        }
    }
    inputs.reads.extend(read_keys.iter().cloned());
    inputs
        .completion
        .extend(completion.unwrap_or_else(|| writer_write_keys.clone()));
    inputs.writes.extend(writer_write_keys);
    inputs.taps.extend(reply_taps.iter().cloned());
    inputs.outputs.extend(fans.iter().map(|fan| fan.output()));
    Ok(CommitLayout {
        offset,
        per_writer_taps,
        key_extent,
        value_extent,
        keys_map,
        seed_slots,
        reply_taps,
        fans,
        read_keys,
    })
}

/// Convert each input where its let bindings are in scope, in the original dependency order.
fn wire_store(
    clock: CommitClock,
    layout: CommitLayout,
    keys: &[TransactKey],
    writers: &[WriterSite],
    paths: &[VarPath],
    ctx: &mut OpConversionContext,
) -> Result<StoreReadInfo, ConversionError> {
    let CommitLayout {
        offset,
        per_writer_taps,
        key_extent,
        value_extent,
        mut keys_map,
        seed_slots,
        reply_taps,
        fans,
        read_keys,
    } = layout;
    let continues = ctx.store_continues(keys, paths);
    let runtime_key = |n: &Name| store_key(&n.field_key());
    let store_fan = clock.fan;
    for (i, k) in keys.iter().enumerate() {
        let field = k.name.field_key();
        let key_value_extent = &keys_map[&field].value_extent;
        // Seed the key from the value the retired version left this variable
        // holding, or from the key's (literal or computed) init when this
        // version introduces it. Rebuilding a commit store therefore changes how
        // a transaction decides without discarding what it has committed — the
        // same rule the induction path follows, and the reason state is keyed by
        // variable rather than by store.
        let carried = ctx.offer.mutable_state.get(&paths[i]).map(|value| {
            let Some((_, component)) = k.name.cell_part() else {
                return value;
            };
            let Value::Record(fields) = value else {
                unreachable!("state takeover checks the cell's product extent");
            };
            &fields[&component.runtime_key()]
        });
        let seed_op: Arc<dyn TileOperator> = match carried {
            Some(carried) => {
                trace!("resuming transactional {field} from the retired version's value");
                Arc::new(Constant::new(carried.clone(), key_value_extent.clone()))
            }
            None => convert_impl(&k.init, None, ctx)?,
        };
        seed_slots[i].setter()(seed_op);
    }
    let setters: Vec<_> = (0..writers.len())
        .map(|k| clock.commit.writer_input_setter(offset + k))
        .collect();
    let date_commits = clock.commit.date_commits.clone();
    for (writer, ((set_writer, w), taps)) in setters
        .into_iter()
        .zip(writers.iter())
        .zip(per_writer_taps)
        .enumerate()
    {
        // Attribute this writer's operators to the writer, not to the binding
        // the whole store hangs off. Without this every operator of a
        // transaction resolves to one span, since each is minted after its
        // children have returned and closed their own recordings.
        let _writer_scope = crate::ccl::provenance::converting(w.body.node_id());
        let item_ty = w.source.ty.codomain().ok_or_else(|| {
            ConversionError::TypeError(format!(
                "transact writer source must have function type, got {}",
                w.source.ty
            ))
        })?;
        let item_extent = ctx.extent_of(&item_ty)?;
        // A transaction drive attempts the source items still offered, acknowledges each key
        // separately, and resumes with its predecessor's released prefix where one is supplied.
        // A fed-back reply shares the external fan's rows and intersection.
        // Its store dependency uses only the enclosing store's identity.
        let mut scope = ctx.enter_scope();
        for (fed, field) in &w.fed_back {
            let info = keys_map.get(field).ok_or_else(|| {
                ConversionError::Unsupported(format!(
                    "a writer source reads the tap `{field}` of no earlier writer of its store"
                ))
            })?;
            let tap = info
                .by_item
                .as_ref()
                .expect("a fed-back tap is keyed by item");
            let fan = Arc::new(tap.readers.published_by(&store_fan, true));
            scope.rebuilt.insert(fed.name.clone());
            let binding = LetBinding {
                fan,
                kind: BindingKind::Free,
                depth: scope.iterations.len(),
                narrowed: scope.narrowed,
                level: scope.level,
            };
            scope.scopes.bind(fed.name.clone(), binding);
        }
        let IterationInput {
            op: source_op,
            released: drive_resume,
            ..
        } = scope.iteration_input(&w.source, None, continues, |ctx| {
            convert_impl(&w.source, None, ctx)
        })?;
        drop(scope);
        // The body's input is the driver's tile, `(snap_{k₀}, …, item)`; the
        // snapshot columns carry each read key's per-commit value extent.
        let read_extents: Vec<Extent> = w
            .read_keys
            .iter()
            .map(|rk| {
                keys_map
                    .get(&rk.field_key())
                    .map(|info| info.value_extent.clone())
                    .ok_or_else(|| {
                        ConversionError::Unsupported(format!("read key {rk} is not a store key"))
                    })
            })
            .collect::<Result<_, _>>()?;
        // The source's positions, which the drive's rows and the writer's proposals carry each
        // item's in.
        let Tiling::DataFunction {
            domain: item_positions,
            ..
        } = source_op.tiling().clone()
        else {
            return Err(ConversionError::TypeError(format!(
                "a transaction source is a collection, got {}",
                source_op.tiling()
            )));
        };
        let mut write_keys: Vec<Value> = w.write_keys.iter().map(runtime_key).collect();
        let mut driver = TransactDriver::new(
            // The driver is placed inside this store by `set_writer` below, so
            // its read of the store is a recurrence rather than a reader.
            store_fan
                .view(StoreOutput::Decisions(offset + writer))
                .current_recurrence_slot(),
            offset + writer,
            source_op,
            read_keys[writer].clone(),
            &write_keys,
            read_extents.clone(),
            item_extent,
            drive_resume,
        );
        driver.ordered = w.ordered;
        let decision = w
            .body
            .ty
            .codomain()
            .expect("a transaction body yields a decision");
        let entries = decision.product_field(&ProjKey::Field(F_ENTRY_ACCESSES));
        // The writer lists each map whose snapshot its decision reads only by lookups
        // (`WriterSite::point_reads`), projected roots among them.
        for (i, key) in w.read_keys.iter().enumerate() {
            if w.point_reads.contains(&key.field_key()) {
                driver.share_map(i);
            }
        }
        let outer = std::mem::replace(&mut ctx.in_attempts, true);
        let body_op = convert_at(&w.body, Some(Arc::new(driver)), CurryLevel::new(1), ctx);
        ctx.in_attempts = outer;
        let body_op = body_op?;
        // A tap travels in the proposal. Once accepted the store owns its replies.
        let mut tap_fields: Vec<Label> = Vec::with_capacity(taps.len());
        for (field, tap_ty) in taps {
            let tap_value_extent = ctx.extent_of(&tap_ty)?;
            write_keys.push(store_key(&field));
            let index = reply_taps
                .iter()
                .position(|tap| tap.key == store_key(&field))
                .expect("a tap has one reply collection");
            let prior = keys_map.insert(
                field.clone(),
                KeyReadInfo {
                    by_item: Some(ReplyOutput {
                        readers: Arc::new(fans[index].published_by(&store_fan, false)),
                    }),
                    carry_forward: false,
                    carried: None,
                    cell_part: None,
                    runtime_key: store_key(&field),
                    value_extent: tap_value_extent,
                    holds_nominal: false,
                },
            );
            // A tap shares this map with the mutable-variable keys, so its
            // `__to_<base>_<n>` spelling must not collide with a variable's.
            debug_assert!(
                prior.is_none(),
                "commit-store key labels are distinct within one store; `Name::field_key` \
                 carries no uid, so distinctness is by spelling",
            );
            tap_fields.push(field);
        }
        let slots = keys_map
            .values()
            .filter(|info| {
                read_keys[writer].contains(&info.runtime_key)
                    || write_keys.contains(&info.runtime_key)
            })
            .map(|info| (info.runtime_key.clone(), info.value_extent.clone()))
            .collect();
        let proposals = CommitWriter::new(
            body_op,
            write_keys,
            tap_fields.iter().map(Label::runtime_key).collect(),
            key_extent.clone(),
            value_extent.clone(),
            item_positions,
        );
        let entries = entries.map(|(_, ty)| ctx.extent_of(ty)).transpose()?;
        let writer = proposals.with_entry_accesses(entries, slots);
        set_writer(Arc::new(writer));
    }

    Ok(StoreReadInfo {
        fan: store_fan,
        keys: keys_map,
        kind: StoreReadKind::Commit,
        date_commits,
        // Set by `bind_store`, which is what knows the store's identity.
        site: ContentHash(0),
    })
}

/// A mutable variable's store's identity across versions of a program: the scope the store
/// stands in, the variable's spelling, and its position among the stores sharing both
/// (`src/ccl/design/sites.md`, "Stores").
///
/// The scope is read off the site that names the store, its loop's for an induction store and
/// its declaration's for a transactional one ([`scope_segments`]): the run, each call that
/// reached it and the bindings the author wrote around it. A store the compiler introduced, an
/// exception scan's, has no site, and its scope is the author-written bindings around it. `a = count_by(src, 1)` and
/// `z = count_by(src, 10)` are two stores spelled `n`, `` `a`.`count_by()`.`n` `` and
/// `` `z`.`count_by()`.`n` ``, distinct without either being counted, and two calls of one
/// stateful function in one expression differ by their calls' places.
///
/// The position counts among the stores sharing the scope and the spelling, which is more than
/// one where loops write one variable in turn. A variable moved to another loop in the same
/// scope keeps its position and so its store. Reordering such loops moves the position, and
/// that reload is refused rather than carried onto the wrong store, which is [`site_moved`]'s
/// job.
///
/// This is not derived from anything the program computes. Two instantiations of one function
/// can differ only in their writer bodies once arguments are substituted, so any
/// content-derived identity either fails to tell them apart or changes under exactly the edit
/// state has to survive. Content still decides whether a *site* is the one that held a value,
/// which is a narrower question than which store a value belongs to — see [`site_moved`].
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct VarPath {
    /// The scope the store stands in, outermost first ([`scope_segments`]).
    scope: Vec<String>,
    /// The variable's own spelling — [`Name::field_key`].
    name: String,
    /// Its position among the stores sharing this scope and this spelling.
    index: usize,
    /// For a cell a materialized view keeps, the [`content_hash`] of its seed, which is the
    /// view's definition over its source cells' initial values. A changed definition is
    /// therefore a different variable, and the value the old one maintained is not carried
    /// into it (`src/ccl/design/mutability.md`, "Reloading a view").
    definition: Option<u64>,
}

impl VarPath {
    /// Whether this is a cell a materialized view keeps: derived state, which a version may
    /// stop declaring without losing anything its sources do not hold.
    fn is_view_cell(&self) -> bool {
        self.definition.is_some()
    }

    /// The path of the cell a view's cell sums over, for the view cell `site` declares: the
    /// view's scope less its own binding, under the spelling the site holds.
    fn view_source(&self, site: &crate::ccl::site::Site) -> Option<VarPath> {
        let (_, scope) = self.scope.split_last()?;
        Some(VarPath {
            scope: scope.to_vec(),
            name: site.place.spelling.to_string(),
            index: 0,
            definition: None,
        })
    }
}

/// The segments of the scope `site` stands in, outermost first: the run's path, then each
/// call's module, bindings and call, then the place's module and bindings. A body a call
/// reaches stands in the callee's own definition, whose name the call already spells, so that
/// binding is left out after it. A `@LoadFrom` resolves outward over them
/// ([`LoadFromSite::resolve`]).
fn scope_segments(site: &crate::ccl::site::Site) -> Vec<String> {
    use crate::ccl::site::Place;
    fn indexed(text: String, place: &Place) -> String {
        match place.index {
            0 => text,
            i => format!("{text}#{i}"),
        }
    }
    let mut out = Vec::new();
    let run = site.run.to_string();
    if !run.is_empty() {
        out.push(run);
    }
    let mut module: Vec<SmolStr> = Vec::new();
    let mut callee: Option<&str> = None;
    let mut enter = |place: &Place, callee: Option<&str>, out: &mut Vec<String>| {
        if *place.module != *module {
            module = place.module.to_vec();
            if !module.is_empty() {
                out.push(module.join("::"));
            }
        }
        let skip = usize::from(
            callee.is_some_and(|c| place.bindings.first().is_some_and(|b| b.as_str() == c)),
        );
        out.extend(place.bindings.iter().skip(skip).map(|b| b.to_string()));
    };
    for call in site.calls.iter() {
        enter(call, callee, &mut out);
        out.push(indexed(format!("{}()", call.spelling), call));
        callee = call.spelling.rsplit("::").next();
    }
    enter(&site.place, callee, &mut out);
    out
}

/// `scope` with each call's position dropped, `f()#1` read as `f()`: what tells a scope apart
/// that is not the place of a call among calls of one function.
fn unpositioned(scope: &[String]) -> Vec<&str> {
    scope
        .iter()
        .map(|segment| match segment.rsplit_once("()#") {
            Some((call, index)) if index.bytes().all(|b| b.is_ascii_digit()) => {
                &segment[..call.len() + 2]
            }
            _ => segment.as_str(),
        })
        .collect()
}

/// `` `a`.`count_by()`.`n` (#1) ``: the scope's segments and the spelling, quoted the way the
/// source reads, and the position only where a second store needs it.
impl std::fmt::Display for VarPath {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for segment in &self.scope {
            write!(f, "`{segment}`.")?;
        }
        write!(f, "`{}`", self.name)?;
        if self.index > 0 {
            write!(f, " (#{})", self.index)?;
        }
        Ok(())
    }
}

/// What a drive over the source `domain` names, registering now, resumes after: the index
/// below the first one the source will offer it, or `None` where it is offered everything
/// from the start, as it always is over a domain that is not a source.
fn source_start(domain: &Type, ctx: &OpConversionContext) -> Option<Position> {
    let Type::DataSource(name) = domain else {
        return None;
    };
    // A stream buffer names the next index it offers, so what a drive over it
    // resumes after is the one below. A collection offers every position it has, so
    // a drive over one resumes after nothing.
    let next = ctx.sources.get(name.as_str()).map_or(0, |source| {
        source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .first_position_for_a_new_producer()
    });
    next.checked_sub(1).map(|p| Position::new(Value::UInt(p)))
}

/// The variable `site` declares in the new version, when that is not `path`.
///
/// A variable is named by the bindings enclosing its declaration, its spelling,
/// and — where the source supplies no name to tell two sibling declarations
/// apart — its position among them. The position is what two anonymous call
/// sites of one stateful function come down to, and it moves when they are
/// reordered or one is inserted ahead of another, taking each variable's value
/// onto its neighbour.
///
/// The site's own content is what catches that. A site whose body a reload
/// edited is *gone* from the new version, so its variable stays where the
/// position puts it and the edit carries as it should. A site still present
/// under a different variable is the other case: the source has two
/// interchangeable positions and has moved the state between them, which nothing
/// here can follow, so the reload is refused rather than carried wrong.
///
/// Two limits, both of which fall back on the position rather than misreporting:
///
/// - Sites that hash equal are the same computation reading the same spellings,
///   so which of them holds which value does not matter. This returns `None` for
///   them, and the reload is accepted.
/// - A reorder that also edits both bodies leaves neither site present, so it
///   reads as two edits and the position decides. That is the one shape this does
///   not address.
fn site_moved(
    path: &VarPath,
    site: ContentHash,
    declared: &HashMap<VarPath, DeclaredVariable>,
) -> Option<VarPath> {
    if declared.get(path).is_some_and(|d| d.site == site) {
        return None;
    }
    declared
        .iter()
        .find(|(other, d)| *other != path && d.site == site)
        .map(|(other, _)| other.clone())
}

/// What a version declares a mutable variable as — enough to decide whether the
/// running program's value can be seeded into it.
pub struct DeclaredVariable {
    ty: Type,
    /// The declaring site's [`content_hash`], as [`MutableVariable::site`].
    site: ContentHash,
}

/// Each `Transact` in `expr`, by its node, with the iteration source of every
/// writer it has.
///
/// Keyed the way [`StateIdentities::stores`] is, so the two read together. That
/// walk carries a store's identities and this one carries its inputs; both are
/// one pass, because a lookup per store over the whole tree is quadratic in a
/// program's stores.
fn writer_sources(expr: &Expr) -> HashMap<NodeId, Vec<&Expr>> {
    fn go<'e>(e: &'e Expr, out: &mut HashMap<NodeId, Vec<&'e Expr>>) {
        if let TypedExprNode::Transact { writers, .. } = &e.node {
            out.insert(e.node_id(), writers.iter().map(|w| &w.source).collect());
        }
        e.walk_children(|child| go(child, out));
    }
    let mut out = HashMap::new();
    go(expr, &mut out);
    out
}

/// A term that reads a data source, which is what makes it **unrecomputable**:
/// building it again does not yield what it held.
///
/// A source hands a new producer only what its retired ones had not finished
/// (`src/interpreter/producer_releases.rs`), so a rebuild sees a suffix where
/// the term's own meaning names the whole. A literal is recomputable, and so is
/// any term built only from recomputable terms.
///
/// This is what a reload needs in order to decide between rebuilding a term and
/// refusing. Deriving it from the tree is what keeps the decision off the
/// author: reading a source is a syntactic property of a term, and every other
/// term's answer is its children's. Propagated through the bindings between, a
/// term reading a mutable variable is unrecomputable through the `Transact` that
/// declares it — the store folds a source, and a rebuilt store folding the suffix
/// holds a different value.
pub fn reads_a_source(node: &TypedExprNode) -> bool {
    matches!(node, TypedExprNode::Source(..))
}

/// A term that is the `@LoadFrom` leaf itself, which is what makes every term
/// above it **loaded**.
///
/// A loaded value summarizes the positions the retired version had folded into
/// the variable it was loaded from, which is what a store built around it has to
/// know: a seed that summarizes positions makes the store *continue* a
/// recurrence rather than begin one, whatever the identity of the variable it
/// seeds ([`OpConversionContext::iteration_input`]).
///
/// Asked of every node rather than of one, because the seed reaches the store
/// through the bindings between: `@LoadFrom` binds a `let`, and the declaration
/// that uses it names that binding rather than containing the leaf.
pub fn is_a_load(node: &TypedExprNode) -> bool {
    matches!(node, TypedExprNode::LoadFrom(_))
}

/// For each leaf in `leaves`, every node of `expr` whose value comes from one.
///
/// One walk for every question asked of a term this way, because they differ
/// only in the leaf and agree in the propagation: a `Var` answers for what its
/// binding was bound to, so the property reaches a use through every binding
/// between, and a term's answer is otherwise its children's. A name the walk
/// never saw bound answers `false` for every leaf: a free name at this point is
/// a builtin, and the tree reaching planning is point-free.
pub fn nodes_reaching<const N: usize>(
    expr: &Expr,
    leaves: [fn(&TypedExprNode) -> bool; N],
) -> [HashSet<NodeId>; N] {
    fn go<const N: usize>(
        e: &Expr,
        leaves: &[fn(&TypedExprNode) -> bool; N],
        bound: &mut Vec<(Name, [bool; N])>,
        out: &mut [HashSet<NodeId>; N],
    ) -> [bool; N] {
        let from_binding = match &e.node {
            TypedExprNode::Var(name) => bound
                .iter()
                .rev()
                .find(|(n, _)| n == name)
                .map_or([false; N], |(_, u)| *u),
            _ => [false; N],
        };
        let mut reaches: [bool; N] = std::array::from_fn(|i| leaves[i](&e.node) || from_binding[i]);
        // A `Let`'s binding is in scope for its body and not for its bound
        // expression, so the two halves are walked either side of the push.
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = &e.node
        {
            let bound_is = go(bound_expr, leaves, bound, out);
            bound.push((binding.name.clone(), bound_is));
            let body_is = go(body, leaves, bound, out);
            bound.pop();
            for i in 0..N {
                reaches[i] |= bound_is[i] | body_is[i];
            }
        } else {
            e.walk_children(|child| {
                let child_is = go(child, leaves, bound, out);
                for i in 0..N {
                    reaches[i] |= child_is[i];
                }
            });
        }
        for i in 0..N {
            if reaches[i] {
                out[i].insert(e.node_id());
            }
        }
        reaches
    }

    let mut out = std::array::from_fn(|_| HashSet::new());
    go(expr, &leaves, &mut Vec::new(), &mut out);
    out
}

/// One mutable variable as the identity walk sees it.
struct MutableVariable<'e> {
    path: VarPath,
    key: &'e TransactKey,
    /// The variable's value type as its `Transact` states it ([`key_value_types`]).
    value_ty: Type,
    /// The `Transact` node declaring it, so conversion can ask for the identities
    /// of the store it is building.
    declared_by: NodeId,
    /// That node's [`content_hash`] — free variables by spelling, so the same
    /// site hashes the same in either version. Not an identity: a site whose body
    /// a reload edits hashes differently, which is why the chain and the index
    /// name a variable and this only says whether two versions' sites are the
    /// same one. See [`site_moved`].
    site: ContentHash,
}

/// One `@LoadFrom(x)` site, as the identity walk sees it.
///
/// A declaration and a `@LoadFrom` are the two halves of one question — which
/// variable a name addresses — so one walk answers both and they cannot
/// disagree about what the chain at a point is.
pub(crate) struct LoadFromSite {
    /// The [`TypedExprNode::LoadFrom`] node, which is how conversion finds the
    /// value again.
    node: NodeId,
    /// The source's own spelling of the variable, as written, and what a
    /// diagnostic names when nothing answers: a site that resolves to no
    /// variable has no address to report, and the spelling is what the source
    /// contains.
    name: String,
    /// The scope the load's declaration stands in ([`scope_segments`]) — the
    /// scope a declaration here would take.
    scope: Vec<String>,
    /// What inference concluded the value is, which the value the predecessor
    /// holds has to fit.
    ty: Type,
}

/// What a site's spelling addresses among the retired version's declarations.
#[derive(Debug, Clone)]
pub(crate) enum LoadTarget {
    /// The one variable that spelling names at this site.
    Variable(VarPath),
    /// Several declarations share the innermost chain that declares the
    /// spelling, so only their position among them tells them apart and the
    /// site names no one of them. See [`LoadFromSite::resolve`].
    Anonymous,
    /// No declaration of that spelling is in scope at the site.
    Absent,
}

impl LoadFromSite {
    /// The variable this addresses among those the retired version `declared`.
    ///
    /// Resolved against what that version declared rather than against what it
    /// currently holds a value for: which variable a name addresses is a
    /// question about identity, and a store the running program never drove
    /// holds no value while still being the variable the name means. Answering
    /// it from the values would report such a name as addressing nothing, and
    /// the version would be refused for dropping a variable it says where to put.
    ///
    /// Resolved outward, the way scope resolves a name: the innermost enclosing
    /// chain that holds a variable of this spelling wins, so a `@LoadFrom(n)`
    /// inside `a`'s definition finds `` `a`.`n` `` where there is one and the
    /// top-level `n` otherwise. A declaration's chain is the bindings enclosing
    /// the declaration rather than the reference, so the site's own chain is
    /// where the search starts and not where it ends.
    ///
    /// The binding the load seeds is not on that chain
    /// ([`state_identities`]), so the search starts outside it. Carrying it
    /// would make the innermost candidate one no source can name: a predecessor
    /// that declared a variable of this spelling inside an instantiation bound
    /// to the load's own target name would answer for it.
    ///
    /// A chain declaring the spelling once has nothing to tell apart and answers
    /// whichever site asks, which is a site per instantiation reaching one
    /// declaration of an enclosing scope. A chain declaring it more than once is
    /// [`LoadTarget::Anonymous`]: those declarations are the anonymous call sites
    /// of one stateful function, told apart by position alone, and a load carries
    /// no position that confirms one. [`site_moved`] catches a declaration moving
    /// between such positions because the retired site's content survives the
    /// edit that moved it; a load edits the body of every site it sits in, so no
    /// content corresponds and the value would move between them unremarked.
    fn resolve(&self, declared: &HashSet<VarPath>) -> LoadTarget {
        // A scope is compared without its calls' positions: two calls of one function are
        // told apart by position alone, which a load cannot confirm ([`unpositioned`]).
        for n in (0..=self.scope.len()).rev() {
            let scope = unpositioned(&self.scope[..n]);
            let mut at = declared
                .iter()
                .filter(|path| path.name == self.name && unpositioned(&path.scope) == scope);
            let Some(first) = at.next() else {
                continue;
            };
            return match at.next() {
                Some(_) => LoadTarget::Anonymous,
                None => LoadTarget::Variable(first.clone()),
            };
        }
        LoadTarget::Absent
    }
}

/// Every mutable variable and every `@LoadFrom(x)` site in `expr`, in tree order,
/// with its identity.
///
/// The one place identities are assigned. `Transact` is the only node that
/// declares a mutable variable, so the declarations are the keys of those; a
/// `@LoadFrom` site is addressed by the same chain, which is why one walk carries
/// both rather than two walks agreeing about it.
struct StateIdentities<'e> {
    variables: Vec<MutableVariable<'e>>,
    load_from_sites: Vec<LoadFromSite>,
}

fn state_identities(expr: &Expr) -> StateIdentities<'_> {
    type Counts = HashMap<(Vec<String>, String), usize>;

    struct Walk<'e> {
        /// The author-written bindings whose definitions enclose the point, outermost first:
        /// the scope of a store the compiler introduced, which has no site.
        chain: Vec<String>,
        counts: Counts,
        out: StateIdentities<'e>,
    }

    fn go<'e>(e: &'e Expr, w: &mut Walk<'e>) {
        if let TypedExprNode::Transact { keys, .. } = &e.node {
            // One hash per `Transact`, shared by every key it declares: the site
            // is the node, not the key.
            let site = content_hash(e);
            let value_tys = key_value_types(e);
            let mut cell_paths = HashMap::<&Name, VarPath>::new();
            for k in keys {
                // A store the source writes is named by its loop's or its declaration's
                // site. One the compiler introduced, an exception scan's, has no place in the
                // source and stands in the bindings around it.
                let scope = match &k.site {
                    Some(store) => scope_segments(store),
                    None => w.chain.clone(),
                };
                let definition = k
                    .site
                    .as_ref()
                    .filter(|site| site.place.kind == chl_parser::places::PlaceKind::View)
                    .map(|_| content_hash(&k.init).0);
                let path_for = |name: &Name| {
                    let name = name.field_key().to_string();
                    let index = w.counts.entry((scope.clone(), name.clone())).or_insert(0);
                    let path = VarPath {
                        scope,
                        name,
                        index: *index,
                        definition,
                    };
                    *index += 1;
                    path
                };
                let path = match k.name.cell_part() {
                    Some((root, _)) => cell_paths
                        .entry(root)
                        .or_insert_with(|| path_for(root))
                        .clone(),
                    None => path_for(&k.name),
                };
                w.out.variables.push(MutableVariable {
                    path,
                    key: k,
                    value_ty: value_tys[&k.name.field_key()].clone(),
                    declared_by: e.node_id(),
                    site,
                });
            }
        }
        if let TypedExprNode::LoadFrom(name) = &e.node {
            let declared_at = e.site.as_ref().unwrap_or_else(|| {
                panic!("a `@LoadFrom({name})` reached conversion without its declaration's site")
            });
            w.out.load_from_sites.push(LoadFromSite {
                node: e.node_id(),
                name: name.clone(),
                scope: scope_segments(declared_at),
                ty: e.ty.clone(),
            });
        }
        // A binding's definition stands in the binding, and its body does not.
        let binding_parts = match &e.node {
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => Some((binding, bound_expr.as_ref(), body.as_ref())),
            TypedExprNode::MutDecl {
                binding,
                init,
                body,
                ..
            } => Some((binding, init.as_ref(), body.as_ref())),
            _ => None,
        };
        match binding_parts {
            Some((binding, definition, body)) => {
                let named = binding.name.source_spelling().map(str::to_string);
                if let Some(spelling) = named.clone() {
                    w.chain.push(spelling);
                }
                go(definition, w);
                if named.is_some() {
                    w.chain.pop();
                }
                go(body, w);
            }
            None => e.walk_children(|c| go(c, w)),
        }
    }

    let mut w = Walk {
        chain: Vec::new(),
        counts: Counts::new(),
        out: StateIdentities {
            variables: Vec::new(),
            load_from_sites: Vec::new(),
        },
    };
    go(expr, &mut w);
    w.out
}

impl<'e> StateIdentities<'e> {
    /// Every store, as its declaring `Transact` with the variables it declares,
    /// in key order.
    ///
    /// Keyed by the declaration rather than by the variable because the questions asked
    /// of a store — whether it continues a recurrence, where its drive resumes — are
    /// answered for all of its keys at once.
    fn stores(&self) -> HashMap<NodeId, Vec<&MutableVariable<'e>>> {
        let mut out: HashMap<NodeId, Vec<&MutableVariable<'e>>> = HashMap::new();
        for v in &self.variables {
            out.entry(v.declared_by).or_default().push(v);
        }
        out
    }

    /// [`Self::stores`] carrying each variable's identity alone.
    ///
    /// Handed to conversion so that a store is built under the identities the
    /// guard checked, rather than under a second derivation of them. Owned,
    /// because the context holding it outlives the tree the walk borrows.
    fn variable_paths(&self) -> HashMap<NodeId, Vec<VarPath>> {
        self.stores()
            .into_iter()
            .map(|(node, vars)| (node, vars.iter().map(|v| v.path.clone()).collect()))
            .collect()
    }

    /// What each mutable variable is declared as, by identity — enough to decide
    /// whether the running program's value can be seeded into it.
    ///
    /// Off the same walk conversion takes its identities from, so the identity a
    /// version is checked against is the identity its stores are built under.
    /// Deriving it twice would mean two computations that have to agree, and a
    /// disagreement reads as a variable that is still declared having been
    /// dropped.
    fn declared(&self) -> HashMap<VarPath, DeclaredVariable> {
        let mut declared = HashMap::new();
        let mut products: HashMap<&VarPath, (_, Vec<(&ProjKey, &Type)>)> = HashMap::new();
        for v in &self.variables {
            if let Some((_, component)) = v.key.name.cell_part() {
                products
                    .entry(&v.path)
                    .or_insert_with(|| (v.site, Vec::new()))
                    .1
                    .push((component, &v.value_ty));
            } else {
                declared.insert(
                    v.path.clone(),
                    DeclaredVariable {
                        ty: v.value_ty.clone(),
                        site: v.site,
                    },
                );
            }
        }
        // A product cell's state is its record or tuple, assembled from its component keys.
        for (path, (site, mut parts)) in products {
            let ty = match parts.first().map(|(component, _)| component) {
                Some(ProjKey::Index(_)) => {
                    parts.sort_by_key(|(component, _)| *component);
                    Type::Tuple(parts.into_iter().map(|(_, ty)| ty.clone()).collect())
                }
                _ => Type::Record(
                    parts
                        .into_iter()
                        .map(|(component, ty)| {
                            let ProjKey::Field(label) = component else {
                                unreachable!(
                                    "a product cell's components are all fields or all positions"
                                )
                            };
                            (label.clone(), ty.clone())
                        })
                        .collect(),
                ),
            };
            declared.insert(path.clone(), DeclaredVariable { ty, site });
        }
        declared
    }

    /// The value each `@LoadFrom(x)` site this version reads resolves to, given
    /// what the retired version `held`.
    ///
    /// A site that addresses no one variable is left out rather than reported:
    /// the guard has already refused such a version before anything was torn down
    /// ([`OpConversionContext::state_conflicts`]), so reaching conversion with
    /// one is a compiler bug, and conversion says so where it meets it.
    fn load_from_values(
        &self,
        declared: &HashSet<VarPath>,
        held: &HashMap<VarPath, Value>,
    ) -> HashMap<NodeId, Value> {
        self.read_load_from(declared)
            .filter_map(|(site, target)| match target {
                LoadTarget::Variable(path) => Some((site.node, held.get(&path)?.clone())),
                LoadTarget::Anonymous | LoadTarget::Absent => None,
            })
            .collect()
    }

    /// Each `@LoadFrom(x)` site, with what its spelling addresses among the
    /// variables the retired version `declared`.
    ///
    /// The guard and conversion both read this, so the two cannot disagree about
    /// which variable a site names.
    fn read_load_from<'s>(
        &'s self,
        declared: &'s HashSet<VarPath>,
    ) -> impl Iterator<Item = (&'s LoadFromSite, LoadTarget)> {
        self.load_from_sites
            .iter()
            .map(|site| (site, site.resolve(declared)))
    }
}

/// A variable the running program is holding that a new version cannot take
/// over.
///
/// Both shapes are about the *value* having nowhere to go. A variable whose
/// recurrence now reads something else is not one of them: the value seeds and
/// the position restarts, since a position only means something in the domain it
/// was counted in.
#[derive(Debug)]
pub enum StateConflict {
    /// A clock that the replacement would rebuild still holds an unconsumed write.
    PendingHistory,
    /// The new version does not declare it, so its value has nowhere to be
    /// seeded and would be discarded.
    Dropped { path: VarPath },
    /// The new version adds the materialized view `view`, or changes its definition, over
    /// the cell `source`, which holds state. The view's cells would start from the
    /// definition over `source`'s initial value rather than over the value it holds.
    ViewOverHeldState { view: String, source: VarPath },
    /// The new version declares it at a different type. Its value cannot be the
    /// seed of a store that expects another shape: the store would be built
    /// around a constant of the wrong extent and fail on its first pull.
    Retyped {
        path: VarPath,
        held: Extent,
        declared: Extent,
    },
    /// The site that declared it still exists in the new version, declaring a
    /// different variable. See [`site_moved`].
    Moved { path: VarPath, now: VarPath },
    /// The new version has a `@LoadFrom(x)` where the running program declares
    /// `x` more than once under one chain, so the spelling names no one of them.
    ///
    /// The [`Moved`](Self::Moved) case with the load's own edit in the way: those
    /// declarations are told apart by position, and the content that would
    /// confirm a position is gone from every site a load sits in
    /// ([`LoadFromSite::resolve`]). Its remedy is the same one — name the
    /// declarations — which is why it renders in that group.
    LoadFromAnonymous { name: String },
    /// The new version loads a variable the running program declares but has
    /// decided no value for.
    ///
    /// A store nothing reads is never driven, so it holds nothing to hand on.
    /// Separate from [`Self::NoPredecessor`] because the name addresses a real
    /// variable: the source is right about where the value goes, and the value
    /// is what is missing.
    Undecided { path: VarPath },
    /// The new version reads `@LoadFrom(x)` at a shape the running program does
    /// not hold it at.
    ///
    /// The site's type is what inference concluded from the expression around
    /// it, so a record used one field at a time concludes a record of that one
    /// field. The value would become a constant of the wrong extent, as under
    /// [`Self::Retyped`] — separate from it because no declaration changed: the
    /// remedy is to state the shape, not to change one.
    LoadFromAt {
        path: VarPath,
        held: Extent,
        read: Extent,
    },
    /// The new version has a `@LoadFrom(x)` for a variable no running program
    /// holds. There is nothing to read: on a cold start there is no predecessor
    /// at all, and otherwise the predecessor has no variable of that name in
    /// scope at that point.
    ///
    /// Carries the bare spelling rather than a [`VarPath`], because nothing
    /// resolved: an address with an empty chain would read as one the source
    /// named, and the source names only `x`.
    ///
    /// No `@LoadFrom(x, default)` escape hatch answers this. A default turns the
    /// hard error back into a silent wrong answer, which is the failure the
    /// guard exists to remove — so a version containing a `@LoadFrom` is an
    /// upgrade of a specific predecessor, and the remedy is the version the
    /// author needs anyway: the one with the migration taken out.
    NoPredecessor { name: String },
    /// The running program holds it, or the new version declares or loads it, at a type
    /// that mentions a nominal type.
    ///
    /// Extents cannot carry such a value over: an extent is the nominal type's
    /// representation, which leaves out the type's name and its declaration's
    /// refinements, so a renamed type or a tightened refinement compares equal. The check
    /// the spec states compares the two declarations (`src/ccl/design/program-evolution.md`,
    /// "A nominal type is compared by declaration"); until it exists, every such value is
    /// refused, an unchanged declaration included.
    NominalState { path: VarPath },
}

/// A loop this version declares that begins above the beginning of what it
/// reads.
///
/// Reported rather than refused: the elements are gone, so folding from where
/// the input starts is the only thing left to do, and whether that is what the
/// author meant is not something the source says. Naming it is what makes the
/// choice visible until the source can state it — see
/// [`unreadable_inputs`](OpConversionContext::unreadable_inputs).
#[derive(Debug, Clone, PartialEq)]
pub struct UnreadableInput {
    /// The variable the loop accumulates into.
    pub path: VarPath,
    /// The positions of its input it will not see.
    pub missing: MissingRegion,
}

/// The positions of a loop's input a variable will not see: a prefix where the
/// version it replaces released one, and the exact positions it released otherwise.
#[derive(Debug, Clone, PartialEq)]
pub enum MissingRegion {
    /// The first `n` elements of a stream or a list, indexed from `0`.
    Elements(u64),
    /// Every position through this one, of a domain whose positions are not counted.
    Through(Value),
    /// The positions this predicate names, which are no prefix of the input.
    Region(Predicate),
}

impl std::fmt::Display for UnreadableInput {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.missing {
            MissingRegion::Elements(n) => write!(
                f,
                "{} starts at the value it declares and reads its input from element {n}: the \
                 first {n} were released before this version existed, so they are not in its \
                 value",
                self.path,
            ),
            MissingRegion::Through(through) => write!(
                f,
                "{} starts at the value it declares and reads its input past position \
                 {through}: the positions through it were released before this version \
                 existed, so they are not in its value",
                self.path,
            ),
            MissingRegion::Region(region) => write!(
                f,
                "{} starts at the value it declares and does not read positions {} of its \
                 input: they were released before this version existed, so they are not in its \
                 value",
                self.path,
                positions_named(region),
            ),
        }
    }
}

/// Spells the positions an `Intervals` region names: `{u0, u2}`, a run as `u4 to u7`, and an open
/// end as `u9 and above` or `u4 and below`. Each position is its `Value`'s `Display`, so an
/// unsigned position carries a `u` prefix. Any other predicate is spelled by its `Debug`.
fn positions_named(region: &Predicate) -> String {
    use intervalsets::Bounding;
    let Predicate::Intervals(runs) = region else {
        return format!("{region:?}");
    };
    let named: Vec<String> = runs
        .intervals()
        .iter()
        .map(|run| match (run.lval(), run.rval()) {
            (Some(first), Some(last)) if first == last => format!("{first}"),
            (Some(first), Some(last)) => format!("{first} to {last}"),
            (Some(first), None) => format!("{first} and above"),
            (None, Some(last)) => format!("{last} and below"),
            (None, None) => "every position".to_string(),
        })
        .collect();
    format!("{{{}}}", named.join(", "))
}

impl std::fmt::Display for StateConflict {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StateConflict::PendingHistory => write!(
                f,
                "a transaction store being replaced still holds unread cell history"
            ),
            StateConflict::Dropped { path } => write!(f, "{path} is no longer declared"),
            StateConflict::ViewOverHeldState { view, source } => write!(
                f,
                "this version adds the materialized view `{view}`, or changes its definition, \
                 over {source}, which holds state",
            ),
            StateConflict::Retyped {
                path,
                held,
                declared,
            } => write!(f, "{path} is now {declared} rather than {held}"),
            StateConflict::LoadFromAt { path, held, read } => write!(
                f,
                "`@LoadFrom` reads {path} as {read} where the running program holds it as {held}",
            ),
            StateConflict::Undecided { path } => write!(
                f,
                "{path} is declared but has decided no value, so there is nothing to load from it \
                 yet",
            ),
            StateConflict::NoPredecessor { name } => {
                write!(f, "`@LoadFrom({name})` has no variable to read")
            }
            StateConflict::NominalState { path } => write!(
                f,
                "{path} holds a value of a nominal type, which a reload does not carry over yet",
            ),
            StateConflict::LoadFromAnonymous { name } => write!(
                f,
                "`@LoadFrom({name})` names several declarations that are told apart only by \
                 where they appear",
            ),
            StateConflict::Moved { path, now } => {
                // Both directions of a swap are conflicts and describe one thing,
                // so they render identically and the caller's sort collapses them.
                let (first, second) = if path <= now {
                    (path, now)
                } else {
                    (now, path)
                };
                write!(
                    f,
                    "{first} and {second} are told apart only by where they appear, and this \
                     version moves a value between them",
                )
            }
        }
    }
}

/// Build an induction-domain store (a `mut` loop). Every induction store — plain,
/// conditional, or feed-carrying, over a finite or async extent — is single-writer
/// (recognition folds a conditional write to one carry-complete writer), so this
/// delegates to the position-driven changelog [`build_induction_store_single`].
fn build_induction_store(
    keys: &[TransactKey],
    writers: &[WriterSite],
    domain: &Type,
    value_tys: &HashMap<Label, Type>,
    paths: &[VarPath],
    ctx: &mut OpConversionContext,
) -> Result<StoreReadInfo, ConversionError> {
    let n_accs = keys.len();
    // At least one accumulator: an accumulator-free loop routes through
    // `transform_feed_only_loop` in the phase and never reaches here.
    debug_assert!(
        n_accs >= 1,
        "an induction store has at least one accumulator"
    );
    // An induction store is **always single-writer**: recognition folds every
    // conditional write to one carry-complete writer (`writes = Case[ĝ → w; true →
    // snapshot]`), so no multi-leg realization is needed. That one
    // writer — plain, conditional, or feed-carrying — compiles to the
    // position-driven `InductionStore` over the `Tile::Store` changelog, read
    // densely via `StoreDenseRead`. Finite (list) and async (`DataSource`) extents
    // share it: the driver reads the source by absolute position and tolerates
    // unordered/incremental arrival, so a finite loop is just the terminating
    // instance of the same changelog.
    let [w] = writers else {
        return Err(ConversionError::Unsupported(format!(
            "an induction store must have exactly one writer (recognition folds a \
             conditional write to one), got {}",
            writers.len()
        )));
    };
    debug_assert_eq!(
        n_accs,
        w.write_keys.len(),
        "the induction writer writes every accumulator key"
    );
    build_induction_store_single(keys, w, domain, value_tys, paths, ctx)
}

/// The parts of an induction store that its depth does not change: the read keys' extents,
/// the write keys, the reply-tap fields, and the per-key state tiling. A commit store keys
/// its reads and writes by decision rather than by position, so [`build_commit_store`]
/// assembles its own.
///
/// A tap is a write-only changelog key appended after the accumulators — a per-position
/// event rather than a carried mutable variable (`carried: None`), holding
/// `` {`fired{𝑉} | `idle} `` and omitted from the delta where it is `` `idle ``. `keys_map`
/// arrives holding the accumulators and leaves holding the taps beside them.
fn store_parts(
    w: &WriterSite,
    taps: Vec<(Label, Type)>,
    keys_map: &mut HashMap<Label, KeyReadInfo>,
    ctx: &mut OpConversionContext,
) -> Result<StoreParts, ConversionError> {
    let read_extents: Vec<Extent> = w
        .read_keys
        .iter()
        .map(|rk| {
            keys_map
                .get(&rk.field_key())
                .map(|info| info.value_extent.clone())
                .ok_or_else(|| {
                    ConversionError::Unsupported(format!("read key {rk} is not a store key"))
                })
        })
        .collect::<Result<_, _>>()?;
    let mut write_keys: Vec<Value> = w
        .write_keys
        .iter()
        .map(|n| store_key(&n.field_key()))
        .collect();
    let mut tap_fields: Vec<Label> = Vec::new();
    for (field, tap_ty) in taps {
        let value_extent = ctx.extent_of(&tap_ty)?;
        let runtime_key = store_key(&field);
        write_keys.push(runtime_key.clone());
        let prior = keys_map.insert(
            field.clone(),
            KeyReadInfo {
                by_item: None,
                carry_forward: false, // a tap fires only at its own position
                carried: None,
                cell_part: None,
                runtime_key,
                value_extent,
                holds_nominal: false,
            },
        );
        // A tap is minted into the double-underscore namespace
        // ([`Name::defer_tap_field`]), so it cannot be an accumulator's spelling;
        // this catches two taps landing on one field.
        debug_assert!(
            prior.is_none(),
            "two of this store's keys are labeled `{field}`, so one read resolves to the \
             other's value",
        );
        tap_fields.push(field);
    }
    let store_values = keys_map
        .iter()
        .map(|(field, info)| {
            (
                field.runtime_key(),
                Tiling::cells(info.value_extent.clone()),
            )
        })
        .collect();
    Ok(StoreParts {
        read_extents,
        write_keys,
        tap_fields,
        store_values,
    })
}

/// What [`store_parts`] assembles.
struct StoreParts {
    /// Per read key, the extent its value has — in body-parameter order.
    read_extents: Vec<Extent>,
    /// Keys written, in decision-`writes` order: the accumulators, then the tap keys.
    write_keys: Vec<Value>,
    /// The reply-tap fields, appended to each write set.
    tap_fields: Vec<Label>,
    /// The store's state, one field per key.
    store_values: HashMap<SmolStr, Tiling>,
}

/// A nested `Transact`'s curried source, split into the levels it leaves standing and the two
/// it recurs over.
///
/// A `Transact` reseeds at one enclosing position and sequences positions within it, which is the
/// two levels just below the `standing` ones the enclosing context already has, counted
/// from the top. Everything above stands: the `Transact` is replicated once per row of it, the
/// way [`Zip::new_at`](crate::interpreter::tile_operators::Zip::new_at) and [`VariantWrap::new_at`] leave theirs standing.
///
/// A nest three deep is therefore two `Transact`s, the inner one standing over the outer's
/// rows — not one `Transact` whose positions carry three components. The levels below the two
/// are the item's own, where the item is itself a collection.
fn split_nested_source(tiling: &Tiling, standing: usize) -> Option<(Vec<Extent>, Extent, Extent)> {
    let mut levels: Vec<Extent> = Vec::new();
    let mut at = tiling;
    while let Tiling::DataFunction { domain, codomain } = at {
        levels.push(domain.clone());
        at = codomain;
    }
    // Counted from the top: counting the `Transact`'s two from the bottom would read them off
    // the item where the item is itself a collection.
    let inner = levels.get(standing + 1)?.clone();
    let row = levels.get(standing)?.clone();
    levels.truncate(standing);
    Some((levels, row, inner))
}

/// Each key's seed, a morphism of the enclosing position, converted against the enclosing
/// rows: one seed per row, a row whose inner loop runs no position included.
fn convert_nested_seeds(
    keys: &[TransactKey],
    enclosing_fan: &Arc<FanOut>,
    ctx: &mut OpConversionContext,
) -> Result<Vec<Arc<dyn TileOperator>>, ConversionError> {
    keys.iter()
        .map(|k| convert_impl(&k.init, Some(enclosing_fan.slot()), ctx))
        .collect()
}

/// Compile a **nested** `Transact`'s components against the enclosing body's input.
///
/// Every component is an ordinary vectorized morphism of the enclosing parameter, so
/// this needs no machinery the top-level path does not have. What it produces, per
/// enclosing position:
///
/// - the **source**, `ᴘ ⇒ (Pos ⥤ item)`, as `Fun(OuterPos, Fun(InnerPos, item))` — one
///   inner collection per enclosing position, which is why an inner domain may depend on the
///   row and a product domain cannot express these loops;
/// - each accumulator's **seed**, `ᴘ ⇒ V`, one per enclosing position whether or not the row's
///   inner loop runs a position, so the store opens every row.
///
/// The body is compiled last: it reads the driver's rows, and the driver is built from
/// the rest.
fn build_nested_induction_store(
    keys: &[TransactKey],
    w: &WriterSite,
    bound_expr: &Expr,
    enclosing_input: Arc<dyn TileOperator>,
    ctx: &mut OpConversionContext,
) -> Result<StoreReadInfo, ConversionError> {
    let _scope = crate::ccl::provenance::converting(bound_expr.node_id());
    let runtime_key = |n: &Name| store_key(&n.field_key());
    let taps = body_tap_fields(&w.body.ty);
    // Each fan below shares a computed input between several readers, so each sits on a
    // `Memo`: a `FanOut` passes every slot's pull to its input, and without the cache each
    // reader recomputes the input once per lap. None of these fans' releases is read as a
    // drive's progress, which is what keeps a `Memo` off an iteration source.
    let enclosing_fan = Arc::new(FanOut::new(Arc::new(Memo::new(enclosing_input))));

    // `ᴘ ⇒ (Pos ⥤ item)` against the enclosing positions: one inner collection per row. Both
    // source shapes planning emits converge here — a `curry_over` for an inner source the
    // enclosing position does not name, and a bare projection where the row *is* the
    // collection — so neither is matched for.
    let source_nested = convert_impl(&w.source, Some(enclosing_fan.slot()), ctx)?;
    // The two levels this `Transact` recurs over, and the levels above it that it leaves
    // standing, so a `Transact` inside a deeper nest pairs the loop it belongs to rather than
    // the outermost one. The standing levels are the ones the enclosing context already
    // stands over: the level the `Transact` is converted at, less the row it iterates, which is
    // the level this `Transact`'s source adds beneath it.
    let above = ctx.level().enclosing().map_or(0, CurryLevel::index);
    let Some((standing, row_domain, inner_domain)) =
        split_nested_source(source_nested.tiling(), above)
    else {
        return Err(ConversionError::Unsupported(format!(
            "a nested `Transact`'s source is one inner collection per enclosing position, got {}",
            source_nested.tiling()
        )));
    };
    let source_fan = Arc::new(FanOut::new(Arc::new(Memo::new(source_nested))));
    // The body takes `(ᴘ, Pos)`, so each row's parameter is paired with the keys of **its
    // own** collection ([`Product::per_row_at`]).
    // The `Transact`'s rows stand beneath the levels left standing, and the pairing adds the
    // level beneath them: where the program puts this loop, not what the operands' tilings
    // happen to hold.
    let paired = CurryLevel::new(standing.len() + 1);
    let pairs = Arc::new(Uncurry::new_at(
        Arc::new(Product::per_row_at(
            enclosing_fan.slot(),
            source_fan.slot(),
            paired,
        )),
        CurryLevel::new(standing.len()),
    ));
    let pairs_fan = Arc::new(FanOut::new(Arc::new(Memo::new(pairs))));
    // The driver takes the source **curried**, one inner collection per enclosing position,
    // because that is where per-row completeness is stated: the outer level's
    // `domain_predicate` names the rows that will gain no more items, and flattening to
    // pair keys is what loses it. Without it a row is only complete once the next one
    // starts, and the next one is waiting on this one's final.
    let nested_source = source_fan.slot();
    let pair_domain = Extent::Record(HashMap::from([
        (tuple_field(0), row_domain),
        (tuple_field(1), inner_domain),
    ]));

    let mut keys_map: HashMap<Label, KeyReadInfo> = HashMap::with_capacity(keys.len());
    let mut seed_ops: Vec<Arc<dyn TileOperator>> = Vec::new();
    let mut store_seed_ops: Vec<(Value, Arc<dyn TileOperator>)> = Vec::new();
    // A seed is a morphism of the enclosing parameter, one per enclosing position, so it is
    // converted at the enclosing body's own iteration and reads its bindings as they are.
    let seeds = convert_nested_seeds(keys, &enclosing_fan, ctx);
    let value_tys = key_value_types(bound_expr);
    for (k, seed) in keys.iter().zip(seeds?) {
        let field = k.name.field_key();
        let rk = store_key(&field);
        let value_ty = &value_tys[&field];
        let value_extent = ctx.extent_of(value_ty)?;
        // Fanned, because a nested `Transact`'s seed has two readers: the driver snapshots
        // the body with it at an enclosing boundary, and the store folds a carry to it at
        // a position that writes nothing. One reader would leave the other disagreeing —
        // which is the shape of every "write between the loops" case.
        let seed_fan = Arc::new(FanOut::new(Arc::new(Memo::new(seed))));
        seed_ops.push(seed_fan.slot());
        store_seed_ops.push((rk.clone(), seed_fan.slot()));
        let prior = keys_map.insert(
            field.clone(),
            KeyReadInfo {
                by_item: None,
                // An accumulator, so it carries within an enclosing position. It hands nothing
                // across versions of its own: the *enclosing* store holds this variable,
                // and two stores claiming one identity is what `live_state` asserts
                // against.
                carry_forward: true,
                carried: None,
                cell_part: None,
                runtime_key: rk,
                value_extent,
                holds_nominal: false,
            },
        );
        debug_assert!(
            prior.is_none(),
            "two of this store's keys are labeled `{field}`, so one variable's read \
             resolves to the other's value",
        );
    }

    let item_ty = w
        .source
        .ty
        .codomain()
        .and_then(|c| c.codomain())
        .ok_or_else(|| {
            ConversionError::TypeError(format!(
                "a nested `Transact`'s source is `ᴘ ⇒ (Pos ⥤ item)`, got {}",
                w.source.ty
            ))
        })?;
    let item_extent = ctx.extent_of(&item_ty)?;
    let parts = store_parts(w, taps, &mut keys_map, ctx)?;

    let _writer_scope = crate::ccl::provenance::converting(w.body.node_id());
    // One store per enclosing position, each seeded from that row's own seed: a nested
    // recurrence restarts per row, so a flat log over pair positions would carry the
    // previous row's last write into a position that writes nothing.
    let store = InductionStore::new(
        store_seed_ops,
        parts.write_keys,
        parts.tap_fields.iter().map(Label::runtime_key).collect(),
        nested_engines_tiling(
            nested_source.tiling(),
            standing.len(),
            &pair_domain,
            parts.store_values,
        ),
        None,
    );
    let set_body = store.body_input_setter();
    let fan = Arc::new(FanOut::new_cyclic(Arc::new(store)));
    // The two things a nested drive adds: the enclosing parameter its body takes, and
    // where each accumulator restarts at an enclosing position boundary. The positions it
    // sequences are the inner half of the pair domain.
    let (nested, positions) =
        InductionDriver::nested_parts(pairs_fan.slot(), standing, &pair_domain);
    let driver = InductionDriver::new(
        fan.recurrence_slot(),
        nested_source,
        Some(nested),
        seed_ops
            .into_iter()
            .map(|op| Arc::new(Memo::new(op)) as Arc<dyn TileOperator>)
            .collect(),
        w.read_keys.iter().map(runtime_key).collect(),
        parts.read_extents,
        item_extent,
        positions,
        None,
    );
    // The body runs one iteration deeper than everything around it: its input is this
    // `Transact`'s positions, where a binding made in the enclosing body is keyed by the
    // enclosing one. A reference to such a binding is lifted rather than read through,
    // which is what the depth tells the `Var` arm.
    ctx.iterations.push(OpenIteration {
        source: source_fan.clone(),
        paired,
    });
    let body = convert_lifted(&w.body, Some(Arc::new(driver)), ctx);
    ctx.iterations.pop();
    set_body(body?);
    Ok(StoreReadInfo {
        fan,
        keys: keys_map,
        kind: StoreReadKind::NestedInductionChangelog,
        date_commits: Default::default(),
        // Set by `bind_nested_store`, as `bind_store` sets a top-level store's.
        site: ContentHash(0),
    })
}

/// Build a single-writer induction store as a position-driven [`InductionStore`]
/// over a [`Tile::Store`] changelog, wired as a cycle through a
/// `FanOut::new_cyclic`: the store consumes the body's decisions, and an
/// [`InductionDriver`] reads the changelog back to produce the body's
/// `(prev…, item)` input. Mirrors [`build_commit_store`]'s writer setup, but
/// driven by iteration position — one writer, no conflict, no retry. Reads
/// mutable variable as [`StoreReadKind::InductionChangelog`]:
/// each `__hist.k` folds the changelog at every position the store decided via
/// [`StoreDenseRead`], the dense `Fun(D, V)` a co-iterated read consumes; the trailing
/// read is [`StoreFinalRead`].
fn build_induction_store_single(
    keys: &[TransactKey],
    w: &WriterSite,
    domain: &Type,
    value_tys: &HashMap<Label, Type>,
    paths: &[VarPath],
    ctx: &mut OpConversionContext,
) -> Result<StoreReadInfo, ConversionError> {
    let taps = body_tap_fields(&w.body.ty);
    let runtime_key = |n: &Name| store_key(&n.field_key());
    let domain = strip_refinements(domain);

    let continues = ctx.store_continues(keys, paths);

    // Each accumulator becomes a mutable variable key: its seed op (its value before any
    // position, read per pull until it settles) plus a dense-read entry carrying that
    // value as the leading-carry fold default.
    let mut keys_map: HashMap<Label, KeyReadInfo> = HashMap::with_capacity(keys.len());
    let mut seed_ops: Vec<(Value, Arc<dyn TileOperator>)> = Vec::new();
    for (i, k) in keys.iter().enumerate() {
        let field = k.name.field_key();
        let rk = store_key(&field);
        let value_ty = &value_tys[&field];
        let value_extent = ctx.extent_of(value_ty)?;
        // A variable the replaced version was carrying resumes from the value it
        // held; one this version introduces starts from the init it declares.
        // Rebuilding a store therefore changes what the loop does next without
        // discarding what it had accumulated, which is what distinguishes
        // swapping the logic from recomputing the program.
        let carried = ctx.offer.mutable_state.get(&paths[i]);
        let seed_op: Arc<dyn TileOperator> = match carried {
            Some(carried) => {
                trace!("resuming {field} from the retired version's value");
                Arc::new(Constant::new(carried.clone(), value_extent.clone()))
            }
            None => convert_impl(&k.init, None, ctx)?,
        };
        seed_ops.push((rk.clone(), seed_op));
        let prior = keys_map.insert(
            field.clone(),
            KeyReadInfo {
                by_item: None,
                // An accumulator persists across positions. A literal init is the
                // leading-carry fold default; a *conditional* single-writer loop
                // does have leading carries (positions before the first
                // committing write), and those read the accumulator's seed, which the
                // store holds beside its changelog — not this default, which anchors a
                // computed-init empty fold.
                carry_forward: true,
                carried: Some(paths[i].clone()),
                cell_part: None,
                runtime_key: rk,
                value_extent,
                holds_nominal: value_ty.mentions_nominal(),
            },
        );
        debug_assert!(
            prior.is_none(),
            "two of this store's keys are labeled `{field}`, so one variable's read \
resolves to the other's value",
        );
    }

    // The body reads each accumulator's snapshot then the loop item, produced by
    // the driver — the same body shape a commit writer expects
    // (`let accᵢ = p.i … let item = p.r`).
    let item_ty = w.source.ty.codomain().ok_or_else(|| {
        ConversionError::TypeError(format!(
            "induction-store writer source must have function type, got {}",
            w.source.ty
        ))
    })?;
    let item_extent = ctx.extent_of(&item_ty)?;
    let raw_domain = w.source.ty.domain().ok_or_else(|| {
        ConversionError::TypeError(format!(
            "induction-store writer source must have function type, got {}",
            w.source.ty
        ))
    })?;
    let induction_extent = ctx.key_extent_of(&strip_refinements(&raw_domain))?;
    // Where this store's recurrence starts, which is wherever its source still
    // offers positions. A source this version keeps has passed some of them
    // already; a freshly-built iteration over a data source resumes after the
    // release that source carried forward ([`source_start`]), and one over a
    // collection after nothing.
    //
    // Both the store's decided frontier and the drive's window base come from this:
    // a store based below every position its input will offer waits for an element
    // that is not coming.
    // An induction drive releases its source in order, so it resumes past a position and not
    // from a region.
    let IterationInput {
        op: source_op,
        resumed_after,
        ..
    } = ctx.iteration_input(&w.source, source_start(&domain, ctx), continues, |ctx| {
        convert_impl(&w.source, None, ctx)
    })?;
    // A reply (`out << e`) rides this loop body as `__to_<defer>` decision taps — the same
    // shape a commit writer carries (see `build_commit_store`) — so the write keys, the tap
    // fields and the per-key state come from the shared assembly.
    let parts = store_parts(w, taps, &mut keys_map, ctx)?;

    // As in `build_commit_store`: the store, its fan slots and its driver are
    // all minted after the writer's own subexpressions have been converted, so
    // they attribute to the writer rather than to the enclosing binding.
    let _writer_scope = crate::ccl::provenance::converting(w.body.node_id());
    let read_keys: Vec<_> = w.read_keys.iter().map(runtime_key).collect();
    let mut driver_seeds = HashMap::new();
    for (key, seed) in &mut seed_ops {
        if read_keys.contains(key) {
            let shared = Arc::new(FanOut::new(seed.clone()));
            *seed = shared.slot();
            driver_seeds.insert(key.clone(), shared);
        }
    }
    let driver_seeds = read_keys
        .iter()
        .map(|key| driver_seeds[key].slot())
        .collect();
    let store = InductionStore::new(
        seed_ops,
        parts.write_keys,
        parts.tap_fields.iter().map(Label::runtime_key).collect(),
        full_store_tiling(induction_extent.clone(), parts.store_values),
        resumed_after.clone(),
    );
    let set_body = store.body_input_setter();
    // Cyclic: the driver reads this store's changelog back to recover each
    // position's previous accumulator, so one fan slot feeds the cycle and the
    // rest serve the downstream `__hist.k` dense reads.
    let fan = Arc::new(FanOut::new_cyclic(Arc::new(store)));
    let driver = InductionDriver::new(
        // The driver is placed inside this store by `set_body` below, so its
        // read of the store's changelog is a recurrence rather than a reader.
        fan.recurrence_slot(),
        source_op,
        // No rows above it: the body takes the position alone and the accumulator carries
        // from the store's own seed at the first one.
        None,
        driver_seeds,
        read_keys,
        parts.read_extents,
        item_extent,
        induction_extent.clone(),
        resumed_after,
    );
    // The body runs over the store's own domain, whatever the `Transact` sits in.
    set_body(convert_at(
        &w.body,
        Some(Arc::new(driver)),
        CurryLevel::new(1),
        ctx,
    )?);
    Ok(StoreReadInfo {
        fan,
        keys: keys_map,
        kind: StoreReadKind::InductionChangelog,
        date_commits: Default::default(),
        // Set by `bind_store`, which is what knows the store's identity.
        site: ContentHash(0),
    })
}

/// The `(store, field)` of a `__hist.field` read on a registered store, if `e` is one.
/// The same shape the generic `Apply`/`Proj` arm matches, factored out so the
/// `FinalRead` arm can recognise its own operand.
fn as_store_read(e: &Expr, ctx: &OpConversionContext) -> Option<(Name, Label)> {
    let TypedExprNode::Apply { argument, function } = &e.node else {
        return None;
    };
    let (TypedExprNode::Var(name), TypedExprNode::Proj(ProjKey::Field(field))) =
        (&argument.node, &function.node)
    else {
        return None;
    };
    ctx.lookup_store(name)?;
    Some((name.clone(), field.clone()))
}

/// A cell history subscribes to the store once for all parts of the cell.
fn convert_cell_history(
    argument: &Expr,
    edit_extent: Option<(Extent, MapProjection)>,
    ctx: &OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let bindings = match &argument.node {
        TypedExprNode::Tuple(bindings) => bindings.as_slice(),
        _ => std::slice::from_ref(argument),
    };
    let mut keys = Vec::new();
    let mut source = None;
    for binding in bindings {
        let (name, field) = as_store_read(binding, ctx).ok_or_else(|| {
            ConversionError::Unsupported("history requires a commit store binding".into())
        })?;
        let store = ctx.lookup_store(&name).expect("a store read has a store");
        if store.kind != StoreReadKind::Commit
            || source
                .replace(name.clone())
                .is_some_and(|previous| previous != name)
        {
            return Err(ConversionError::Unsupported(
                "a cell history requires one commit store".into(),
            ));
        }
        keys.push(&store.keys[&field]);
    }
    let store = ctx
        .lookup_store(&source.expect("a cell has storage"))
        .unwrap();
    let fan = store
        .fan
        .view(match (edit_extent.as_ref(), keys.as_slice()) {
            (Some(_), [key]) => StoreOutput::MapHistory(key.runtime_key.clone()),
            _ => StoreOutput::History(keys.iter().map(|k| k.runtime_key.clone()).collect()),
        });
    // A projection of the edits has the same owner and feedback lifetime as
    // a projection of the resulting values. Never retain our own clock.
    let slot = if ctx.feedback.contains(&(fan.id(), argument.node_id())) {
        fan.recurrence_slot()
    } else {
        ctx.slot_read_by(&fan, argument)
    };
    if let Some((extent, projection)) = edit_extent {
        if matches!(projection, MapProjection::Edits {delay} if delay > 0) {
            store
                .date_commits
                .store(true, std::sync::atomic::Ordering::Relaxed);
        }
        let [key] = keys.as_slice() else {
            return Err(ConversionError::Unsupported(
                "an edit history needs a single map".into(),
            ));
        };
        return Ok(Arc::new(StoreDenseRead::edits(
            slot,
            key.runtime_key.clone(),
            projection,
            fan.publication(),
            extent,
        )));
    }
    let parts = keys
        .iter()
        .map(|k| {
            (
                k.runtime_key.clone(),
                k.cell_part.as_ref().map(|p| p.runtime_key()),
            )
        })
        .collect();
    Ok(Arc::new(StoreDenseRead::committed(
        slot,
        parts,
        carried_extent(&keys),
    )))
}

/// A key's value once its store has settled — [`StoreFinalRead`] over the store fan.
///
/// Shared by the two terminal reads, which differ in what mints them and not in what
/// they sample: a surface `await_final` on a `Txn` key, and the trailing read of an
/// induction accumulator. Only a nested induction store reads per row: a commit store's tiling
/// is a bare store with no levels above it, so `await_final` always reads its current slot.
fn convert_store_settled_read(
    reader: &Expr,
    store_name: &Name,
    field: &Label,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let info = ctx.lookup_store(store_name).ok_or_else(|| {
        ConversionError::Unsupported(format!("unknown transactional store {store_name}"))
    })?;
    let key = info.keys.get(field).ok_or_else(|| {
        ConversionError::Unsupported(format!("unknown key {field} on store {store_name}"))
    })?;
    let (runtime_key, value_extent) = (key.runtime_key.clone(), key.value_extent.clone());
    let fan = info.fan.clone();
    // A nested store is one store per enclosing position, so its settled read is one per row:
    // the levels standing above the stores are the store tiling's collection levels.
    let levels_above = fan.tiling().levels();
    Ok(Arc::new(StoreFinalRead::per_row_at(
        // Both slots retain the store's current values and release its history as the store
        // publishes. A scalar read takes the store's current value once in each version, so its
        // slot replaces no reader; a read per row reads the rows its predecessor left.
        match levels_above {
            0 if info.kind == StoreReadKind::Commit
                && ctx.feedback.contains(&(fan.id(), reader.node_id())) =>
            {
                fan.view(StoreOutput::Final(runtime_key.clone()))
                    .current_recurrence_slot()
            }
            0 if info.kind == StoreReadKind::Commit => fan
                .view(StoreOutput::Final(runtime_key.clone()))
                .current_slot(),
            0 => fan.current_slot(),
            _ => ctx.current_slot_read_by(&fan, reader),
        },
        runtime_key,
        value_extent,
        levels_above,
    )))
}

/// Compile `__hist.field` as an induction history or a transaction reply.
/// [`convert_store_settled_read`] handles a projection under `final_read`.
fn convert_store_read(
    reader: &Expr,
    store_name: &Name,
    field: &Label,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let info = ctx.lookup_store(store_name).ok_or_else(|| {
        ConversionError::Unsupported(format!("unknown transactional store {store_name}"))
    })?;
    let key = info.keys.get(field).ok_or_else(|| {
        ConversionError::Unsupported(format!("store {store_name} has no key {field}"))
    })?;
    match info.kind {
        StoreReadKind::Commit => {
            // The driver reads a cell at its snapshot. Only replies reach this projection.
            let tap = key.by_item.as_ref().ok_or_else(|| {
                ConversionError::Unsupported(format!(
                    "transaction cell {store_name}.{field} requires a snapshot or final read"
                ))
            })?;
            if ctx.feedback.contains(&(info.fan.id(), reader.node_id())) {
                Ok(ctx.slot_read_by(&tap.readers.published_by(&info.fan, true), reader))
            } else {
                Ok(ctx.slot_read_by(&tap.readers, reader))
            }
        }
        // Each enclosing row has its own history. An accumulator holds its value
        // between writes. A reply appears only at the positions where it fired.
        StoreReadKind::InductionChangelog | StoreReadKind::NestedInductionChangelog => {
            Ok(Arc::new(StoreDenseRead::new(
                ctx.slot_read_by(&info.fan, reader),
                key.runtime_key.clone(),
                key.value_extent.clone(),
                key.carry_forward,
            )))
        }
    }
}

/// Whether projecting `name` out of `input` is a [`SelectField`] rather than the
/// `RecordField` application.
///
/// Every field of a bare product is a tile. Under a collection the record's fields share its
/// levels, and a release naming keys of one cannot reach the input ([`SelectField`]), so the
/// application keeps every record it can materialize into a column. A record holding a level
/// is one it cannot, and then every field of it goes this way.
fn selects_a_tile(tiling: &Tiling, name: &str) -> bool {
    match tiling {
        Tiling::Record(fields) => fields.contains_key(name),
        _ => matches!(
            tiling.deepest_values(),
            Tiling::Record(fields) if fields.contains_key(name) && fields.values().any(Tiling::holds_a_level)
        ),
    }
}

/// `strength_over` over `input`, one row per position of the level it is converted at: each row
/// beside each value of the collection `collections` makes from it, under that value's key.
///
/// The row side is `input` itself, or `part` of it for a strength with a part. `collections` reads
/// the input too, so it is fanned to both and the product takes the two sides directly.
fn strength_over_at(
    input: Arc<dyn TileOperator>,
    part: Option<&Expr>,
    ctx: &mut OpConversionContext,
    collections: impl FnOnce(
        Arc<dyn TileOperator>,
        &mut OpConversionContext,
    ) -> Result<Arc<dyn TileOperator>, ConversionError>,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let level = ctx.level();
    let fan_out = Arc::new(FanOut::new(Arc::new(Memo::new(input))));
    let collections = collections(fan_out.slot(), ctx)?;
    let rows = match part {
        Some(part) => convert_impl(part, Some(fan_out.slot()), ctx)?,
        None => fan_out.slot(),
    };
    Ok(Arc::new(Product::per_row_values_at(
        rows,
        collections,
        level,
    )))
}

/// The builtin under a `curry`, if `expr` is `curry(b)` — `Apply { argument: Builtin(b),
/// function: Builtin(Curry) }`. A partial application of a tupled builtin is the only shape
/// `Curry` takes that op-conversion compiles.
fn as_curried_builtin(expr: &Expr) -> Option<Builtin> {
    let TypedExprNode::Apply { argument, function } = &expr.node else {
        return None;
    };
    if as_builtin(function) != Some(Builtin::Curry) {
        return None;
    }
    as_builtin(argument)
}

/// Lift `op`, holding one value per row of the iteration `open` runs inside, into the keys
/// beneath each of those rows.
///
/// A binding is not inlined into the deeper term and not recompiled against it — a `Let` is
/// where sharing is decided, so a collection-valued binding would become several tiles over
/// unrelated domains and a non-recomputable one would be built twice. It stays the one tile
/// it already is, paired with the keys under each of its rows ([`Product`]) and read
/// back off the pair. The level it gains is the level the reference runs over, which is why
/// the pair is left standing rather than flattened: a nested body reads its two levels as
/// two.
fn lift_into_iteration(
    op: Arc<dyn TileOperator>,
    open: &OpenIteration,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let paired = Arc::new(Product::per_row_at(op, open.source.slot(), open.paired));
    // The pairing adds its level at `open.paired`, so the pairs stand one level further in.
    proj_named_field(
        paired,
        &tuple_field(0),
        CurryLevel::new(open.paired.index() + 1),
    )
}

/// Lift `op`, holding one value per row at `bound_at`, to the rows of `input` at `level`,
/// further in: each value is paired with the keys beneath its row in `input`, one level at a
/// time, and read back off the pair — the construction [`lift_into_iteration`] makes for an
/// iteration a nested `Transact` opens. Only the keys of `input` are read: at a row, a
/// comprehension map's input is the binding's own row paired with each element
/// (`strength_over`), so the binding's value there is the value the reference wants.
fn lift_into_level(
    op: Arc<dyn TileOperator>,
    input: Arc<dyn TileOperator>,
    bound_at: CurryLevel,
    level: CurryLevel,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let keys = Arc::new(FanOut::new(Arc::new(Memo::new(input))));
    (bound_at.index()..level.index()).try_fold(op, |op, row| {
        let paired = Arc::new(Product::per_row_at(op, keys.slot(), CurryLevel::new(row)));
        proj_named_field(paired, &tuple_field(0), CurryLevel::new(row + 1))
    })
}

/// Build an operator that extracts a named field from the record codomain of `input`.
///
/// Produces `MapResult(input, Constant(RecordField(name)))`.
fn proj_named_field(
    input: Arc<dyn TileOperator>,
    name: &str,
    level: CurryLevel,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    if selects_a_tile(input.tiling(), name) {
        return Ok(Arc::new(SelectField::new(input, name)));
    }
    let record_extent = value_extent_at(input.tiling(), level);
    let field_extent = field_extent_of(&record_extent, name)?;
    Ok(map_function(
        input,
        FunctionDef::RecordField(SmolStr::new(name)),
        field_extent,
        level,
    ))
}

/// Apply a built-in binary operation to `input`.
///
/// `input` must produce a record with fields `_0` and `_1` — either as a
/// `DataFunction` over some domain (morphism context) or as a `Scalar`
/// constant record (scalar context).  Returns `MapResult(input, Constant(BinOp(op)))`.
fn apply_binop(
    input: Arc<dyn TileOperator>,
    op: InterpreterBinOp,
    level: CurryLevel,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    // The output's extent is the operator's alone, and the input still has to be an operand
    // pair.
    field_extent_of(&value_extent_at(input.tiling(), level), &tuple_field(0))?;
    let out_extent = binop_output_extent(op);
    Ok(map_function(
        input,
        FunctionDef::BinOp(op),
        out_extent,
        level,
    ))
}

/// `chain`'s elements applied in turn to `input`, each prefix that fuses converted to one
/// [`ScalarProgram`](scalar_expr::ScalarProgram) map ([`fusable_prefix`]) and every other element
/// by [`convert_impl`].
fn convert_chain(
    chain: &[Expr],
    input: Option<Arc<dyn TileOperator>>,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let mut result = input;
    let mut rest = chain;
    // The steps after one that narrows the keys see a subset of the chain's input.
    let mut narrowed_here = 0;
    while let [elem, after @ ..] = rest {
        if let Some(fused) = result
            .as_deref()
            .and_then(|input| fusable_prefix(rest, input.tiling(), ctx))
        {
            let input = result.take().expect("fusable_prefix read an input");
            // The map replaces the chain up to its last element, whose result it
            // yields, so that element is the expression it belongs to.
            let last = &rest[fused.consumed - 1];
            debug_assert!(
                last.ty
                    .codomain()
                    .and_then(|ty| ctx.bound_of(&ty).ok())
                    .is_some_and(|want| extent_shapes_agree(&fused.codomain, &want)),
                "the fused prefix yields {}, where its last element {} has type {}",
                fused.codomain,
                symbolic(last),
                last.ty
            );
            let _scope = crate::ccl::provenance::converting(last.node_id());
            result = Some(map_function(
                input,
                FunctionDef::Scalar(fused.program),
                fused.codomain,
                ctx.level(),
            ));
            rest = &rest[fused.consumed..];
            continue;
        }
        result = Some(convert_impl(elem, result.take(), ctx)?);
        if crate::ccl::simplify::narrows_keys(elem) {
            ctx.narrowed += 1;
            narrowed_here += 1;
        }
        rest = after;
    }
    ctx.narrowed -= narrowed_here;
    Ok(result.expect("a chain with no input has an element"))
}

/// The pointwise prefix of `chain` that fuses into one
/// [`ScalarProgram`](scalar_expr::ScalarProgram) map over `input`, when `input` holds a column of
/// values at the level `ctx` converts at.
fn fusable_prefix(
    chain: &[Expr],
    input: &Tiling,
    ctx: &OpConversionContext,
) -> Option<scalar_expr::Fused> {
    let column = column_extent(input, ctx)?;
    scalar_expr::fuse_prefix(chain, &column, &|ty| ctx.extent_of(ty).ok())
}

/// [`fusable_prefix`] for a filter's predicate ([`scalar_expr::fuse_predicate`]).
fn fusable_predicate(
    chain: &[Expr],
    input: &Tiling,
    ctx: &OpConversionContext,
) -> Option<scalar_expr::Fused> {
    let column = column_extent(input, ctx)?;
    scalar_expr::fuse_predicate(chain, &column, &|ty| ctx.extent_of(ty).ok())
}

/// The extent of the column of values `input` holds at the level `ctx` converts at, or `None`
/// where `input` holds no such column. A bare product's fields are tiles and a value holding a
/// level is not a column, so a program has nothing to read in either ([`selects_a_tile`]).
fn column_extent(input: &Tiling, ctx: &OpConversionContext) -> Option<Extent> {
    let level = ctx.level();
    if matches!(input, Tiling::Record(_)) || input.values_at(level).holds_a_level() {
        return None;
    }
    Some(value_extent_at(input, level))
}

/// `MapResult(input, Constant(def))`: `def`, typed `domain ⇒ codomain`, applied to each value of
/// `input` at `level`. The `domain` is the extent `input` holds at `level`.
fn map_function(
    input: Arc<dyn TileOperator>,
    def: FunctionDef,
    codomain: Extent,
    level: CurryLevel,
) -> Arc<dyn TileOperator> {
    let domain = value_extent_at(input.tiling(), level);
    let fn_value = Value::ComputableFunction(def);
    let fn_extent = Extent::Function {
        domain: Box::new(domain),
        codomain: Box::new(codomain),
    };
    Arc::new(MapResult::new_at(
        input,
        Arc::new(Constant::new(fn_value, fn_extent)),
        level,
    ))
}

/// A realized conditional: its legs, merged at the bound the sum it is typed as declares
/// ([`UnionOperator::new_flat_over`]).
fn realized(
    operands: &[Expr],
    expr: &Expr,
    input: Option<Arc<dyn TileOperator>>,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    // An opened sum, the function view `σ ⤇ V` a `Case` inside a predicate has after
    // `lambda_elim`, carries no binder, so no kind is here to bound the legs' keys.
    assert!(
        expr.ty.witness_kind().is_some(),
        "a realized conditional typed by an opened sum reached op-conversion, with no witness \
         kind to bound its legs' keys: {}",
        expr.ty
    );
    // A fed union merges one level above its input, where the arms split the input's rows. A
    // realized leg is a whole collection per row, so that merge would put each leg's keys at
    // the wrong level. No program feeds one: a realized conditional stands where its witness
    // is bound, outside any row.
    if input.is_some() {
        return Err(ConversionError::Unsupported(
            "a fed realized conditional: its legs are whole collections per row, and the fed \
             union merges rows the arms split"
                .to_string(),
        ));
    }
    let Extent::Function { domain, codomain } = ctx.extent_of(&expr.ty)? else {
        unreachable!("a sum converts to a function extent: {}", expr.ty)
    };
    union_operand_ops(
        operands,
        UnionShape::DisjointJoin {
            over: Some(*domain),
        },
        *codomain,
        None,
        ctx,
    )
}
/// Which of the two collection-combining operations a union node denotes.
///
/// Read off the node rather than inferred: `Copair` is a **copairing** (operands
/// over distinct index sets, result on their coproduct) and `DisjointJoin` is a
/// **join of partial maps over one domain** (result on that domain, defined only
/// where the operands are disjoint). Input-presence does not distinguish them — it
/// decides only *how* the operands are wired.
#[derive(Debug, Clone, PartialEq, Eq)]
enum UnionShape {
    /// Each operand's arm tagged by `tags`, in operand order ([`copair_tags`]).
    Copair { tags: Vec<FieldKey> },
    /// `over` is the bound the merged keys range over where the operands' domains differ,
    /// the legs of a realized sum ([`UnionOperator::new_flat_over`]); `None` merges over
    /// the domain they share.
    DisjointJoin { over: Option<Extent> },
}

/// The tag of each of a copairing's `n` operands, in operand order: a channel's sites, as its
/// type records them ([`crate::ccl::site::channel_tags`]), and the operands' positions otherwise.
fn copair_tags(ty: &Type, n: usize) -> Vec<FieldKey> {
    crate::ccl::site::channel_tags(ty, n).unwrap_or_else(|| (0..n).map(FieldKey::Index).collect())
}

/// The merged column's value extent, read off the union **node's** type.
///
/// A union node is typed `D ⤇ V`, and `V` is the arms' join as inference computed
/// it — in the full type lattice, with the record and variant width rules the
/// runtime [`Extent`] has no counterpart for. So the operator is told what its
/// codomain is rather than re-deriving one from the operand tilings, which is the
/// same move `compile_list_fn` and `VariantProject` make for their element and
/// payload extents.
fn union_codomain_extent(
    node_ty: &Type,
    ctx: &mut OpConversionContext,
) -> Result<Extent, ConversionError> {
    let codomain = node_ty.codomain().ok_or_else(|| {
        ConversionError::TypeError(format!(
            "a union node is a collection `D ⤇ V`, so its type has a codomain; got {node_ty}"
        ))
    })?;
    ctx.extent_of(&codomain)
}

fn union_operand_ops(
    operands: &[Expr],
    shape: UnionShape,
    declared_codomain: Extent,
    input: Option<Arc<dyn TileOperator>>,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    // A flat union merges its arms by key and keeps no record of which arm delivered one, so
    // its arms must be disjoint by how they were built; a debug build checks the shape here.
    if cfg!(debug_assertions)
        && matches!(shape, UnionShape::DisjointJoin { .. })
        && let Some(gap) =
            crate::ccl::ccl_utils::disjoint_join_gap(&mut Closed::default(), operands)
    {
        let legs: Vec<String> = operands.iter().map(symbolic).collect();
        panic!("a disjoint join's legs are not disjoint by construction: {gap}: {legs:?}");
    }
    match input {
        None => {
            let ops = operands
                .iter()
                .map(|e| convert_impl(e, None, ctx))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(match shape {
                UnionShape::Copair { tags } => {
                    Arc::new(UnionOperator::new_tagged(ops, tags, declared_codomain))
                        as Arc<dyn TileOperator>
                }
                UnionShape::DisjointJoin { over } => Arc::new(UnionOperator::new_flat_over(
                    ops,
                    over,
                    declared_codomain,
                    CurryLevel::OUTERMOST,
                )),
            })
        }
        // A **fed** union: fan the input to every operand (each restricts its own
        // slot of the same element stream) and flat-merge, so the result stays on
        // that one extent and co-iterates with a sibling field — the writer-body
        // fan-out `⧺ᵢ (filter_values(π̂ᵢ) ≫ eᵢ)`, and the `match` fan-out.
        //
        // That is a **disjoint join**, and only a disjoint join: a flat merge
        // reassembles one domain, which is not what a copairing denotes. A fed
        // copairing would instead have to demultiplex the input stream by tag, feed
        // each arm the rows carrying its own, and re-tag the outputs; no operator does
        // that. Programs reach here — a union-domained collection read at a projected
        // index, which is what a `++` generator beside a second generator lowers to
        // (`tests/it/compilation_pipeline/scalars_collections.rs`,
        // `an_inline_union_generator_beside_a_second_generator`). So this names the missing
        // capability rather than compiling the operation as the one it is not. The
        // `Apply(Tuple, Copair)` form is the one nothing builds: it requires a `++`
        // inside a lambda over the parameter, which fails upstream at the post-elim
        // typecheck.
        Some(inp) => {
            let UnionShape::DisjointJoin { over } = shape else {
                return Err(ConversionError::Unsupported(
                    "a fed copairing: its arms are over distinct index sets, so they \
                     cannot flat-merge back onto one domain, and no tagged fed form \
                     is built yet"
                        .to_string(),
                ));
            };
            // `Memo` the shared fed input so the fan's slots (one per arm) stay
            // consistent under a re-entrant pull — the transaction writer pulls the
            // body once per proposal.
            // The arms partition the level the copairing is converted at, so they merge one
            // level above it.
            let level = ctx
                .level()
                .enclosing()
                .expect("a fed disjoint join partitions the keys its input stands at, and a scalar has none");
            let fan = Arc::new(FanOut::new(Arc::new(Memo::new(inp))));
            let ops = operands
                .iter()
                .map(|e| convert_impl(e, Some(fan.slot()), ctx))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Arc::new(UnionOperator::new_flat_over(
                ops,
                over,
                declared_codomain,
                level,
            )))
        }
    }
}

/// Apply a std primitive to `input`, which holds its argument: the one parameter's value, or the
/// record `{_0, _1, …}` of the arguments' tuple. `codomain` is the extent of the declared result
/// type, which lowering checked against the primitive's signature, so its columns are the ones the
/// primitive answers ([`primitive_result_column`](crate::interpreter::primitive_result_column)).
/// Returns `MapResult(input, Constant(Primitive(p)))`.
fn apply_primitive(
    input: Arc<dyn TileOperator>,
    p: crate::primitive::Primitive,
    codomain: Extent,
    level: CurryLevel,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let answered = crate::interpreter::primitive_result_column(p);
    if Tile::from_values(Vec::new(), &codomain) != answered {
        return Err(ConversionError::TypeError(format!(
            "{} answers the column {answered:?}, but its declared result type's extent is {codomain:?}",
            p.spelling()
        )));
    }
    Ok(map_function(
        input,
        FunctionDef::Primitive(p),
        codomain,
        level,
    ))
}

/// Apply a built-in unary operation to the input stream.
///
/// `input` must have a `DataFunction` tiling.
/// Returns `MapResult(input, Constant(UnaryOp(op)))`.
fn apply_unaryop(
    input: Arc<dyn TileOperator>,
    op: UnaryOpKind,
    level: CurryLevel,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let out_extent = unaryop_output_extent(&op);
    Ok(map_function(
        input,
        FunctionDef::UnaryOp(op),
        out_extent,
        level,
    ))
}

fn apply_aggregate(
    input: Arc<dyn TileOperator>,
    op: AggregateKind,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    Ok(Arc::new(ExtractAggregate::new(
        Arc::new(Aggregate::new(input, op)),
        op,
        true,
    )))
}

/// Returns the [`Builtin`] referenced by `expr`, if any.
///
/// Used by the dispatch in [`convert_impl`] to recognise applications of
/// individual primitives.
fn as_builtin(expr: &Expr) -> Option<Builtin> {
    if let TypedExprNode::Builtin(b) = &expr.node {
        Some(b.clone())
    } else {
        None
    }
}

/// Map a [`Builtin`] to an interpreter [`InterpreterBinOp`].
///
/// Returns `None` for built-ins that are not binary operation combinators. The operator
/// itself converts (`impl From<crate::ccl::BinOpKind>` in `src/ccl/ops.rs`); what this adds
/// is the `Builtin` unwrap.
fn builtin_to_binop(b: Builtin) -> Option<InterpreterBinOp> {
    let Builtin::BinOp(op) = b else {
        return None;
    };
    if op == crate::ccl::BinOpKind::Compare(crate::ccl::CompareKind::SameValue) {
        return None;
    }
    Some(op.into())
}

/// Map a [`Builtin`] to a [`UnaryOpKind`].
///
/// Returns `None` for built-ins that are not unary operation combinators.
fn builtin_to_unaryop(b: Builtin) -> Option<UnaryOpKind> {
    Some(match b {
        Builtin::Neg => UnaryOpKind::Neg,
        Builtin::NotFn => UnaryOpKind::Not,
        _ => return None,
    })
}

/// Output [`Extent`] for a [`UnaryOpKind`].
fn unaryop_output_extent(op: &UnaryOpKind) -> Extent {
    match op {
        UnaryOpKind::Neg => Extent::Base(BaseType::Int),
        UnaryOpKind::Not => Extent::Base(BaseType::Bool),
    }
}

/// The extent of the values `tiling` holds at `level`: what an operation applied there
/// takes.
fn value_extent_at(tiling: &Tiling, level: CurryLevel) -> Extent {
    tiling.values_at(level).extent()
}

/// Extract the extent of a named record field.
fn field_extent_of(record_extent: &Extent, field_name: &str) -> Result<Extent, ConversionError> {
    match record_extent.record_fields() {
        Some(fields) => fields
            .get(field_name)
            .cloned()
            .ok_or_else(|| ConversionError::TypeError(format!("record has no field {field_name}"))),
        None => Err(ConversionError::TypeError(format!(
            "Proj applied to non-record extent {record_extent:?}"
        ))),
    }
}

/// `⟨a, b⟩` split into its two legs.
fn zip_pair(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let TypedExprNode::Apply { argument, function } = &expr.node else {
        return None;
    };
    if as_builtin(function) != Some(Builtin::Zip) {
        return None;
    }
    let TypedExprNode::Tuple(elts) = &argument.node else {
        return None;
    };
    match elts.as_slice() {
        [source, default] => Some((source, default)),
        _ => None,
    }
}

/// The input a zip's non-leaf arms read: the input itself for a lone reader, a memoized fan
/// otherwise.
///
/// A fan exists so that several arms share one upstream producer. A single reader has no one to
/// share with, so it reads the input directly. A leaf arm is a source over its own domain and
/// reads none (`is_leaf_zip_arm`).
enum ZipReaders {
    Lone(Option<Arc<dyn TileOperator>>),
    Fan(Arc<FanOut>),
}

impl ZipReaders {
    fn new<'e>(
        input: Arc<dyn TileOperator>,
        arms: impl Iterator<Item = &'e Expr>,
        ctx: &OpConversionContext,
    ) -> Self {
        match arms.filter(|e| !is_leaf_zip_arm(e, ctx)).count() {
            1 => Self::Lone(Some(input)),
            _ => Self::Fan(Arc::new(FanOut::new(Arc::new(Memo::new(input))))),
        }
    }

    /// The input `arm` reads, or `None` for a leaf arm. A lone reader takes the input, so it is
    /// asked for once.
    fn input_for(
        &mut self,
        arm: &Expr,
        ctx: &OpConversionContext,
    ) -> Option<Arc<dyn TileOperator>> {
        if is_leaf_zip_arm(arm, ctx) {
            return None;
        }
        match self {
            Self::Lone(input) => Some(
                input
                    .take()
                    .expect("a lone reader is the zip's one non-leaf arm, asked once"),
            ),
            Self::Fan(fan) => Some(fan.slot()),
        }
    }
}

/// Whether a `zip` arm is a **leaf source** over its own domain — a store read `__hist.k` — rather
/// than an iteration-driven morphism. Such an arm is converted with *no* input (it would reject the
/// fanned iteration input); [`zip_arms_at`] ([`zip_arms_named_at`] for a record) co-aligns it with
/// the input-driven arms by domain position. This is the cross-domain co-iteration shape: a commit
/// writer's source (`zip((reqs, __cnt.acc))`).
fn is_leaf_zip_arm(expr: &Expr, ctx: &OpConversionContext) -> bool {
    // A nested store's read, `__hist ≫ .k` — one inner history per enclosing position, over the
    // store's own rows.
    if as_nested_store_read(expr, ctx).is_some() {
        return true;
    }
    match &expr.node {
        // `__hist.k` — a store read.
        TypedExprNode::Apply { argument, function }
            if matches!(&function.node, TypedExprNode::Proj(ProjKey::Field(_))) =>
        {
            matches!(&argument.node, TypedExprNode::Var(n) if ctx.lookup_store(n).is_some())
        }
        _ => false,
    }
}

/// A read of key `field` of a nested induction store, and the steps after it.
struct NestedStoreRead<'a> {
    /// The store variable the read names, which is the reader of the store's fan-out.
    at: &'a Expr,
    store: Name,
    field: Label,
    steps: Vec<&'a Expr>,
}

/// A nested store's read with its steps. The read answers one inner history per row of the
/// level the read is converted at, and its steps take that history's values, so they convert
/// one level in, as `map`'s function does.
fn convert_nested_store_read(
    read: NestedStoreRead<'_>,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let mut op = convert_store_read(read.at, &read.store, &read.field, ctx)?;
    if read.steps.is_empty() {
        return Ok(op);
    }
    // The steps take the history's values, which stand beneath every level of the read
    // but the value's own: the enclosing rows and the inner history's positions. The level
    // the read is converted at need not count the enclosing rows, so it does not fix theirs.
    let value_levels = ctx
        .lookup_store(&read.store)
        .and_then(|info| info.keys.get(&read.field))
        .map_or(0, |key| Tiling::from_extent(&key.value_extent).levels());
    let values = CurryLevel::new(
        CurryLevel::values_of(op.tiling())
            .index()
            .checked_sub(value_levels)
            .expect("a nested store read holds its values beneath its positions"),
    );
    let enclosing = ctx.level.replace(values);
    for step in read.steps {
        match convert_as_chain(step, Some(op), ctx) {
            Ok(next) => op = next,
            Err(e) => {
                ctx.level = enclosing;
                return Err(e);
            }
        }
    }
    ctx.level = enclosing;
    Ok(op)
}

/// `expr` as a read of a **nested** induction store's key: `__hist ≫ .k`, a morphism of the
/// enclosing position (`src/ccl/design/ir.md`, "`Transact` — the domain-parameterized recurrence
/// carrier"). Steps on the read history's values are spelled the way `plan_loops` spells
/// them for a per-row value, `(__hist ≫ .k, steps ▷ const) ▷ zip ≫ compose`.
fn as_nested_store_read<'a>(
    expr: &'a Expr,
    ctx: &OpConversionContext,
) -> Option<NestedStoreRead<'a>> {
    let TypedExprNode::Compose(elts) = &expr.node else {
        return None;
    };
    nested_store_read_of(elts, ctx)
}

/// [`as_nested_store_read`] over the elements of a compose: exactly the read, so a chain
/// it heads can take the rest as steps on it.
fn nested_store_read_of<'a>(
    elts: &'a [Expr],
    ctx: &OpConversionContext,
) -> Option<NestedStoreRead<'a>> {
    match elts {
        [paired, compose] if as_builtin(compose) == Some(Builtin::Compose) => {
            let (read, lifted) = zip_pair(paired)?;
            let TypedExprNode::Apply { argument, function } = &lifted.node else {
                return None;
            };
            if as_builtin(function) != Some(Builtin::Const) {
                return None;
            }
            let mut read = as_nested_store_read(read, ctx)?;
            // Steps on the values ride inside the zip; one nested inside another is not a
            // shape `plan_loops` emits.
            if !read.steps.is_empty() {
                return None;
            }
            read.steps = match &argument.node {
                TypedExprNode::Compose(steps) => steps.iter().collect(),
                _ => vec![argument.as_ref()],
            };
            Some(read)
        }
        [hist, proj] => {
            let (TypedExprNode::Var(store), TypedExprNode::Proj(ProjKey::Field(field))) =
                (&hist.node, &proj.node)
            else {
                return None;
            };
            let info = ctx.lookup_store(store)?;
            (info.kind == StoreReadKind::NestedInductionChangelog).then(|| NestedStoreRead {
                at: hist,
                store: store.clone(),
                field: field.clone(),
                steps: Vec::new(),
            })
        }
        _ => None,
    }
}

/// A constant gate decides the entire domain at once. Broadcasting it to each
/// input key first would lose the evidence for keys that have yet to arrive.
fn restrict_domain(
    predicate: &Expr,
    input: Arc<dyn TileOperator>,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    if let Some(gate) = is_const(predicate) {
        let gate = convert_impl(gate, None, ctx)?;
        return Ok(Arc::new(Filter::new_at(
            Arc::new(MapDomain::new(input)),
            gate,
            CurryLevel::OUTERMOST,
        )));
    }
    let predicate = convert_impl(predicate, Some(input), ctx)?;
    Ok(Arc::new(Restrict::new(predicate)))
}

/// Returns `Some(x)` if `expr` is `x ▷ const` where `x` has scalar CCL type.
///
/// Function-typed `x` (e.g. a `Proj` morphism) is excluded: compiling
/// `Proj(...) ▷ const` would yield a function-tiled `const_arm` that the
/// zip-with-const path's [`MapResultToConst`] caller can't combine via
/// `scalar_tile_to_column_value` later in the pipeline.  Filtering here
/// keeps that caller from ever seeing a function-typed argument.
fn is_const(expr: &Expr) -> Option<&Expr> {
    if let TypedExprNode::Apply { function, argument } = &expr.node
        && as_builtin(function) == Some(Builtin::Const)
        && !matches!(
            crate::ccl::generalize::opened(&argument.ty),
            Type::Fun { .. }
        )
    {
        return Some(argument.as_ref());
    }
    None
}

fn is_applied_permute_domain(expr: &Expr) -> bool {
    if let TypedExprNode::Apply { function, .. } = &expr.node {
        as_builtin(function) == Some(Builtin::PermuteDomain)
    } else {
        false
    }
}

fn extract_usize_list(expr: &Expr) -> Result<Vec<usize>, ConversionError> {
    let TypedExprNode::List(list) = &expr.node else {
        return Err(ConversionError::Unsupported(
            "permute_domain requires literal list arg".into(),
        ));
    };

    list.iter()
        .map(|e| {
            let TypedExprNode::Lit(Lit::Int(n)) = &e.node else {
                return Err(ConversionError::Unsupported(
                    "permute_domain requires literal list arg".into(),
                ));
            };
            n.to_u64()
                .and_then(|n| usize::try_from(n).ok())
                .ok_or_else(|| {
                    ConversionError::Unsupported("permute_domain position is not a `usize`".into())
                })
        })
        .collect::<Result<Vec<_>, _>>()
}

fn convert_permute_domain(
    function: &Expr,
    argument: &Expr,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let TypedExprNode::Apply {
        function: inner_func,
        argument: inner_arg,
    } = &function.node
    else {
        unreachable!();
    };
    assert_eq!(as_builtin(inner_func), Some(Builtin::PermuteDomain));

    let permutation = extract_usize_list(inner_arg)?;

    Ok(Arc::new(PermuteRecordDomain::new(
        convert_impl(argument, None, ctx)?,
        permutation,
    )))
}

fn is_applied_flatten_domain(expr: &Expr) -> bool {
    if let TypedExprNode::Apply { function, .. } = &expr.node {
        as_builtin(function) == Some(Builtin::FlattenDomain)
    } else {
        false
    }
}

fn convert_flatten_domain(
    function: &Expr,
    argument: &Expr,
    ctx: &mut OpConversionContext,
) -> Result<Arc<dyn TileOperator>, ConversionError> {
    let TypedExprNode::Apply {
        function: inner_func,
        argument: inner_arg,
    } = &function.node
    else {
        unreachable!();
    };
    assert_eq!(as_builtin(inner_func), Some(Builtin::FlattenDomain));

    let flatten_indices = extract_usize_list(inner_arg)?;

    Ok(Arc::new(FlattenTupleDomain::new(
        convert_impl(argument, None, ctx)?,
        flatten_indices,
    )))
}

/// Whether `tiling` is a variant's: a union column, or a union of arm tiles where a payload holds
/// a collection.
fn is_a_union(tiling: &Tiling) -> bool {
    matches!(tiling, Tiling::Union(_))
}

#[cfg(test)]
mod recomputability_tests {
    use super::*;
    use crate::ccl::Occurrence;
    use crate::ccl::{Lit, TypedExpr};

    fn source(name: &str) -> TypedExpr {
        TypedExpr::new(TypedExprNode::Source(name.to_string(), Vec::new()))
    }

    #[test]
    fn a_term_built_from_literals_is_recomputable() {
        let e = TypedExpr::let_bind(
            "a",
            Occurrence::mint(),
            TypedExpr::lit(Lit::int(1)),
            TypedExpr::let_bind(
                "b",
                Occurrence::mint(),
                TypedExpr::var("a"),
                TypedExpr::var("b"),
            ),
        );
        assert!(
            nodes_reaching(&e, [reads_a_source])[0].is_empty(),
            "nothing here reads a source"
        );
    }

    #[test]
    fn reading_a_source_reaches_every_term_above_it_and_every_use_of_its_binding() {
        let bound = source("orders");
        let use_in_body = TypedExpr::var("a");
        let (bound_id, use_id) = (bound.node_id(), use_in_body.node_id());
        let e = TypedExpr::let_bind("a", Occurrence::mint(), bound, use_in_body);

        let [out] = nodes_reaching(&e, [reads_a_source]);
        assert!(out.contains(&bound_id), "the source itself");
        assert!(
            out.contains(&use_id),
            "a `Var` answers for what it is bound to"
        );
        assert!(out.contains(&e.node_id()), "and the term above both");
    }

    #[test]
    fn a_binding_is_out_of_scope_in_its_own_bound_expression_and_after_its_body() {
        // `let a = <source> in a` sits under `let a = 1 in …`, so the outer `a`
        // and the inner one are different bindings that share a spelling. The
        // walk must answer for the innermost one in the inner body and for the
        // outer one everywhere else — a scope stack rather than a map.
        let outer_use = TypedExpr::var("a");
        let inner_use = TypedExpr::var("a");
        let (outer_id, inner_id) = (outer_use.node_id(), inner_use.node_id());
        let inner = TypedExpr::let_bind("a", Occurrence::mint(), source("orders"), inner_use);
        let e = TypedExpr::let_bind(
            "a",
            Occurrence::mint(),
            TypedExpr::lit(Lit::int(1)),
            TypedExpr::tuple(vec![inner, outer_use]),
        );

        let [out] = nodes_reaching(&e, [reads_a_source]);
        assert!(
            out.contains(&inner_id),
            "the inner `a` is the source-bound one"
        );
        assert!(
            !out.contains(&outer_id),
            "the outer `a` is bound to a literal, and the inner binding is out of scope for it"
        );
    }
}

#[cfg(test)]
mod variant_ctor_tests {
    use super::*;
    use crate::ccl::Occurrence;
    use crate::ccl::{
        BaseType as CclBase, BindingTransparency, Lit, Type, TypedExpr, TypedExprNode,
    };
    use crate::interpreter::UnionArm;
    use crate::interpreter::tile_operators::{
        ProducerBase, Tile, TileProducer, impl_producer_base,
    };
    use crate::interpreter::tiling::{Predicate, TileGuard};
    use crate::interpreter::{ColumnValue, Consumer, SubscribeContext, Value};
    use crate::pretty_graph::Inspection;
    use crate::pretty_tree::InspectNode;
    use bit_set::BitSet;

    /// Build a fully-typed leaf `TypedExpr`.
    fn typed(node: TypedExprNode, ty: Type) -> TypedExpr {
        TypedExpr::new(node).with_ty(ty)
    }

    /// A `[commit(Int), abort(Unit)]` variant type — the shape the transaction
    /// decision will carry.
    fn commit_abort_ty(payload: Type) -> Type {
        Type::variant(vec![
            (FieldKey::Name("commit".into()), payload),
            (FieldKey::Name("abort".into()), Type::Base(CclBase::Unit)),
        ])
    }

    /// Drive an operator once and return its tile: each breaker beneath it consumes its input
    /// whole, inputs before readers, and the operator is then read whole.
    fn drive(op: Arc<dyn TileOperator>) -> Tile {
        let mut cx = SubscribeContext::new();
        let mut producer =
            op.clone()
                .clone()
                .subscribe(op.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        crate::interpreter::tile_operators::test_helpers::consume_breakers(&*producer);
        producer.read_in_pipeline(producer.tiling().universal_guard())
    }

    /// A scalar `` `commit(7) `` op-converts to a `Scalar(Union)` tile whose single
    /// row reads back as `Value::Union { tag: Name("commit"), inner: Int(7) }`. This exercises
    /// the net-new `VariantCtor` op-conversion arm end-to-end (construct → read).
    #[test]
    fn variant_ctor_op_conversion_reads_back_union() {
        let payload = typed(TypedExprNode::Lit(Lit::int(7)), Type::Base(CclBase::Int));
        let vc = typed(
            TypedExprNode::VariantCtor {
                tag_occurrence: Occurrence::mint(),
                tag: "commit".into(),
                payload: Box::new(payload),
            },
            commit_abort_ty(Type::Base(CclBase::Int)),
        );

        let mut ctx = OpConversionContext::new();
        let op = convert_to_operators(&vc, &mut ctx).expect("op-conversion");
        let tile = drive(op);

        let cv @ Tile::Union(_) = &tile else {
            panic!("expected a union tile, got {tile:?}");
        };
        assert_eq!(cv.len(), 1);
        assert_eq!(
            cv.index_at(0),
            Value::Union {
                tag: FieldKey::Name("commit".into()),
                inner: Box::new(Value::int(7)),
            }
        );
    }

    /// The `abort` arm (a nullary unit payload) reads back as
    /// `Value::Union { tag: Name("abort"), inner: Unit }`.
    #[test]
    fn variant_ctor_abort_arm() {
        let payload = typed(TypedExprNode::Lit(Lit::Unit), Type::Base(CclBase::Unit));
        let vc = typed(
            TypedExprNode::VariantCtor {
                tag_occurrence: Occurrence::mint(),
                tag: "abort".into(),
                payload: Box::new(payload),
            },
            commit_abort_ty(Type::Base(CclBase::Int)),
        );

        let mut ctx = OpConversionContext::new();
        let op = convert_to_operators(&vc, &mut ctx).expect("op-conversion");
        let tile = drive(op);

        let cv @ Tile::Union(_) = &tile else {
            panic!("expected a union tile, got {tile:?}");
        };
        assert_eq!(
            cv.index_at(0),
            Value::Union {
                tag: FieldKey::Name("abort".into()),
                inner: Box::new(Value::Unit),
            }
        );
    }

    /// `VariantCtor` survives the `channelize` → `lambda_elim` pass-throughs and
    /// still op-converts to the same union value — the foundational guarantee
    /// that lets a later branch emit a variant-shaped decision through the pipeline.
    #[test]
    fn variant_ctor_survives_channelize_and_lambda_elim() {
        let payload = typed(TypedExprNode::Lit(Lit::int(3)), Type::Base(CclBase::Int));
        let vc = typed(
            TypedExprNode::VariantCtor {
                tag_occurrence: Occurrence::mint(),
                tag: "commit".into(),
                payload: Box::new(payload),
            },
            commit_abort_ty(Type::Base(CclBase::Int)),
        );

        let channelized = crate::ccl::channelize::run(vc).expect("channelize");
        let lowered = crate::ccl::lambda_elim::run(channelized).expect("lambda_elim");

        let mut ctx = OpConversionContext::new();
        let op = convert_to_operators(&lowered, &mut ctx).expect("op-conversion");
        let tile = drive(op);

        let cv @ Tile::Union(_) = &tile else {
            panic!("expected a union tile, got {tile:?}");
        };
        assert_eq!(
            cv.index_at(0),
            Value::Union {
                tag: FieldKey::Name("commit".into()),
                inner: Box::new(Value::int(3)),
            }
        );
    }

    // -----------------------------------------------------------------------
    // Variant *elimination* — scrutinee-`Case` → union of tag-restricts.
    // -----------------------------------------------------------------------

    use crate::ccl::{
        ArithmeticKind, BinOpKind, Branch, CompareKind, FieldKey, Pattern, TypedBinding,
    };

    fn bool_true() -> TypedExpr {
        typed(
            TypedExprNode::Lit(Lit::Bool(true)),
            Type::Base(CclBase::Bool),
        )
    }

    fn binding(name: &str, ty: Type) -> TypedBinding {
        TypedBinding {
            parameter_mode: Default::default(),
            occurrence: Occurrence::mint(),
            name: name.into(),
            ty,
            user_annotation: None,
            transparency: BindingTransparency::Transparent,
            site: None,
        }
    }

    /// A test operator yielding one fixed tile, then empty after a universal
    /// release — mirroring [`Constant`]'s release discipline so a `Memo` fanning
    /// it (the zip's shared input) does not re-merge the tile into itself.
    struct FixedStreamOp {
        tile: Tile,
        tiling: Tiling,
    }

    impl TileOperator for FixedStreamOp {
        // A test double holds no operator, and no session walks one.
        fn visit_inputs(
            &self,
            _visit: &mut dyn FnMut(crate::interpreter::operator_graph::InputEdgeSpec<'_>),
        ) {
        }
        fn tiling(&self) -> &Tiling {
            &self.tiling
        }
        fn subscribe(
            self: Arc<Self>,
            _intent_guard: TileGuard,
            _consumer: Box<dyn Consumer>,
            _cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            Box::new(FixedStreamProducer {
                base: ProducerBase::unowned(FixedStreamProducer::alloc_id(), &self.tiling),
                tile: self.tile.clone(),
                released: std::sync::atomic::AtomicBool::new(false),
            })
        }
    }

    struct FixedStreamProducer {
        base: ProducerBase,
        tile: Tile,
        released: std::sync::atomic::AtomicBool,
    }

    impl TileProducer for FixedStreamProducer {
        impl_producer_base!();
        fn add_inspect_children(
            &self,
            node: InspectNode,
            _walk: &mut Inspection<'_>,
        ) -> InspectNode {
            node
        }
        fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
            if self.released.load(std::sync::atomic::Ordering::Relaxed) {
                self.tiling().empty_tile()
            } else {
                self.tile.clone()
            }
        }
        fn release_impl(&self, obsolete_guard: TileGuard) {
            if obsolete_guard.is_universal() {
                self.released
                    .store(true, std::sync::atomic::Ordering::Relaxed);
            }
        }
    }

    /// **Outer-binder arm, end-to-end.** A per-key-view shape — the arm reads
    /// *both* the scrutinee record's sibling field (`__c.time`) and the commit
    /// payload (`w`):
    ///
    ///   `λ __c → match __c.decision { commit(w) → {out_t: __c.time, out_w: w} }`
    ///
    /// lambda_elim compiles it to the zip form `⟨id, .decision ▷
    /// variant_project(0)⟩ ≫ (λ (__c, w) → …)`; we drive that over a
    /// two-row `{time, decision: commit}` stream. The outer element and the
    /// tag-restricted payload co-iterate by key through the `Zip`, so each row
    /// pairs its own `time` with its own commit payload.
    #[test]
    fn variant_elim_outer_binder_zip() {
        let int_ty = Type::Base(CclBase::Int);
        let decision_ty = Type::variant(vec![(FieldKey::Name("commit".into()), int_ty.clone())]);
        let rec_ty = Type::Record(vec![
            ("time".into(), int_ty.clone()),
            ("decision".into(), decision_ty.clone()),
        ]);
        let out_rec_ty = Type::Record(vec![
            ("out_t".into(), int_ty.clone()),
            ("out_w".into(), int_ty.clone()),
        ]);

        let c_decision = typed(
            TypedExprNode::Apply {
                argument: Box::new(typed(TypedExprNode::Var("__c".into()), rec_ty.clone())),
                function: Box::new(
                    TypedExpr::proj_field("decision")
                        .with_ty(Type::fun(rec_ty.clone(), decision_ty.clone())),
                ),
            },
            decision_ty.clone(),
        );
        let c_time = typed(
            TypedExprNode::Apply {
                argument: Box::new(typed(TypedExprNode::Var("__c".into()), rec_ty.clone())),
                function: Box::new(
                    TypedExpr::proj_field("time")
                        .with_ty(Type::fun(rec_ty.clone(), int_ty.clone())),
                ),
            },
            int_ty.clone(),
        );
        // {out_t: __c.time, out_w: w} — reads outer (__c.time) and payload (w).
        let arm_body = typed(
            TypedExprNode::Record(vec![
                RecordEntry::new("out_t", Occurrence::mint(), c_time),
                RecordEntry::new(
                    "out_w",
                    Occurrence::mint(),
                    typed(TypedExprNode::Var("w".into()), int_ty.clone()),
                ),
            ]),
            out_rec_ty.clone(),
        );
        let case = typed(
            TypedExprNode::Case {
                scrutinee: Some(Box::new(c_decision)),
                branches: vec![Branch {
                    pattern: Some(Pattern {
                        head_occurrence: Occurrence::mint(),
                        head: crate::ccl::PatternHead::Tag("commit".into()),
                        binding: binding("w", int_ty.clone()),
                        empty_payload: false,
                    }),
                    guard: bool_true(),
                    body: arm_body,
                }],
                refuted: Default::default(),
            },
            out_rec_ty.clone(),
        );
        let matcher = typed(
            TypedExprNode::Lambda {
                params: vec![binding("__c", rec_ty.clone())],
                body: Box::new(case),
            },
            Type::fun(rec_ty.clone(), out_rec_ty.clone()),
        );

        // Compile the matcher to a point-free transformer.
        let channelized = crate::ccl::channelize::run(matcher).expect("channelize");
        let transformer = crate::ccl::lambda_elim::run(channelized).expect("lambda_elim");

        // A two-row `{time, decision: commit(_)}` stream: (time 10, commit 1),
        // (time 20, commit 2). Built at the op boundary — a variant *record*
        // stream is not expressible as pure CCL without planning (`VariantCtor`
        // op-conversion is scalar-only), so we inject the stream as the fed input.
        let stream_extent = Extent::Record(HashMap::from([
            ("time".into(), Extent::Base(BaseType::Int)),
            (
                "decision".into(),
                // Keyed by the tag the `decision_ty` above declares: a named sum's
                // extent carries its names, and the projection looks `commit` up by
                // name.
                Extent::Union(TagMap::from_arms(vec![(
                    FieldKey::Name("commit".into()),
                    Extent::Base(BaseType::Int),
                )])),
            ),
        ]));
        let stream_tile = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::record(HashMap::from([
                ("time".into(), Tile::Scalar(ColumnValue::ints(vec![10, 20]))),
                (
                    "decision".into(),
                    // Both rows carry `commit`, so the arm owns rows 0 and 1.
                    Tile::Union(TagMap::from_arms(vec![(
                        FieldKey::Name("commit".into()),
                        UnionArm::new(vec![0, 1], Tile::Scalar(ColumnValue::ints(vec![1, 2]))),
                    )])),
                ),
            ]))),
            Predicate::True,
            BitSet::new(),
        );
        let stream_tiling = Tiling::data_function(Extent::UInt, Tiling::cells(stream_extent));
        let stream_op: Arc<dyn TileOperator> = Arc::new(FixedStreamOp {
            tile: stream_tile,
            tiling: stream_tiling,
        });

        let mut ctx = OpConversionContext::new();
        let op = convert_at(&transformer, Some(stream_op), CurryLevel::new(1), &mut ctx)
            .expect("op-conversion");
        let tile = drive(op);

        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("expected Function, got {tile:?}");
        };
        assert_eq!(domain, Box::new(Tile::from_uints(vec![0, 1])));
        // The arm body's record is element-wise over the zipped pair, so it fuses into one
        // column of records (`src/ccl/design/optimization.md`, "Element-wise chains").
        let Tile::Record { fields, .. } = *codomain else {
            panic!("expected a column of records, got {codomain:?}");
        };
        // Each row keeps its own outer `time` (10, 20) paired with its own commit
        // payload (1, 2), so the outer element and the payload co-iterate by key.
        assert_eq!(
            fields["out_t"],
            Tile::Scalar(ColumnValue::ints(vec![10, 20]))
        );
        assert_eq!(fields["out_w"], Tile::Scalar(ColumnValue::ints(vec![1, 2])));
    }

    /// **In-lambda `VariantCtor` composes** — the writer-decision shape. A
    /// value-`Case` in a lambda whose arms *construct* variants:
    ///
    ///   ``λ p → Case[ p == 0 → `commit(p + 1) ; true → `abort(unit) ]``
    ///
    /// The Phase-A probe rejected this (`Err(Unsupported … VariantCtor)`): the
    /// value-`Case` fan-out `⧺ᵢ (filter_values(π̂ᵢ) ≫ eᵢ)` needs each arm `eᵢ`
    /// to elaborate to a point-free morphism `param_ty ⇒ Variant`, which the
    /// `VariantCtor` had no arm for. With `variant_wrap` the commit arm becomes
    /// ``(p + 1) ≫ variant_wrap(`commit)`` and composes; the const abort arm lifts
    /// via ``const(`abort(unit))``. Driven over `[0, 1]`, position 0 (`p == 0`)
    /// commits `p + 1 = 1`, position 1 aborts.
    #[test]
    fn variant_ctor_in_lambda_composes() {
        let int_ty = Type::Base(CclBase::Int);
        let variant_ty = commit_abort_ty(int_ty.clone());

        let p_eq_0 = typed(
            TypedExprNode::BinOp {
                left: Box::new(typed(TypedExprNode::Var("p".into()), int_ty.clone())),
                op: BinOpKind::Compare(CompareKind::Equals),
                right: Box::new(typed(TypedExprNode::Lit(Lit::int(0)), int_ty.clone())),
                obligation: Default::default(),
            },
            Type::Base(CclBase::Bool),
        );
        let p_plus_1 = typed(
            TypedExprNode::BinOp {
                left: Box::new(typed(TypedExprNode::Var("p".into()), int_ty.clone())),
                op: BinOpKind::Arithmetic(ArithmeticKind::Add),
                right: Box::new(typed(TypedExprNode::Lit(Lit::int(1)), int_ty.clone())),
                obligation: Default::default(),
            },
            int_ty.clone(),
        );
        let commit_body = typed(
            TypedExprNode::VariantCtor {
                tag_occurrence: Occurrence::mint(),
                tag: "commit".into(),
                payload: Box::new(p_plus_1),
            },
            variant_ty.clone(),
        );
        let abort_body = typed(
            TypedExprNode::VariantCtor {
                tag_occurrence: Occurrence::mint(),
                tag: "abort".into(),
                payload: Box::new(typed(
                    TypedExprNode::Lit(Lit::Unit),
                    Type::Base(CclBase::Unit),
                )),
            },
            variant_ty.clone(),
        );
        let case = typed(
            TypedExprNode::Case {
                scrutinee: None,
                branches: vec![
                    Branch {
                        pattern: None,
                        guard: p_eq_0,
                        body: commit_body,
                    },
                    Branch {
                        pattern: None,
                        guard: bool_true(),
                        body: abort_body,
                    },
                ],
                refuted: Default::default(),
            },
            variant_ty.clone(),
        );
        let matcher = typed(
            TypedExprNode::Lambda {
                params: vec![binding("p", int_ty.clone())],
                body: Box::new(case),
            },
            Type::fun(int_ty.clone(), variant_ty),
        );

        // Elaborating the in-lambda VariantCtor arms must now succeed (the
        // Phase-A probe returned Err here).
        let channelized = crate::ccl::channelize::run(matcher).expect("channelize");
        let transformer = crate::ccl::lambda_elim::run(channelized).expect("lambda_elim");

        // Drive over the value stream [0, 1] (injected at the op boundary).
        let stream_op: Arc<dyn TileOperator> = Arc::new(FixedStreamOp {
            tile: Tile::data_function(
                Tile::from_uints(vec![0, 1]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![0, 1]))),
                Predicate::True,
                BitSet::new(),
            ),
            tiling: Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int))),
        });

        let mut ctx = OpConversionContext::new();
        let op = convert_at(&transformer, Some(stream_op), CurryLevel::new(1), &mut ctx)
            .expect("op-conversion");
        let tile = drive(op);

        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("expected Function, got {tile:?}");
        };
        assert_eq!(domain, Box::new(Tile::from_uints(vec![0, 1])));
        let cv @ Tile::Union(_) = *codomain else {
            panic!("expected union values, got {codomain:?}");
        };
        // p == 0 → commit(1); p == 1 → abort(unit).
        assert_eq!(
            cv.index_at(0),
            Value::Union {
                tag: FieldKey::Name("commit".into()),
                inner: Box::new(Value::int(1)),
            }
        );
        assert_eq!(
            cv.index_at(1),
            Value::Union {
                tag: FieldKey::Name("abort".into()),
                inner: Box::new(Value::Unit),
            }
        );
    }
}
