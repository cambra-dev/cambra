//! Tile operator and producer types for the CCL dataflow graph.
//!
//! A [`TileOperator`] is a static descriptor of a computation node — it knows
//! its output [`Tiling`] and can create a live [`TileProducer`] via
//! [`TileOperator::subscribe`].  A [`TileProducer`] is the runtime counterpart:
//! it can answer `get` queries and accept `release` notifications.
//!
//! Operators and producers mirror each other: `FooOperator` / `FooProducer`
//! pairs appear throughout the module.
//!
//! The operators are grouped into submodules by cohesive operator+producer
//! cluster; this `mod.rs` carries the shared spine (the [`TileOperator`] /
//! [`TileProducer`] traits, `OperatorBase` and [`ProducerBase`] with their
//! `impl_*_base` macros, and [`TilePathStep`]) and re-exports every cluster so
//! consumers continue to reach items as `tile_operators::X`.

#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ConsumeInPipeline as _;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
use smol_str::SmolStr;
use std::sync::PoisonError;
use std::sync::RwLock;
use std::{
    collections::HashMap,
    sync::Arc,
    sync::{Mutex, OnceLock},
};

use log::trace;

use crate::interpreter::DataSourceDomainExtentImpl;
use crate::interpreter::dispatcher::Pushes;
use crate::interpreter::tiling::Restates;
pub use crate::interpreter::tiling::{
    CurryLevel, FunctionGuard, Predicate, Tile, TileGuard, Tiling,
};
use crate::{
    ccl::provenance::NodeId,
    interpreter::operator_graph::{EdgeKind, InputEdgeSpec},
    interpreter::value_probe::ProbeSlot,
    interpreter::{
        Consumer, Extent, Projection, SharedConsumer, SubscribeContext, Value, forwarding_consumer,
        forwarding_consumer_keeping_keys, validate_tile, widening,
    },
    pretty_graph::{Inspection, VizOptions},
    pretty_tree::InspectNode,
};

mod aggregate;
mod breaker_reader;
pub(crate) mod checkpoint;
pub(crate) use breaker_reader::share_breaker;
pub(crate) use checkpoint::{Changes, DecodedParts, KeyChanges, KeyFilter, KeyedParts, Part};
mod combinators;
mod cycle_slot;
#[cfg(test)]
mod dispatcher_tests;
#[cfg(test)]
mod dispatcher_thread_tests;
mod extract_final;
mod fan;
pub(crate) mod fanout;
#[cfg(test)]
mod forwarding_tests;
#[cfg(test)]
pub(crate) mod growing;
mod helpers;
mod iterate;
mod lookup;
mod map;
#[cfg(test)]
mod program_run_tests;
mod reading;
mod rekey_sorted;
mod reshape;
mod scalar;
mod sink_breaker;
#[cfg(test)]
mod store_breaker_tests;
mod union;

pub use aggregate::*;
pub use combinators::*;
pub use cycle_slot::*;
pub use extract_final::*;
pub use fan::*;
pub use fanout::*;
pub use helpers::*;
pub use iterate::*;
pub use lookup::*;
pub use map::*;
pub use reading::*;
pub use rekey_sorted::*;
pub use reshape::*;
pub use scalar::*;
pub(crate) use sink_breaker::{SinkBreaker, SinkOutput};
pub use union::*;

/// Static descriptor of a computation node in the tile dataflow graph.
///
/// An operator knows its output [`Tiling`] and can instantiate a live
/// [`TileProducer`] by subscribing a [`Consumer`].  Operators are
/// constructed at compile time; producers are created on demand at runtime.
pub trait TileOperator: Send + Sync {
    /// Get the extent (type) of this operator.
    fn extent(&self) -> Extent {
        self.tiling().extent()
    }

    /// Whether keys of this operator's output reach its readers by a push during a run: an
    /// iteration over an extent that reads a source, a breaker, whose output its pipeline pushes
    /// to the pipelines that read it, or an operator with such an input. An output reached by no
    /// push holds all its keys from the start, which a pairing reads as delivered
    /// (`notifications::Delivered`). A deferred input closes a recurrence and is not read.
    fn keys_arrive_by_push(&self) -> bool {
        let mut arrives = false;
        self.visit_inputs(&mut |edge| {
            if !matches!(edge.kind, EdgeKind::Value { deferred: true }) {
                arrives |= edge.target.keys_arrive_by_push();
            }
        });
        arrives
    }

    /// Per field of the record this operator builds from operands of its own, the field's name
    /// and whether its value reaches readers by a push ([`keys_arrive_by_push`]); `None` for an
    /// operator that builds no record from operands. Such a record's fields arrive
    /// independently, so a reader of the whole record waits for all of them
    /// (`notifications::whole_once_complete`).
    ///
    /// [`keys_arrive_by_push`]: Self::keys_arrive_by_push
    fn fields_arrive_by_push(&self) -> Option<Vec<(SmolStr, bool)>> {
        None
    }

    /// Return the [`Tiling`] that describes this operator's output shape.
    /// If the operator has unbound arguments, the tiling will be a curried function
    /// from inputs to the output.
    fn tiling(&self) -> &Tiling;

    /// This operator's identity, or `None` for a type that carries no
    /// `OperatorBase`.
    ///
    /// Production operators supply this through [`impl_operator_base`]. The
    /// default exists for test doubles, which need no identity: nothing folds
    /// them into a provenance table and nothing renders them in a pane.
    fn operator_id(&self) -> Option<NodeId> {
        None
    }

    /// State this operator's inputs to `visit`, in the order the graph holds
    /// them.
    ///
    /// The single statement of what an operator holds. The graph walk builds the
    /// operator pane from it, so an input stated nowhere is an edge the pane
    /// does not have and a subtree the pane may lose entirely.
    ///
    /// A visitor rather than a returned list because two inputs are reached
    /// through an `RwLock`: the read lives for the call and cannot outlive
    /// it. Required rather than defaulted so that a new operator states its
    /// inputs or fails to compile.
    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>));

    /// The concrete type's short name, e.g. `"MapResult"`.
    ///
    /// Split out of [`inspect`](Self::inspect) so a caller that wants only the
    /// name pays for the name: `inspect` recurses into upstream operators, so
    /// reading a label off it is quadratic in the depth of the graph.
    fn kind(&self) -> &'static str {
        short_type_name::<Self>()
    }

    /// Constructs one producer for `consumer` over the requested `intent_guard` region.
    /// Its [`ProducerBase`] names this operator and holds `cx`'s probe slot.
    /// An input's producer comes from the input's own `subscribe`, which attributes it
    /// to that operator.
    /// See `src/interpreter/design-operators.md`, "The producer protocol".
    fn subscribe(
        self: Arc<Self>,
        intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer>;

    /// Render this operator and what it holds as an [`InspectNode`].
    ///
    /// The default follows the value edges reported by [`visit_inputs`](Self::visit_inputs).
    /// Fan-out slots also follow their shared input once per inspection. Later visits
    /// draw a back-reference, including a recurrence leading back to the same fan-out.
    fn inspect(&self, opts: &VizOptions) -> InspectNode {
        self.inspect_in(&mut Inspection::new(opts))
    }

    /// Build this subtree using the current inspection's shared-input history.
    fn inspect_in(&self, walk: &mut Inspection<'_>) -> InspectNode {
        let mut node = InspectNode::new(self.kind()).with_tiling(self.tiling().to_string());
        if let Some(annotation) = self.inspect_annotation() {
            node = node.annotate(annotation);
        }
        let mut children = Vec::new();
        self.visit_inputs(&mut |spec| {
            if let EdgeKind::Value { .. } = spec.kind {
                children.push((spec.role.to_string(), spec.target.inspect_in(walk)));
            }
        });
        children
            .into_iter()
            .fold(node, |n, (role, child)| n.child(role, child))
    }

    /// An extra label beyond this operator's kind and tiling — a constant's
    /// value, a variant arm's tag. What it holds is not this: that is
    /// [`visit_inputs`](Self::visit_inputs).
    fn inspect_annotation(&self) -> Option<String> {
        None
    }

    /// If Some, represents an equality constraint between all or part of the domain
    /// and the result (i.e. the deepest codomain) of the output of this operator.
    /// Individual operators should override this when they are able to automatically detect this constraint.
    /// For example, [`IterateExtent`] always produces an identity function output, so it returns `Some([])`.
    /// Other operators like [`FanOut`] and [`Memo`] preserve structure, so they pass the value through from their
    /// input
    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        None
    }

    /// [`result_correlation`](Self::result_correlation) of field `field` of a result that is a
    /// record: the part of the domain that field equals. A [`Product`] pair's second field is
    /// the key it pairs, for example.
    fn field_correlation(&self, _field: &str) -> Option<Vec<TilePathStep>> {
        None
    }
}

/// Per-display-name instance counters, shared across all producer types.
///
/// Each key is the display name of a producer (e.g. `"MapApply"`, `"Memo"`),
/// and the value is the next ID to assign.  IDs start at 1.
// shared-state-ok: an ID allocator. What crosses it is a name, never a value: no
// operator reads anything another operator computed, so the producer graph still
// describes the whole dataflow.
static PRODUCER_COUNTERS: OnceLock<Mutex<HashMap<&'static str, usize>>> = OnceLock::new();

/// Capture what a newly built forwarding subscription inherits, in its own coordinates,
/// before its consumer can deliver its first release.
fn forwarding_subscription<P: TileProducer + 'static>(p: P) -> Box<dyn TileProducer> {
    #[cfg(debug_assertions)]
    p.base().authorize_release(&p.obsolete_guard());
    Box::new(p)
}

/// Subscribe `op` at its universal guard with a consumer that forwards to `shared`, the
/// consumer every input of one operator wakes
/// ([`shared_consumer`](crate::interpreter::shared_consumer)).
pub(crate) fn subscribe_forwarding(
    op: &Arc<dyn TileOperator>,
    shared: &SharedConsumer,
    cx: &mut SubscribeContext,
) -> Box<dyn TileProducer> {
    op.clone().subscribe(
        op.tiling().universal_guard(),
        forwarding_consumer(shared),
        cx,
    )
}

/// The consumer an operator passes an input: `consumer` itself where the operator's outermost keys
/// are the input's, so that the input's region reaches the operator's consumer as it is, and a
/// widening consumer where the operator re-keys or reads the input whole. The rule is the
/// operator's row of the projection table (`src/interpreter/design-operators.md`, "Projection
/// guards"): an input is kept iff the row pulls it at the projection.
pub(crate) fn consumer_keeping_keys_if(
    keeps_keys: bool,
    consumer: Box<dyn Consumer>,
) -> Box<dyn Consumer> {
    match keeps_keys {
        true => consumer,
        false => widening(consumer),
    }
}

/// [`subscribe_forwarding`] for an input whose outermost keys are the operator's: the input's
/// region reaches the operator's consumer as it is.
pub(crate) fn subscribe_forwarding_keeping_keys(
    op: &Arc<dyn TileOperator>,
    shared: &SharedConsumer,
    cx: &mut SubscribeContext,
) -> Box<dyn TileProducer> {
    op.clone().subscribe(
        op.tiling().universal_guard(),
        forwarding_consumer_keeping_keys(shared),
        cx,
    )
}

/// What a pipeline breaker's operator passes its input, and what the breaker keeps. The breaker
/// keeps the consumer it was subscribed with, shared so the breaker can push to it. The consumer
/// is shared with notification forwarders. A placed input queues work for its breaker; an
/// unplaced input forwards news to caches inside the enclosing scheduled pipeline.
pub(crate) struct BreakerInput {
    /// The consumer to subscribe the input with.
    pub(crate) consumer: Box<dyn Consumer>,
    /// The breaker's own consumer, shared, which it pushes to (`ProducerBase::breaking`).
    pub(crate) downstream: SharedConsumer,
    /// The pipeline the entry queues for (`ProducerBase::breaking`).
    pub(crate) placement: crate::interpreter::dispatcher::Placement,
}

impl BreakerInput {
    /// The input consumer of a breaker subscribed with `consumer`, whose input answers `input`,
    /// and which keeps its input's keys where `keeps_keys`.
    pub(crate) fn new(consumer: Box<dyn Consumer>, input: &Tiling, keeps_keys: bool) -> Self {
        let shared = crate::interpreter::shared_consumer(consumer);
        let (entry, placement) = crate::interpreter::dispatcher::Entry::unplaced(input.clone());
        BreakerInput {
            consumer: Box::new(entry.inline_through(if keeps_keys {
                forwarding_consumer_keeping_keys(&shared)
            } else {
                forwarding_consumer(&shared)
            })),
            downstream: shared.clone(),
            placement,
        }
    }
}

/// The concrete type's name with its module path stripped, e.g. `"MapResult"`.
///
/// Every caller wants the same name and each had its own copy:
/// [`TileOperator::kind`], [`TileProducer::name`], [`TileProducer::alloc_id`]'s
/// counter key, and the label `OperatorBase::new` records.
/// The name [`TileProducer::name`] gives a producer of type `T` with id `id`: the type's name
/// without its `Producer` suffix, then the id. A producer that names itself to a source before it
/// is built reads its name here.
pub(crate) fn producer_name<T: ?Sized>(id: usize) -> String {
    let raw = short_type_name::<T>();
    let base = raw.strip_suffix("Producer").unwrap_or(raw);
    format!("{base}#{id}")
}

pub(crate) fn short_type_name<T: ?Sized>() -> &'static str {
    let full = std::any::type_name::<T>();
    debug_assert!(
        !full.contains('<'),
        "short_type_name splits on the last `::`, which for a generic type falls \
         inside the generic argument list and returns a fragment of it: {full}"
    );
    full.rsplit_once("::").map_or(full, |(_, tail)| tail)
}

/// Common identity and tiling state shared by every [`TileOperator`].
///
/// The operator-side counterpart of [`ProducerBase`], and it exists for the same
/// reason: every operator held a `tiling` field and a trivial accessor for it.
/// Identity rides here too, because construction is the only point every
/// operator type passes through — there is no shared constructor, so a
/// [`NodeId`] taken anywhere else would be a call site's responsibility to
/// remember.
///
/// The id is drawn from the same counter as an expression node's. Conversion
/// runs after every rewrite phase and mints no expression nodes, so every
/// operator id is greater than every expression id in the same compile, and the
/// two sets are disjoint. `src/ccl/design/provenance.md` owns why that matters.
pub(crate) struct OperatorBase {
    /// Identity, minted at construction. See the type's own docs for why here.
    pub(crate) id: NodeId,
    /// Output tiling for this operator.
    pub(crate) tiling: Tiling,
}

impl OperatorBase {
    /// Mint an identity for an operator and row it against the expression the
    /// ambient conversion recording names.
    ///
    /// Construction is the minting point because it is the only place every
    /// operator type passes through: there is no shared constructor, so every
    /// operator is built at its own call site.
    ///
    /// What the operator holds is not stated here. It is read off the built
    /// operator by [`TileOperator::visit_inputs`], so the two cannot disagree.
    pub(crate) fn new(tiling: Tiling) -> Self {
        let id = NodeId::fresh();
        crate::ccl::provenance::on_mint(id);
        Self { id, tiling }
    }
}

/// Implement [`TileOperator::tiling`] and [`TileOperator::operator_id`] for a
/// concrete operator that stores its shared state in a field named `base`.
///
/// Usage: place `impl_operator_base!();` inside the `impl TileOperator for Foo`
/// block in place of the boilerplate accessors.
macro_rules! impl_operator_base {
    () => {
        fn tiling(&self) -> &Tiling {
            &self.base.tiling
        }
        fn operator_id(&self) -> Option<$crate::ccl::provenance::NodeId> {
            Some(self.base.id)
        }
    };
}
// Re-exported within the crate so the cluster submodules can pull it in with
// `use super::impl_operator_base;`, avoiding a `#[macro_export]` that would leak
// it to the crate root.
pub(crate) use impl_operator_base;

/// The regions an input has notified since they were last taken.
///
/// `subscribe` installs [`Self::consumer`] on the input before the producer exists;
/// `Arc<RwLock<_>>` connects the two and carries no tile values.
#[derive(Clone)]
pub struct Arrivals(
    // shared-state-ok: see the type doc.
    Arc<RwLock<Projection>>,
);

impl Arrivals {
    /// No region arrived yet.
    pub(crate) fn new() -> Self {
        Self(Arc::new(RwLock::new(Projection::Nothing)))
    }

    /// The union of the regions that arrived since the last call, which resets it.
    pub fn take(&self) -> Projection {
        std::mem::replace(
            &mut *self.0.write().unwrap_or_else(PoisonError::into_inner),
            Projection::Nothing,
        )
    }

    /// Whether a region has arrived since the last [`take`](Self::take), which it leaves
    /// recorded.
    pub fn pending(&self) -> bool {
        *self.0.read().unwrap_or_else(PoisonError::into_inner) != Projection::Nothing
    }

    /// Record that `arrived` has arrived.
    pub(crate) fn record(&self, arrived: &Projection) {
        let mut held = self.0.write().unwrap_or_else(PoisonError::into_inner);
        *held = held.union(arrived);
    }

    /// An input consumer that records the region before forwarding it downstream.
    pub fn consumer(&self, downstream: Box<dyn Consumer>) -> Box<dyn Consumer> {
        Box::new(RecordingConsumer {
            arrivals: self.clone(),
            downstream,
        })
    }
}

/// What [`Arrivals::consumer`] returns: records the region, then forwards it unchanged.
struct RecordingConsumer {
    arrivals: Arrivals,
    downstream: Box<dyn Consumer>,
}

impl Consumer for RecordingConsumer {
    /// Delivered notifications record the region; planning probes leave it unchanged.
    fn notify(
        &self,
        region: &Projection,
        landing: &mut crate::interpreter::dispatcher::Landing<'_>,
    ) {
        if landing.is_delivery() {
            self.arrivals.record(region);
        }
        self.downstream.notify(region, landing);
    }
}

/// One collection level of a tile, keyed in [`completion_view`]'s map by the record fields
/// walked through to reach it and its collection depth. `complete` is the
/// region of paths reaching this level the tile calls complete — its own statement, and
/// the one above read a level further in, since a complete key is complete beneath.
struct CompletionNode {
    complete: Predicate,
}

/// One key or value of a tile, at the path that reaches it, so two outputs compare entry by
/// entry. `complete` says whether the tile calls that path complete.
struct Entry {
    value: EntryValue,
    complete: bool,
}

/// What sits at an entry's path: a key, a value, or what a store or an aggregation answers
/// for one row. Compared by equality rather than by its `Debug` rendering, which prints a
/// record's fields in hash order and so differs between equal values.
#[derive(Debug, PartialEq)]
enum EntryValue {
    Key,
    Tag(crate::ccl::FieldKey),
    Value(Option<Value>),
    Frontier(Option<crate::interpreter::Position>),
    Row(Tile),
}

/// One step of a [`completion_view`] label: into a record field (a store's part is one), or
/// into the arm of a union under its tag.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum LabelStep {
    Field(SmolStr),
    Arm(crate::ccl::FieldKey),
}

type NodeKey = (Vec<LabelStep>, usize);
type EntryKey = (Vec<LabelStep>, Vec<Value>);

/// Flatten `tile` into its collection levels and the entries it holds.
fn completion_view(tile: &Tile) -> (HashMap<NodeKey, CompletionNode>, HashMap<EntryKey, Entry>) {
    fn walk(
        tile: &Tile,
        label: &[LabelStep],
        level: usize,
        rows: &[Option<Vec<Value>>],
        above: &Predicate,
        nodes: &mut HashMap<NodeKey, CompletionNode>,
        entries: &mut HashMap<EntryKey, Entry>,
    ) {
        match tile {
            Tile::DataFunction {
                row_starts,
                domain,
                codomain,
                deleted,
                ..
            } => {
                // The rule `Tile::completion_at` states.
                let complete = match level {
                    0 => tile.level_statement(),
                    _ => above.descend(1).union(&tile.level_statement()),
                };
                let starts = row_starts;
                let mut keys: Vec<Option<Vec<Value>>> = vec![None; domain.len()];
                for (row, path) in rows.iter().enumerate() {
                    let from = starts.get(row).copied().unwrap_or(domain.len());
                    let to = starts.get(row + 1).copied().unwrap_or(domain.len());
                    let Some(path) = path else { continue };
                    for (key, slot) in keys.iter_mut().enumerate().take(to).skip(from) {
                        if deleted.contains(key) {
                            continue;
                        }
                        let mut at = path.clone();
                        at.push(domain.index_at(key));
                        entries.insert(
                            (label.to_vec(), at.clone()),
                            Entry {
                                value: EntryValue::Key,
                                complete: complete.contains_path(&at),
                            },
                        );
                        *slot = Some(at);
                    }
                }
                walk(codomain, label, level + 1, &keys, &complete, nodes, entries);
                nodes.insert((label.to_vec(), level), CompletionNode { complete });
            }
            Tile::Record { fields, absent } => {
                for (name, field) in fields {
                    let mut label = label.to_vec();
                    label.push(LabelStep::Field(name.clone()));
                    if let Some(missing) = absent.get(name) {
                        let present: Vec<_> = rows
                            .iter()
                            .enumerate()
                            .filter(|(r, _)| !missing.contains(*r))
                            .map(|(_, path)| path.clone())
                            .collect();
                        walk(field, &label, level, &present, above, nodes, entries);
                    } else {
                        walk(field, &label, level, rows, above, nodes, entries);
                    }
                }
            }
            // A row's tag is an entry of its own, so a row that changes tags is caught, and each
            // arm is walked over the rows carrying it, as a record's fields are over the
            // record's.
            Tile::Union(arms) => {
                for (tag, arm) in arms.iter() {
                    let arm_rows: Vec<Option<Vec<Value>>> = arm
                        .rows
                        .iter()
                        .map(|&row| rows.get(row).cloned().flatten())
                        .collect();
                    for path in arm_rows.iter().flatten() {
                        entries.insert(
                            (label.to_vec(), path.clone()),
                            Entry {
                                value: EntryValue::Tag(tag.clone()),
                                complete: match level {
                                    0 => true,
                                    _ => above.contains_path(path),
                                },
                            },
                        );
                    }
                    let mut label = label.to_vec();
                    label.push(LabelStep::Arm(tag.clone()));
                    walk(&arm.tile, &label, level, &arm_rows, above, nodes, entries);
                }
            }
            column @ Tile::Scalar(_) => {
                for (row, path) in rows.iter().enumerate() {
                    let Some(path) = path else { continue };
                    if row >= column.len() {
                        continue;
                    }
                    entries.insert(
                        (label.to_vec(), path.clone()),
                        Entry {
                            value: EntryValue::Value(Some(column.index_at(row))),
                            // A value at the root is the whole answer once it has arrived:
                            // a scalar holds no more than one.
                            complete: match level {
                                0 => true,
                                _ => above.contains_path(path),
                            },
                        },
                    );
                }
            }
            // A store's row is what it answers: its frontier, each key's seed, and each
            // key's value at every position it has decided. Its changelog is only how it
            // answers — reclaiming a released prefix keeps every carry source a live
            // position folds to, so the answers outside what was released do not move.
            Tile::Store {
                state,
                decided,
                frontier,
                ..
            } => {
                use crate::interpreter::commit_operator::{
                    store_decided_positions, store_frontier, store_seed_value, store_value_at,
                };
                use crate::interpreter::operator_conversion::store_key;
                let part = |name: &str| {
                    let mut l = label.to_vec();
                    l.push(LabelStep::Field(SmolStr::new(name)));
                    l
                };
                for (row, path) in rows.iter().enumerate() {
                    let Some(path) = path else { continue };
                    let one = tile.select_rows(&[row]);
                    // A store's seed is fixed for its whole life and a decided position's
                    // value never changes, so both are final wherever the store stands; its
                    // frontier only moves forward, which `completeness_violation`
                    // checks on its own.
                    let complete = true;
                    let entry = |value: EntryValue| Entry { value, complete };
                    entries.insert(
                        (part("frontier"), path.clone()),
                        Entry {
                            value: EntryValue::Frontier(store_frontier(&one)),
                            complete: false,
                        },
                    );
                    let Tile::Store {
                        decided: row_decided,
                        ..
                    } = &one
                    else {
                        unreachable!("a store's rows are stores")
                    };
                    let positions = store_decided_positions(row_decided, 0);
                    let names: Vec<SmolStr> = one.store_keys().cloned().collect();
                    for name in names {
                        let key = store_key(&crate::ccl::Label::from_runtime_key(&name));
                        // A store waiting for its seed has none yet; once it has one it
                        // keeps it.
                        let seed = store_seed_value(&one, &key);
                        entries.insert(
                            (part(&format!("seed.{name}")), path.clone()),
                            Entry {
                                complete: seed.is_some(),
                                value: EntryValue::Value(seed),
                            },
                        );
                        for position in &positions {
                            let mut at = path.clone();
                            at.push(position.value().clone());
                            entries.insert(
                                (part(&name), at),
                                entry(EntryValue::Value(store_value_at(&one, position, &key))),
                            );
                        }
                    }
                }
                // Each part of a store is also a collection over the store's rows, with a
                // statement of its own, and that statement is held to the contract like any
                // other collection's. A release of the store names its positions, which are
                // each part's keys, so a reclaimed prefix leaves every part as released.
                let Tile::Record { fields: logs, .. } = &**state else {
                    unreachable!("a store's state is a record of per-key changelogs")
                };
                for (name, log) in logs {
                    let label = part(&format!("#changelog.{name}"));
                    walk(log, &label, level, rows, above, nodes, entries);
                }
                walk(
                    decided,
                    &part("#decided"),
                    level,
                    rows,
                    above,
                    nodes,
                    entries,
                );
                walk(
                    frontier,
                    &part("#frontier"),
                    level,
                    rows,
                    above,
                    nodes,
                    entries,
                );
            }
            // An aggregation is one accumulator per row, compared row by row. Beneath no
            // level nothing is complete, and a row it has not reached holds nothing yet.
            other if level > 0 => {
                for (row, path) in rows.iter().enumerate().take(other.rows()) {
                    let Some(path) = path else { continue };
                    entries.insert(
                        (label.to_vec(), path.clone()),
                        Entry {
                            value: EntryValue::Row(other.select_rows(&[row])),
                            complete: above.contains_path(path),
                        },
                    );
                }
            }
            _ => {}
        }
    }
    let (mut nodes, mut entries) = (HashMap::new(), HashMap::new());
    walk(
        tile,
        &[],
        0,
        &[Some(Vec::new())],
        &Predicate::False,
        &mut nodes,
        &mut entries,
    );
    (nodes, entries)
}

/// Whether `guard` releases the root value under record fields `label` whole.
fn released_whole(guard: &TileGuard, label: &[LabelStep]) -> bool {
    match guard {
        g if g.is_universal() => true,
        TileGuard::Or(arms) => arms.iter().any(|arm| released_whole(arm, label)),
        TileGuard::Record(fields) => label
            .split_first()
            .and_then(|(step, rest)| record_field(fields, step).map(|g| released_whole(g, rest)))
            .unwrap_or(false),
        TileGuard::Union(arms) => label
            .split_first()
            .and_then(|(arm, rest)| union_arm(arms, arm).map(|g| released_whole(g, rest)))
            .unwrap_or(false),
        _ => false,
    }
}

/// The guard of the union arm a [`completion_view`] label step names.
fn union_arm<'g>(
    arms: &'g crate::ccl::TagMap<TileGuard>,
    step: &LabelStep,
) -> Option<&'g TileGuard> {
    match step {
        LabelStep::Arm(tag) => arms.get(tag),
        LabelStep::Field(_) => None,
    }
}

/// The guard of the record field a [`completion_view`] label step names.
fn record_field<'g>(
    fields: &'g HashMap<SmolStr, TileGuard>,
    step: &LabelStep,
) -> Option<&'g TileGuard> {
    match step {
        LabelStep::Field(field) => fields.get(field),
        LabelStep::Arm(_) => None,
    }
}

/// The paths reaching collection level `level` under record fields `label` that `guard`
/// releases: a domain guard `d` codomain steps in names keys of level `d` and everything
/// beneath them.
fn released_at(guard: &TileGuard, label: &[LabelStep], level: usize) -> Predicate {
    fn walk(guard: &TileGuard, label: &[LabelStep], depth: usize, level: usize) -> Predicate {
        match guard {
            TileGuard::Or(arms) => arms
                .iter()
                .map(|arm| walk(arm, label, depth, level))
                .collect::<Predicate>(),
            TileGuard::Record(fields) => match label.split_first() {
                Some((step, rest)) => record_field(fields, step)
                    .map_or(Predicate::False, |g| walk(g, rest, depth, level)),
                None => Predicate::False,
            },
            TileGuard::Union(arms) => match label.split_first() {
                Some((arm, rest)) => {
                    union_arm(arms, arm).map_or(Predicate::False, |g| walk(g, rest, depth, level))
                }
                None => Predicate::False,
            },
            TileGuard::Function(FunctionGuard::Codomain(inner)) if depth < level => {
                walk(inner, label, depth + 1, level)
            }
            // The values of the level itself: a record field's cell, named at the rows its
            // leaf admits.
            TileGuard::Function(FunctionGuard::Codomain(inner)) if depth == level => {
                released_cells_at(inner, label)
            }
            TileGuard::Function(FunctionGuard::Domain(pred)) if depth <= level => {
                pred.descend(level - depth)
            }
            _ => Predicate::False,
        }
    }
    walk(guard, label, 0, level)
}

/// The paths whose value under record fields `label` `guard` names: a keyless leaf's rows.
fn released_cells_at(guard: &TileGuard, label: &[LabelStep]) -> Predicate {
    match guard {
        TileGuard::Or(arms) => arms
            .iter()
            .map(|arm| released_cells_at(arm, label))
            .collect::<Predicate>(),
        TileGuard::Record(fields) => match label.split_first() {
            Some((step, rest)) => {
                record_field(fields, step).map_or(Predicate::False, |g| released_cells_at(g, rest))
            }
            None => Predicate::False,
        },
        TileGuard::Union(arms) => match label.split_first() {
            Some((arm, rest)) => {
                union_arm(arms, arm).map_or(Predicate::False, |g| released_cells_at(g, rest))
            }
            None => Predicate::False,
        },
        TileGuard::Scalar(pred) | TileGuard::Aggregation(pred) if label.is_empty() => {
            TileGuard::leaf_rows(pred).clone()
        }
        TileGuard::Function(FunctionGuard::Domain(_)) if !label.is_empty() => {
            guard.field_rows().cloned().unwrap_or(Predicate::False)
        }
        _ => Predicate::False,
    }
}

/// How `result` changes something `last` called complete, apart from removing what
/// `released` has released since: the two rules of `src/interpreter/design-operators.md`,
/// "The completeness contract". `None` where it changes nothing. A key at a path `last` recorded
/// absent breaks it too, released or not: the record holds in every region, and an answer that
/// leaves the record out withdraws nothing.
///
/// A statement covers every path at its level, including paths under rows that have not
/// arrived, so the second rule applies to them too: a key appearing under a row called
/// complete before it arrived breaks it.
// Called only by the pull-history check of a debug build, and by tests.
#[cfg_attr(not(debug_assertions), allow(dead_code))]
fn completeness_violation(
    name: &str,
    last: &Tile,
    result: &Tile,
    released: &TileGuard,
) -> Option<String> {
    let (last_nodes, last_entries) = completion_view(last);
    let (result_nodes, result_entries) = completion_view(result);
    for ((label, level), node) in &last_nodes {
        let released_here = released_at(released, label, *level);
        let promised = node.complete.minus(&released_here);
        let kept = result_nodes
            .get(&(label.clone(), *level))
            .map_or(Predicate::False, |n| n.complete.clone());
        if !kept.subsumes(&promised) {
            return Some(format!(
                "{name} withdrew completion at level {level} of {label:?}: it called \
                 {promised:?} complete, and now calls only {kept:?} complete"
            ));
        }
    }
    // A root value is released by a release naming it whole, through the record fields that
    // reach it; a path beneath the root by one naming it.
    let is_released = |label: &Vec<LabelStep>, path: &[Value], value: &EntryValue| {
        if !path.is_empty() {
            return released_at(released, label, path.len() - 1).contains_path(path);
        }
        // A bare union's tag belongs to its active arm. It may disappear
        // once that entire payload is released, even if other arms stay open.
        if let EntryValue::Tag(tag) = value {
            let mut arm = label.clone();
            arm.push(LabelStep::Arm(tag.clone()));
            return released_whole(released, &arm);
        }
        released_whole(released, label)
    };
    // A release lets a region leave the output, and nothing more: what a producer still
    // holds beneath a complete path, or adds beneath one, is checked whether or not a
    // consumer has since released it. Exempting those would hide exactly the broken
    // promise a consumer releases on.
    for ((label, path), entry) in &last_entries {
        if !entry.complete {
            continue;
        }
        match result_entries.get(&(label.clone(), path.clone())) {
            Some(now) if now.value == entry.value => {}
            None if is_released(label, path, &entry.value) => {}
            now => {
                return Some(format!(
                    "{name} changed {label:?} at {path:?}, which it had called complete: {:?} \
                     then {:?}, in {last:?} then {result:?}, having released {released:?}",
                    entry.value,
                    now.map(|n| &n.value)
                ));
            }
        }
    }
    // A store's frontier only moves forward: a position it has decided stays decided.
    for (key, entry) in &last_entries {
        let (
            EntryValue::Frontier(Some(then)),
            Some(Entry {
                value: EntryValue::Frontier(now),
                ..
            }),
        ) = (&entry.value, result_entries.get(key))
        else {
            continue;
        };
        if !now.as_ref().is_some_and(|now| now >= then) {
            return Some(format!(
                "{name} moved the frontier of {:?} at {:?} back: {then:?} then {now:?}",
                key.0, key.1
            ));
        }
    }
    for (label, path) in result_entries.keys() {
        if last_entries.contains_key(&(label.clone(), path.clone())) || path.is_empty() {
            continue;
        }
        if collection_of(&last_nodes, label, path).is_some_and(|n| n.complete.contains_path(path)) {
            return Some(format!(
                "{name} added {label:?} at {path:?}, beneath a path it had called complete: \
                 {last:?} then {result:?}"
            ));
        }
    }
    None
}

/// Overlapping reads can observe different amounts of progress. Final facts common
/// to their answers must agree, in either completion order.
// Called only by the pull-history check of a debug build, and by tests.
#[cfg_attr(not(debug_assertions), allow(dead_code))]
fn overlapping_violation(
    name: &str,
    (a, a_released): (&Tile, &TileGuard),
    (b, b_released): (&Tile, &TileGuard),
) -> Option<String> {
    let (a_nodes, a_entries) = completion_view(a);
    let (b_nodes, b_entries) = completion_view(b);
    for (key, first) in &a_entries {
        if let Some(other) = b_entries.get(key)
            && first.complete
            && other.complete
            && first.value != other.value
        {
            return Some(format!(
                "{name} returned incompatible completed values at {:?} {:?}: {:?} and {:?}",
                key.0, key.1, first.value, other.value
            ));
        }
    }
    // Both answers have already been cut to the intersection of their requests.
    // An omitted key can have been released by the time that answer was read.
    // The other answer may have captured the key before that release.
    for (nodes, held, released, other) in [
        (&a_nodes, &a_entries, a_released, &b_entries),
        (&b_nodes, &b_entries, b_released, &a_entries),
    ] {
        for key @ (label, path) in other.keys() {
            if path.is_empty() || held.contains_key(key) {
                continue;
            }
            if let Some(node) = collection_of(nodes, label, path)
                && node.complete.contains_path(path)
                && !released_at(released, label, path.len() - 1).contains_path(path)
            {
                return Some(format!(
                    "{name} returned both absence and a held value at {label:?} {path:?}"
                ));
            }
        }
    }
    None
}

/// The collection level of `nodes` an entry at `label` and the non-empty `path` sits in: a key's
/// own label, or for a value in a record's field, the label that record's collection was reached
/// by. A key and the scalar value at its path are one entry.
fn collection_of<'a>(
    nodes: &'a HashMap<NodeKey, CompletionNode>,
    label: &[LabelStep],
    path: &[Value],
) -> Option<&'a CompletionNode> {
    let level = path.len() - 1;
    (0..=label.len())
        .rev()
        .find_map(|n| nodes.get(&(label[..n].to_vec(), level)))
}

/// One observation that has yet to be superseded across its requested region.
#[cfg(debug_assertions)]
pub(crate) struct RecordedAnswer {
    sequence: u64,
    released: TileGuard,
    region: Projection,
    pub(crate) tile: Tile,
}

/// Identity, output shape, release state and notification/probe handles for a producer.
pub struct ProducerBase {
    /// Instance-unique ID, allocated by [`TileProducer::alloc_id`].
    pub id: usize,
    /// The operator that built this producer. `None` for an unprobed forwarding reader
    /// or a protocol test double built with `ProducerBase::unowned`.
    pub node_id: Option<NodeId>,
    /// The probe slot of the subscribe context this producer was subscribed under,
    /// written on every [`TileProducer::get`] while it holds a table.
    pub(crate) probes: ProbeSlot,
    /// Output tiling for this producer.
    pub tiling: Tiling,
    /// Obsolete region of the tiling
    // shared-state-ok: this producer's own release state, which `release` changes through `&self`
    // on any worker thread; no other operator holds it.
    local_release: OnceLock<Box<RwLock<TileGuard>>>,
    #[cfg(debug_assertions)]
    // shared-state-ok: output-boundary authorization for this subscription's debug release check.
    authorized_release: RwLock<TileGuard>,
    #[cfg(test)]
    pub(crate) reads: Arc<std::sync::atomic::AtomicU64>,
    /// Completed facts remain binding until an ordered answer covers them or a release
    /// discharges them. Concurrent observations have no order. Only a debug build checks a pull
    /// against them.
    #[cfg(debug_assertions)]
    // shared-state-ok: this producer's debug record of its last output, which `get` changes
    // through `&self` on any worker thread; no other operator holds it.
    pub(crate) last_output: RwLock<Vec<RecordedAnswer>>,
    /// Sequence number of the last recorded answer. A pull samples this before it reads
    /// to distinguish earlier observations from answers recorded while it was running.
    // shared-state-ok: part of this producer's debug record of its last output; no other operator
    // holds it.
    #[cfg(debug_assertions)]
    pub(crate) answers_recorded: std::sync::atomic::AtomicU64,
    /// For a pipeline breaker, the consumer its pushes climb (`dispatcher::Pushes`), which is
    /// its reader's chain; for a range (`IterateExtent`), the consumer a planner pushes its region
    /// through once. `None` for every other producer.
    pub(crate) downstream: Option<SharedConsumer>,
    /// For a pipeline breaker, the pipeline the [`Entry`](crate::interpreter::dispatcher::Entry)
    /// at its input queues for, which a planner sets. `None` for every other producer.
    pub(crate) placement: Option<crate::interpreter::dispatcher::Placement>,
    /// In a durable run, the gate that holds what this producer's consumer releases until a
    /// checkpoint covering it is durable
    /// ([`ReleaseGate`](crate::interpreter::durability::ReleaseGate)), set once at the run's
    /// start. Unset outside a durable run, on a producer no breaker or sink reads directly, and on
    /// an input of a breaker whose releases acknowledge (`BreakingProducer::releases_acknowledge`).
    // shared-state-ok: the gate is the durable run's record of this producer's pending release,
    // which its consumer's release and the commit thread's pass reach; no operator reads it.
    pub(crate) release_gate: OnceLock<Arc<crate::interpreter::durability::ReleaseGate>>,
    /// In a durable run, this breaker's or root's link to the run, which each operation on it ends
    /// through ([`Capture`](crate::interpreter::durability::Capture)), set once at the run's start.
    /// Unset outside a durable run and on a producer that is neither a breaker nor a root.
    // shared-state-ok: the durable run's record of what this producer's latest checkpoint holds;
    // no operator reads it.
    pub(crate) capture: OnceLock<Arc<crate::interpreter::durability::Capture>>,
    /// In a durable run restored from checkpoints, the region of this breaker's output that its
    /// record holds complete and its readers had not released when recovery ended, until a round,
    /// an attempt or the plan's start delivers it to the readers that lack it
    /// (`docs/durability.md`, "Redelivery after a restore").
    /// `None` outside a restored run, on a breaker with no record, and once delivered.
    // shared-state-ok: the durable run's record of what this breaker owes its readers, which
    // recovery sets once and a round or an attempt takes once; what crosses it is a guard of the
    // breaker's output, never a tile.
    owed: Mutex<Option<TileGuard>>,
}

impl ProducerBase {
    /// Record `region`, a region of this breaker's output, as owed to its readers: recovery's
    /// seeding of a breaker restored from its record (`docs/durability.md`, "Redelivery after a
    /// restore"). An empty region owes nothing.
    pub(crate) fn owe(&self, region: TileGuard) {
        let mut owed = self.owed.lock().unwrap_or_else(PoisonError::into_inner);
        debug_assert!(
            owed.is_none(),
            "recovery seeds a breaker's owed region once"
        );
        *owed = (!region.is_empty()).then_some(region);
    }

    /// What this breaker owes its readers, left in place.
    #[cfg(test)]
    pub(crate) fn owed(&self) -> Option<TileGuard> {
        self.owed
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    /// Take what this breaker owes its readers, leaving it owing nothing.
    pub(crate) fn take_owed(&self) -> Option<TileGuard> {
        self.owed
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take()
    }

    /// Only a subscriber that owns releases allocates their guard and lock.
    fn release_record(&self) -> &RwLock<TileGuard> {
        debug_assert!(
            self.release_gate.get().is_none(),
            "a gated holder's reclaimed region is its gate's passed-on release, not a record of its \
             own"
        );
        self.local_release
            .get_or_init(|| Box::new(RwLock::new(self.tiling.empty_guard())))
    }

    fn recorded_release(&self) -> TileGuard {
        self.applied_release()
            .unwrap_or_else(|| self.tiling.empty_guard())
    }

    /// The region this producer has reclaimed of what its consumer released, `None` where it
    /// records none. A producer with a release gate has reclaimed what the gate has passed on
    /// ([`ReleaseGate::forwarded`](crate::interpreter::durability::ReleaseGate::forwarded)),
    /// which the gate records alone. Any other producer records its own in `local_release`.
    fn applied_release(&self) -> Option<TileGuard> {
        match self.release_gate.get() {
            Some(gate) => Some(gate.forwarded()),
            None => self
                .local_release
                .get()
                .map(|guard| guard.read().unwrap_or_else(PoisonError::into_inner).clone()),
        }
    }

    /// Recomputed values can still contain parts that only this operator released.
    fn remove_locally_released(&self, tile: &mut Tile) {
        if let Some(released) = self.applied_release() {
            tile.remove_guarded(released);
        }
    }

    #[cfg(debug_assertions)]
    fn authorize_release(&self, guard: &TileGuard) {
        if guard.is_empty() {
            return;
        }
        let mut allowed = self
            .authorized_release
            .write()
            .unwrap_or_else(PoisonError::into_inner);
        *allowed = allowed.union(guard).closed_over(&self.tiling);
    }

    pub(crate) fn inherit_release(&mut self, seed: TileGuard) {
        if !seed.is_empty() {
            #[cfg(debug_assertions)]
            self.authorize_release(&seed);
            self.local_release = OnceLock::from(Box::new(RwLock::new(seed)));
        }
    }

    /// Initialize a producer for `owner`'s operator.
    pub(crate) fn new(
        id: usize,
        tiling: &Tiling,
        owner: Arc<dyn TileOperator>,
        cx: &SubscribeContext,
    ) -> Self {
        Self {
            id,
            node_id: owner.operator_id(),
            probes: cx.probes().clone(),
            tiling: tiling.clone(),
            local_release: OnceLock::new(),
            #[cfg(debug_assertions)]
            authorized_release: RwLock::new(tiling.empty_guard()),

            #[cfg(test)]
            reads: Arc::new(std::sync::atomic::AtomicU64::new(0)),
            #[cfg(debug_assertions)]
            last_output: RwLock::new(Vec::new()),
            #[cfg(debug_assertions)]
            answers_recorded: std::sync::atomic::AtomicU64::new(0),
            downstream: None,
            placement: None,
            release_gate: OnceLock::new(),
            capture: OnceLock::new(),
            owed: Mutex::new(None),
        }
    }

    /// This producer is a pipeline breaker: it pushes to `downstream`, the consumer it was
    /// subscribed with, and the entry at its input queues for the pipeline `placement` names.
    pub(crate) fn breaking(
        mut self,
        downstream: SharedConsumer,
        placement: crate::interpreter::dispatcher::Placement,
    ) -> Self {
        self.downstream = Some(downstream);
        self.placement = Some(placement);
        self
    }

    /// This producer has no input, and a planner pushes its region through `consumer`, the one it
    /// was subscribed with.
    pub(crate) fn leaf(mut self, consumer: SharedConsumer) -> Self {
        self.downstream = Some(consumer);
        self
    }

    /// Push this breaker's work to `consumer`, the head of its reader's chain.
    #[cfg(test)]
    pub(crate) fn pushing_to(&mut self, consumer: SharedConsumer) {
        self.downstream = Some(consumer);
    }

    /// A producer with no operator or probe of its own: a protocol test double or a
    /// forwarding reader whose underlying breaker owns the probe.
    pub(crate) fn unowned(id: usize, tiling: &Tiling) -> Self {
        Self {
            id,
            node_id: None,
            probes: ProbeSlot::default(),
            tiling: tiling.clone(),
            local_release: OnceLock::new(),
            #[cfg(debug_assertions)]
            authorized_release: RwLock::new(tiling.empty_guard()),

            #[cfg(test)]
            reads: Arc::new(std::sync::atomic::AtomicU64::new(0)),
            #[cfg(debug_assertions)]
            last_output: RwLock::new(Vec::new()),
            #[cfg(debug_assertions)]
            answers_recorded: std::sync::atomic::AtomicU64::new(0),
            downstream: None,
            placement: Some(crate::interpreter::dispatcher::Placement::default()),
            release_gate: OnceLock::new(),
            capture: OnceLock::new(),
            owed: Mutex::new(None),
        }
    }
}

/// Detach this producer's probe when it goes.
///
/// `LiveProgram::reload`'s teardown drops a replaced version's producers, so
/// their probes go with them, and the probe table never has to decide which
/// entries are still live. An operator the reload kept is not rebuilt, so its
/// producer is not dropped and its probe's readings continue across the swap.
impl Drop for ProducerBase {
    fn drop(&mut self) {
        self.probes.detach(self.node_id, self.id);
    }
}

/// Implement [`TileProducer::base`] and [`TileProducer::base_mut`] for a concrete
/// producer struct that stores its shared state in a field named `base: ProducerBase`.
///
/// Usage: place `impl_producer_base!();` inside the `impl TileProducer for Foo` block
/// in place of the two boilerplate accessor methods.
macro_rules! impl_producer_base {
    () => {
        fn base(&self) -> &ProducerBase {
            &self.base
        }
        fn base_mut(&mut self) -> &mut ProducerBase {
            &mut self.base
        }
    };
}
// Re-export the macro within the crate so the cluster submodules can pull it in
// with `use super::impl_producer_base;` — avoiding a `#[macro_export]` that would
// leak it to the crate root.
pub(crate) use impl_producer_base;

/// The debug build's checks on the pulls in progress on this thread: that a producer pulls each
/// input no deeper than its `input_level` declares (`check_input_level`), and that a producer
/// answering from the state `consume_impl` built pulls nothing
/// (`check_not_answering_from_state`).
#[cfg(debug_assertions)]
mod pull_levels {
    use super::{CurryLevel, TileGuard, TileProducer};

    // The pulls in progress on this thread, innermost last, which `check_input_level` and
    // `check_not_answering_from_state` hold each pull against.
    //
    // shared-state-ok: a debug build's record of the pulls on this thread's stack. What crosses it
    // is the level a producer declares for each input and whether the producer answers from state,
    // never a value passed between operators.
    thread_local! {
        // shared-state-ok: the record cell itself, for the reason on the macro above.
        pub(super) static PULLS: std::cell::RefCell<Vec<Pull>> = const { std::cell::RefCell::new(Vec::new()) };
    }

    /// One pull in progress. `levels` is `None` for a pull at no keys, which declares no input
    /// level. `answering` names the producer when it answers from the state `consume_impl` built
    /// ([`TileProducer::answers_from_state`]).
    pub(super) struct Pull {
        levels: Option<PullFrame>,
        answering: Option<String>,
    }

    /// A producer's pull at the keys of a level, with the level it declares for each of its inputs
    /// ([`TileProducer::input_level`]), keyed by the input's address ([`address_of`]). Entering one
    /// records it for the inputs' pulls; dropping it, on return or unwind, removes it.
    pub(super) struct PullFrame {
        producer: String,
        level: CurryLevel,
        inputs: Vec<(usize, String, Option<CurryLevel>)>,
    }

    impl PullFrame {
        pub(super) fn enter(
            producer: &(impl TileProducer + ?Sized),
            guard: &TileGuard,
        ) -> PullScope {
            let levels = match pulled_level(guard) {
                Some(Some(level)) => {
                    let mut inputs = Vec::new();
                    producer.visit_input_producers(&mut |role, input| {
                        inputs.push((address_of(input), role.to_owned(), None));
                    });
                    for (_, role, declared) in &mut inputs {
                        *declared = producer.input_level(role, level);
                    }
                    Some(PullFrame {
                        producer: producer.name(),
                        level,
                        inputs,
                    })
                }
                _ => None,
            };
            let answering = producer.answers_from_state().then(|| producer.name());
            PULLS.with_borrow_mut(|pulls| pulls.push(Pull { levels, answering }));
            PullScope
        }
    }

    /// The pull a [`PullFrame`] records, for as long as it runs.
    pub(super) struct PullScope;

    impl Drop for PullScope {
        fn drop(&mut self) {
            PULLS.with_borrow_mut(|pulls| pulls.pop());
        }
    }

    /// The address a producer is reached at, which its own `get` and its consumer's
    /// `visit_input_producers` agree on.
    pub(super) fn address_of(producer: &(impl TileProducer + ?Sized)) -> usize {
        std::ptr::from_ref(producer).cast::<()>() as usize
    }

    /// The level a pull at `guard` reaches keys at: `Some(level)` for the keys of `level`, and
    /// `Some(None)` for the whole tile. `None` for a pull of nothing, or a guard that names no
    /// projection, which leaves no level to hold a declaration to.
    fn pulled_level(guard: &TileGuard) -> Option<Option<CurryLevel>> {
        use crate::interpreter::Projection;
        match Projection::of(guard) {
            Ok(Projection::Keys { level, .. } | Projection::Within { level, .. }) => {
                Some(Some(level))
            }
            Ok(or @ Projection::Or(_)) => Some(or.level()),
            // A record of values has no level of keys, so a pull of part of its fields is held to
            // the declaration of a whole read.
            Ok(Projection::Everything | Projection::Fields { .. } | Projection::Arms(_)) => {
                Some(None)
            }
            Ok(Projection::Nothing) | Err(_) => None,
        }
    }

    /// Panic where the producer at `at` is pulled at `guard` by the producer the innermost pull
    /// records, beneath the level that producer's `input_level` declares for it, or at any keys
    /// where it declares a whole read. `name` names the producer at `at`, and is formatted only for
    /// the panic.
    ///
    /// Any level is answerable: a pull at keys of a level the producer does not restate reads the
    /// nearest level it restates and cuts the answer to the keys asked for (`TileProducer::get`).
    /// That widening happens before this check, so the check sees the widened pull. It holds a
    /// consumer to its `input_level` declaration for every pull at a level the producer restates.
    /// A pull may stop above the declaration: `Uncurry` pulls pairs named by their first component
    /// alone at the input level of that component, the level it pairs at.
    pub(super) fn check_input_level(at: usize, name: impl Fn() -> String, guard: &TileGuard) {
        let Some(pulled) = pulled_level(guard) else {
            return;
        };
        let violation = PULLS.with_borrow(|pulls| {
            let Some(Pull {
                levels: Some(frame),
                ..
            }) = pulls.last()
            else {
                return None;
            };
            let (_, role, declared) = frame.inputs.iter().find(|(input, ..)| *input == at)?;
            let beneath = match (declared, pulled) {
                (_, None) => false,
                (None, Some(_)) => true,
                (Some(declared), Some(pulled)) => pulled > *declared,
            };
            beneath.then(|| {
                let shown = |at: Option<CurryLevel>| match at {
                    Some(at) => format!("the keys of {at}"),
                    None => "a whole read".to_owned(),
                };
                format!(
                    "{} pulled at the keys of {} pulls its input `{role}` ({}) at {}, beneath what \
                     its `input_level` declares, {}",
                    frame.producer,
                    frame.level,
                    name(),
                    shown(pulled),
                    shown(*declared),
                )
            })
        });
        if let Some(violation) = violation {
            panic!("{violation}");
        }
    }

    /// Panic if a pull at `guard` starts while the innermost pull in progress is one of a producer
    /// that answers from the state `consume_impl` built ([`TileProducer::answers_from_state`]),
    /// which pulls nothing. `name` names the pulled producer, and is formatted only for the panic.
    pub(super) fn check_not_answering_from_state(name: impl Fn() -> String, guard: &TileGuard) {
        let answering =
            PULLS.with_borrow(|pulls| pulls.last().and_then(|pull| pull.answering.clone()));
        if let Some(answering) = answering {
            panic!(
                "{answering} answers from the state `consume_impl` built and pulls nothing, but \
                 pulled {} at {guard:?}",
                name()
            );
        }
    }
}

/// Walk the chain under `producer` toward the producers `target` picks, have every producer on a
/// path to one read again the input that leads there ([`TileProducer::read_again`]), and answer
/// whether `producer` is on such a path. `target` answers `Some(true)` at a producer to walk
/// toward, `Some(false)` at one the walk does not descend beneath, and `None` to descend.
///
/// It reaches the producers in `producer`'s chain that a notification of `Everything` climbing the
/// consumers from a picked producer passes. A notification also reaches consumers outside the
/// chain. The fan-out's `visit_chain_inputs` skips a busy store. A producer two paths reach is
/// walked once.
///
/// # Panics
///
/// Where the chain reaches a producer from inside itself: a recurrence slot, the one edge that
/// closes a cycle, visits nothing.
pub(crate) fn read_again_toward(
    producer: &dyn TileProducer,
    target: &dyn Fn(&dyn TileProducer) -> Option<bool>,
) -> bool {
    fn walk(
        producer: &dyn TileProducer,
        target: &dyn Fn(&dyn TileProducer) -> Option<bool>,
        walked: &mut HashMap<usize, Option<bool>>,
    ) -> bool {
        let address = std::ptr::from_ref::<dyn TileProducer>(producer).cast::<()>() as usize;
        match walked.get(&address) {
            Some(Some(reads)) => return *reads,
            Some(None) => panic!(
                "the walk toward a producer reached {} from inside itself: a chain closes a cycle \
                 only through a recurrence slot, which visits nothing",
                producer.name()
            ),
            None => {}
        }
        walked.insert(address, None);
        let reads = match target(producer) {
            Some(reads) => reads,
            None => {
                let mut inputs = Vec::new();
                producer.visit_chain_inputs(&mut |input, under| {
                    if walk(under, target, walked) {
                        inputs.push(input.to_owned());
                    }
                });
                for input in &inputs {
                    producer.read_again(input);
                }
                !inputs.is_empty()
            }
        };
        walked.insert(address, Some(reads));
        reads
    }
    walk(producer, target, &mut HashMap::new())
}

/// `held` less `released`, exactly. A guard of a collection's outermost keys, of a scalar and of an
/// aggregation, none of them qualified by an enclosing path, each have a spelling for the
/// difference, and so has a record of such guards, field by field, and a variant of them, arm by
/// arm. Two guards of a collection's keys at any levels ([`Projection::of`]) differ as their
/// projections do: a release up to the path `(𝑘, 𝑗)` leaves of the held row `𝑘` its paths past
/// `𝑗`, which `TileGuard::closed_over` drops where the row's level is a finite range with no
/// position past `𝑗` ([`BreakingProducer::final_guard`] closes it). A release with an arm of cells
/// beneath keys, rather than of keys, is taken out of held keys by [`minus_disjoint_arms`], which
/// panics where the difference leaves cells beneath a held key: that difference is a record guard,
/// not the region of keys a breaker pushes. A shape that has no spelling panics: answering a
/// smaller region would claim less than the state holds, and a larger one more.
pub(crate) fn guard_minus(held: &TileGuard, released: &TileGuard) -> TileGuard {
    if released.is_empty() {
        return held.clone();
    }
    match (held, released) {
        (
            TileGuard::Function(FunctionGuard::Domain(held)),
            TileGuard::Function(FunctionGuard::Domain(released)),
        ) if !held.qualifies() && !released.qualifies() => {
            TileGuard::Function(FunctionGuard::Domain(held.minus(released)))
        }
        (TileGuard::Scalar(held), TileGuard::Scalar(released))
            if !held.qualifies() && !released.qualifies() =>
        {
            TileGuard::Scalar(held.minus(released))
        }
        (TileGuard::Aggregation(held), TileGuard::Aggregation(released))
            if !held.qualifies() && !released.qualifies() =>
        {
            TileGuard::Aggregation(held.minus(released))
        }
        (TileGuard::Record(held), TileGuard::Record(released)) => TileGuard::Record(
            held.iter()
                .map(|(name, held)| {
                    let left = match released.get(name) {
                        Some(released) => guard_minus(held, released),
                        None => held.clone(),
                    };
                    (name.clone(), left)
                })
                .collect(),
        ),
        (TileGuard::Union(held), TileGuard::Union(released)) => {
            TileGuard::Union(held.map(|tag, held| match released.get(tag) {
                Some(released) => guard_minus(held, released),
                None => held.clone(),
            }))
        }
        _ => match (Projection::of(held), Projection::of(released)) {
            (Ok(held_keys), Ok(released_keys))
                if names_collection_keys(held) && names_collection_keys(released) =>
            {
                let left = held_keys.minus(&released_keys);
                match left.names_part_of_values() {
                    // Part of some values is spelled over their shape, which the record guards of
                    // the two guards name field by field.
                    true => match crate::interpreter::tiling::skeleton(&[held, released]) {
                        Some(shape) => left.guard(&shape),
                        None => panic!(
                            "the guard algebra has no difference of {held:?} and {released:?}: \
                             they name no one shape"
                        ),
                    },
                    false => left.collection_guard(),
                }
            }
            (Ok(_), Err(_)) if names_collection_keys(held) && names_collection_keys(released) => {
                minus_disjoint_arms(held, released)
            }
            (Err(_), Ok(_)) if names_collection_keys(held) && names_collection_keys(released) => {
                minus_outermost_keys(held, released)
            }
            _ => panic!("the guard algebra has no difference of {held:?} and {released:?}"),
        },
    }
}

/// `held`, a guard of a collection's keys, less `released`, an arm of which is a codomain guard
/// naming no keys, such as the cells of some fields of a record beneath a level. The arms of keys
/// ([`keys_released_whole`]) are taken out as projections are ([`guard_minus`]). Every other arm
/// names nothing of what that leaves, so the difference is that region
/// (`src/interpreter/design-path-projections.md`, "Differences of nested guards").
///
/// # Panics
///
/// Where an arm is no projection and no codomain guard, which the algebra has no difference
/// with. Where an arm names a region of what the arms of keys leave: the difference with it is a
/// record guard beneath the held keys, which is no region of keys, and a breaker pushes its final
/// guard as a region of keys.
fn minus_disjoint_arms(held: &TileGuard, released: &TileGuard) -> TileGuard {
    let left = match keys_released_whole(released) {
        Some(keys) => guard_minus(held, &keys),
        None => held.clone(),
    };
    let arms = match released {
        TileGuard::Or(arms) => arms.as_slice(),
        single => std::slice::from_ref(single),
    };
    for arm in arms.iter().filter(|arm| !names_whole_keys(arm)) {
        assert!(
            left.intersect(arm).is_empty(),
            "the guard algebra has no difference of {held:?} and {released:?} that is a region \
             of keys: the arm {arm:?} names a region of {left:?}"
        );
    }
    left
}

/// `held`, a guard of a collection's keys with an arm naming cells beneath some keys, less
/// `released`, a region of the collection's outermost keys. An arm of keys loses them as
/// projections do ([`guard_minus`]); an arm of cells keeps the cells beneath every other key
/// ([`cells_outside_keys`]) (`src/interpreter/design-path-projections.md`, "Differences of
/// nested guards").
///
/// # Panics
///
/// Where `released` names keys beneath the outermost level, as a release up to a path in a round
/// does, where an arm of `held` is no projection and no codomain guard, and where
/// [`cells_outside_keys`] panics.
fn minus_outermost_keys(held: &TileGuard, released: &TileGuard) -> TileGuard {
    let keys = match released {
        TileGuard::Function(FunctionGuard::Domain(keys)) if !keys.qualifies() => keys,
        _ => panic!(
            "the guard algebra has no difference of {held:?} and {released:?}: a release of \
             cells beneath keys is taken out of keys of the outermost level only"
        ),
    };
    let arms = match held {
        TileGuard::Or(arms) => arms.as_slice(),
        single => std::slice::from_ref(single),
    };
    let left: Vec<TileGuard> = arms
        .iter()
        .map(|arm| match Projection::of(arm) {
            Ok(_) => guard_minus(arm, released),
            Err(_) => {
                assert!(
                    matches!(arm, TileGuard::Function(FunctionGuard::Codomain(_))),
                    "the guard algebra has no difference of {held:?} and {released:?}: the arm \
                     {arm:?} is no projection and no codomain guard"
                );
                cells_outside_keys(arm, keys)
            }
        })
        .filter(|arm| !arm.is_empty())
        .collect();
    match left.is_empty() {
        true => TileGuard::Function(FunctionGuard::Domain(Predicate::False)),
        false => TileGuard::flatten_or(left),
    }
}

/// `cells`, a codomain guard naming cells one level beneath the keys of a collection, less every
/// cell beneath the outermost keys `keys` admits. There a predicate of a field reads the path of
/// its row: one qualified by enclosing keys (`Predicate::Qualified`) keeps the keys `keys` does not
/// admit, and one that names its cells under every key is qualified by every key but those.
///
/// # Panics
///
/// Where a predicate names cells deeper than one level beneath the keys, is an `Or`, or qualifies
/// its enclosing keys in turn: the predicate then reads no single outermost key, and this
/// difference has no spelling of it.
fn cells_outside_keys(cells: &TileGuard, keys: &Predicate) -> TileGuard {
    fn beneath(predicate: &Predicate, keys: &Predicate, deep: bool) -> Predicate {
        let unspelled = || -> ! {
            panic!(
                "the guard algebra has no difference of cells named by {predicate:?} and the \
                 outermost keys {keys:?}: it is spelled one level beneath the keys, under one \
                 qualification and with no `Or`"
            )
        };
        match predicate {
            Predicate::False => Predicate::False,
            _ if deep => unspelled(),
            Predicate::Qualified { enclosing, here } => {
                if enclosing.qualifies() || matches!(**enclosing, Predicate::Or(_)) {
                    unspelled()
                }
                Predicate::qualified(enclosing.minus(keys), (**here).clone())
            }
            Predicate::Or(_) => unspelled(),
            here => Predicate::qualified(Predicate::True.minus(keys), here.clone()),
        }
    }
    fn walk(guard: &TileGuard, keys: &Predicate, deep: bool) -> TileGuard {
        match guard {
            TileGuard::Scalar(predicate) => TileGuard::Scalar(beneath(predicate, keys, deep)),
            TileGuard::Aggregation(predicate) => {
                TileGuard::Aggregation(beneath(predicate, keys, deep))
            }
            TileGuard::Record(fields) => TileGuard::Record(
                fields
                    .iter()
                    .map(|(name, field)| (name.clone(), walk(field, keys, deep)))
                    .collect(),
            ),
            TileGuard::Function(FunctionGuard::Domain(predicate)) => {
                TileGuard::Function(FunctionGuard::Domain(beneath(predicate, keys, deep)))
            }
            TileGuard::Function(FunctionGuard::Codomain(inner)) => {
                TileGuard::Function(FunctionGuard::Codomain(Box::new(walk(inner, keys, true))))
            }
            TileGuard::Union(arms) => TileGuard::Union(arms.map(|_, arm| walk(arm, keys, deep))),
            TileGuard::Or(arms) => {
                TileGuard::flatten_or(arms.iter().map(|arm| walk(arm, keys, deep)).collect())
            }
        }
    }
    match cells {
        TileGuard::Function(FunctionGuard::Codomain(inner)) => {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(walk(inner, keys, false))))
        }
        other => panic!("cells beneath keys are named by a codomain guard, not {other:?}"),
    }
}

/// The keys `released`, a guard of a collection's keys, names whole: its arms that are regions of
/// keys at any level ([`Projection::of`]), `None` where it has none. Every other arm is a codomain
/// guard naming cells beneath keys, as a selector releases the fields it does not read
/// ([`guard_at_field`](fan)); those keys are not released whole.
///
/// # Panics
///
/// Where `released` is not spelled of a collection's keys, or an arm is neither a region of keys
/// nor a codomain guard.
pub(crate) fn keys_released_whole(released: &TileGuard) -> Option<TileGuard> {
    assert!(
        names_collection_keys(released),
        "a release of a collection's keys, not {released:?}"
    );
    let arms = match released {
        TileGuard::Or(arms) => arms.as_slice(),
        single => std::slice::from_ref(single),
    };
    let (keys, cells): (Vec<TileGuard>, Vec<TileGuard>) =
        arms.iter().cloned().partition(names_whole_keys);
    for arm in &cells {
        assert!(
            matches!(arm, TileGuard::Function(FunctionGuard::Codomain(_))),
            "the guard algebra has no difference with {released:?}: the arm {arm:?} is no \
             projection and no codomain guard"
        );
    }
    (!keys.is_empty()).then(|| TileGuard::flatten_or(keys))
}

/// Whether `released` covers all of `held`, both guards of one tiling. Where `released` names
/// cells beneath some keys besides whole keys ([`keys_released_whole`]), only its whole keys cover:
/// a key whose every cell `released` names one arm at a time counts as not covered, so a reader
/// asking whether to read `held` reads it, and the read answers nothing of that key. The guard
/// algebra has no difference of keys with cells beneath them, which a reader would take to say
/// which cells of a key remain; it needs none to say whether any key remains.
pub(crate) fn guard_covers(released: &TileGuard, held: &TileGuard) -> bool {
    if released.is_universal() || held.is_empty() {
        return true;
    }
    if names_whole_keys(released) || !names_collection_keys(released) {
        return guard_minus(held, released).is_empty();
    }
    keys_released_whole(released).is_some_and(|keys| guard_minus(held, &keys).is_empty())
}

/// The part of `guard` a projection spells: all of it where a projection does, its arms that name
/// collection keys where it also holds cells beneath a row ([`keys_released_whole`]), and `None`
/// where no part is spelled so, as a record whose collection field is complete through some rows.
pub(crate) fn spelled_part(guard: &TileGuard) -> Option<TileGuard> {
    // A push names what is final: rows whose whole value is, at any level, and the fields of a
    // record under rows where some of its fields are and others still grow.
    if Projection::of(guard).is_ok() {
        return Some(guard.clone());
    }
    names_collection_keys(guard)
        .then(|| keys_released_whole(guard))
        .flatten()
}

/// Whether `guard` names whole keys: a projection with no arm within some values. A guard of cells
/// beneath keys has a projection too ([`Projection::Within`]), but it names part of each row, and the
/// guard algebra's difference of keys is with whole keys alone.
fn names_whole_keys(guard: &TileGuard) -> bool {
    Projection::of(guard).is_ok_and(|projection| !projection.names_part_of_values())
}

/// [`BreakingProducer::final_guard`]'s default.
fn held_final_guard<P: BreakingProducer + ?Sized>(producer: &P) -> TileGuard {
    held_after_release(
        producer.complete(),
        &producer.obsolete_guard(),
        producer.tiling(),
    )
}

/// Keep the still-held output of either a whole snapshot or one consume's contribution.
pub(crate) fn held_after_release(
    held: TileGuard,
    obsolete: &TileGuard,
    tiling: &Tiling,
) -> TileGuard {
    let left = match names_collection_keys(obsolete) {
        true => match keys_released_whole(obsolete) {
            Some(released) if !held.is_empty() => guard_minus(&held, &released),
            _ => held,
        },
        false => guard_minus(&held, obsolete),
    };
    left.closed_keeping_row_ends(tiling)
}

/// Whether `guard` is spelled of a collection's keys: a domain or a codomain guard, or an `Or` of
/// them. [`Projection::of`] reads any universal or empty guard as everything or nothing, whatever
/// it is spelled of, and a difference of a collection's keys with a scalar's is a bug.
fn names_collection_keys(guard: &TileGuard) -> bool {
    match guard {
        TileGuard::Function(_) => true,
        TileGuard::Or(arms) => arms.iter().all(names_collection_keys),
        _ => false,
    }
}

/// `guard`, a guard of `tiling`, cut into morsels of at most `rows` of the `held` keys each, for
/// a breaker that holds a collection: a cut falls before every `rows`-th held key `guard` names,
/// in key order. The morsels partition `guard` exactly, so a key the breaker states absent rides
/// in the morsel that covers it, and a released key is in none because `guard`, a final guard,
/// excludes it. A guard naming no more than `rows` held keys, or one that is not of a
/// collection's outermost keys unqualified, is one morsel.
///
/// # Panics
///
/// When a cut is needed and a held key has no order, such as a function value.
pub(crate) fn cut_at_keys(
    guard: &TileGuard,
    held: impl IntoIterator<Item = Value>,
    rows: usize,
    tiling: &Tiling,
) -> Vec<TileGuard> {
    let (TileGuard::Function(FunctionGuard::Domain(region)), Some(domain)) =
        (guard, tiling.domain_extent())
    else {
        return vec![guard.clone()];
    };
    if region.qualifies() {
        return vec![guard.clone()];
    }
    cut_region_at_keys(region, held, rows, &domain)
        .into_iter()
        .map(|morsel| TileGuard::Function(FunctionGuard::Domain(morsel)))
        .collect()
}

/// `region`, a region of keys over `domain`, cut into morsels of at most `rows` of the `held`
/// keys each, in key order, as [`cut_at_keys`] cuts a guard: a region naming no more than `rows`
/// held keys is one morsel. A source cuts the keys it yields with it
/// (`DataSourceDomainExtentImpl::morsels`).
///
/// # Panics
///
/// When a cut is needed and a held key has no order, such as a function value.
pub(crate) fn cut_region_at_keys(
    region: &Predicate,
    held: impl IntoIterator<Item = Value>,
    rows: usize,
    domain: &Extent,
) -> Vec<Predicate> {
    assert!(rows > 0, "a morsel holds at least one row");
    let mut keys: Vec<Value> = held
        .into_iter()
        .filter(|key| region.contains(key))
        .collect();
    if keys.len() <= rows {
        return vec![region.clone()];
    }
    if let Some(key) = keys.iter().find(|key| !has_order(key)) {
        panic!("a collection is cut into morsels in key order, which the key {key:?} has none of");
    }
    keys.sort_by(|a, b| {
        a.partial_cmp(b)
            .unwrap_or_else(|| panic!("the keys of one collection compare: {a:?} and {b:?}"))
    });
    keys.dedup();
    let cuts: Vec<Value> = keys.into_iter().skip(rows).step_by(rows).collect();
    cut_before(region, &cuts, domain)
        .into_iter()
        .map(|morsel| match morsel {
            TileGuard::Function(FunctionGuard::Domain(keys)) => keys,
            _ => unreachable!("a cut of keys is a region of keys"),
        })
        .collect()
}

/// Whether `key` has an order among the keys of its type: every value but a function, as
/// `Value`'s `partial_cmp` orders them.
fn has_order(key: &Value) -> bool {
    match key {
        Value::Function(_) | Value::ComputableFunction(_) => false,
        Value::Record(fields) => fields.values().all(has_order),
        Value::Union { inner, .. } => has_order(inner),
        _ => true,
    }
}

/// The region `region` of a collection's outermost keys over `domain`, cut before each of `cuts`,
/// which ascend: the keys below the first cut, then from each cut up to the next, then from the
/// last cut up. Every cut lies in `region`, so each morsel is non-empty but the first, which is
/// non-empty when `region` names a key below the first cut.
pub(crate) fn cut_before(region: &Predicate, cuts: &[Value], domain: &Extent) -> Vec<TileGuard> {
    let mut morsels = Vec::with_capacity(cuts.len() + 1);
    let mut below_last = Predicate::False;
    for cut in cuts {
        let below = Predicate::below_in(cut.clone(), domain);
        morsels.push(region.intersect(&below).minus(&below_last));
        below_last = below;
    }
    morsels.push(region.minus(&below_last));
    morsels
        .into_iter()
        .map(|morsel| TileGuard::Function(FunctionGuard::Domain(morsel)))
        .collect()
}

/// Why `morsels` do not partition `guard`, or `None` when they do: each morsel is non-empty, no
/// two intersect, and their union is `guard`. An empty list partitions exactly an empty guard. One
/// morsel partitions `guard` when it is `guard`; several are guards of a collection's outermost
/// keys.
pub(crate) fn partition_gap(guard: &TileGuard, morsels: &[TileGuard]) -> Option<String> {
    if morsels.is_empty() {
        return (!guard.is_empty()).then(|| format!("no morsel of {guard:?}"));
    }
    if let [only] = morsels {
        return (only != guard).then(|| format!("one morsel {only:?} that is not {guard:?}"));
    }
    let TileGuard::Function(FunctionGuard::Domain(region)) = guard else {
        return Some(format!(
            "several morsels of {guard:?}, which has no keys to cut"
        ));
    };
    let mut union = Predicate::False;
    for morsel in morsels {
        let TileGuard::Function(FunctionGuard::Domain(keys)) = morsel else {
            return Some(format!("a morsel {morsel:?} not of outermost keys"));
        };
        if keys.is_false() {
            return Some("an empty morsel".to_string());
        }
        if !union.intersect(keys).is_false() {
            return Some(format!("a morsel {keys:?} that intersects one before it"));
        }
        union = union.union(keys);
    }
    (!(union.subsumes(region) && region.subsumes(&union)))
        .then(|| format!("morsels whose union {union:?} is not {region:?}"))
}

/// The projection of a pull of a producer whose output is one value, which has no keys to project:
/// all of it, none, or a part of each field of a record of values, which the producer cuts its
/// answer to. `what` completes "`name` ..." in the panic: "is one accumulator".
///
/// # Panics
///
/// For a projection of keys.
pub(crate) fn projection_of_one_value(name: &str, what: &str, guard: &TileGuard) -> Projection {
    match guard.projection(name) {
        Projection::Keys { .. } => panic!("{name} {what}, which has no keys to project: {guard:?}"),
        projection => projection,
    }
}

/// Which of a breaker's inputs a work package, a tiling or a release is of, by its index from 0. A
/// breaker of one input has only [`InputId::ONLY`].
#[derive(Clone, Copy)]
pub struct InputId(pub usize);

impl InputId {
    /// The input of a breaker that has one.
    pub const ONLY: InputId = InputId(0);
}

/// How a durable run treats a producer's releases ([`TileProducer::holding`]). A data holder keeps
/// a region its readers release until the checkpoints that cover the release are durable, through
/// a gate (`crate::interpreter::durability`). A producer that holds no data passes a release on to
/// its inputs.
#[derive(Clone, Copy, PartialEq)]
pub enum Holding {
    /// As the producer's shape says: a breaker and a producer with no input are gated data
    /// holders, and any other producer passes a release on.
    ByShape,
    /// A gated data holder although it has inputs: it releases a data source itself, beside
    /// passing releases on to its inputs, as a reader of a source's values does.
    ReleasesASource,
    /// A data holder with no gate: its readers' releases pass on at once. A transaction drive is
    /// one. Reclaiming a row releases nothing upstream, and a recovered drive emits an attempt
    /// again for every item it has not finished, so no reader's recovery needs a row the drive
    /// reclaimed.
    Ungated,
}

/// A message from one reader behind a fan-out to the producer the fan-out reads
/// ([`TileProducer::reader_event`]).
pub enum ReaderEvent<'a> {
    /// What one reader has just released, where [`TileProducer::release`] receives only what
    /// every reader released. A producer whose rendering of a position depends on when it renders
    /// uses it to render no released position again. The transaction drive is the one producer
    /// that does: it emits its next attempt past the highest attempt released.
    ///
    /// The fan-out sends it from a slot's `release_impl` on every slot release, including one that
    /// leaves the intersection unchanged, with the fan-out's shared state write-locked, so a
    /// receiver must not release or pull through that fan-out. Only an ordinary fan-out sends it,
    /// not a store's cyclic one.
    Released(&'a TileGuard),
    /// What a reader that acknowledges positions has finished with: the positions the guard names,
    /// whatever the other readers have released. The transaction writer acknowledges the drive's
    /// attempt whose decision committed (`TransactWriterProducer::ack_through`), and the drive
    /// finishes the attempt's item there, while its row stays until every reader releases it.
    /// The store acknowledges a commit as it makes it, or, where a durable run gates it, as it
    /// publishes it (`CommitProducer::publish_through`). The fan-out forwards it with its shared
    /// state read-locked.
    Acknowledged(&'a TileGuard),
    /// A gated transaction store has committed this writer's decision for the source position
    /// named, and acknowledges it once a durable record holds the commit
    /// (`CommitProducer::commit_ready`). Forwarded as [`Acknowledged`](Self::Acknowledged) is.
    CommitPending(&'a crate::interpreter::Position),
}

/// A loop's drive, as a durable run restores it ([`TileProducer::as_drive`]).
pub trait Drive {
    /// Where the drive is a loop's, run in rounds, and was restored from a checkpoint with no
    /// emit since: the path of the position it has emitted past `decided`, the path the loop's
    /// store has decided through. `None` where there is none and for a drive that has emitted
    /// since.
    ///
    /// A loop recovered from checkpoints finds one where the run stopped between the drive's emit
    /// and the store's step, and its next round runs that position again. A running loop's drive
    /// can emit past the decided path while its rounds are planned ahead, so only a restored
    /// drive answers one.
    fn emitted_undecided(&self, _decided: Option<&crate::interpreter::Path>) -> Option<Vec<Value>> {
        None
    }
}

/// The end of a pipeline, as the dispatcher drives it: it consumes the pipeline's work packages.
/// [`consume_impl`] pulls the breaker's input at a guard, merges the answer, and releases the
/// input at what the answer stated once it has taken delivery of it, so the driver handles no
/// tile. A breaker that also answers pulls from that state is a [`BreakingProducer`], which pushes
/// what it decided. When a pipeline may finish is the dispatcher's to decide
/// (`crate::interpreter::dispatcher`). See `src/interpreter/design-operators.md`, "Pipeline
/// breakers".
///
/// [`consume_impl`]: Self::consume_impl
pub trait Breaker {
    /// Whether packages naming disjoint regions of the input may run this breaker's consume at
    /// once. The dispatcher runs a package beside others only where the input is also keyed by
    /// ordered keys (`src/interpreter/design-dispatcher.md`, "Shared native pipeline execution").
    /// A breaker whose consume depends on the order of its packages answers `false`.
    fn consumes_concurrently(&self) -> bool {
        true
    }

    /// Read the existing input, integrate into synchronized native state, and release
    /// consumed input after dropping the output-state lock.
    fn consume_impl(&self, input: InputId, guard: TileGuard);

    /// Consume one package and buffer its incremental publications before acknowledgement.
    /// A breaker with concurrent, incremental output records completion in its native state.
    fn consume_for_dispatch(&self, input: InputId, guard: TileGuard, pushes: &mut Pushes<'_>) {
        self.consume_impl(input, guard);
        if let Some(producer) = self.as_producer().filter(|p| p.pushes_while_consuming()) {
            pushes.push_final(producer);
        }
    }

    /// Consume `guard` of input `input` as one operation a durable run captures
    /// ([`durability::begin`]). With `pushes`, consume as a dispatched package does
    /// ([`consume_for_dispatch`](Self::consume_for_dispatch)); without, only
    /// [`consume_impl`](Self::consume_impl) runs. Consumes of one breaker may run beside each
    /// other: the last operation on the breaker to end copies it
    /// ([`Operation::end`](crate::interpreter::durability::Operation::end)).
    ///
    /// [`durability::begin`]: crate::interpreter::durability::begin
    fn consume_held(&self, input: InputId, guard: TileGuard, pushes: Option<&mut Pushes<'_>>) {
        let operation = self
            .as_producer()
            .and_then(|producer| crate::interpreter::durability::begin(producer));
        match pushes {
            Some(pushes) => self.consume_for_dispatch(input, guard, pushes),
            None => self.consume_impl(input, guard),
        }
        crate::interpreter::durability::end(operation, self.as_producer());
    }

    /// Release the input whole before the pipeline finishes, where its packages ran beside each
    /// other ([`consumes_concurrently`](Self::consumes_concurrently)), as one operation a durable
    /// run captures.
    fn finish_parallel_input(&self) {
        let operation = self
            .as_producer()
            .and_then(|producer| crate::interpreter::durability::begin(producer));
        self.finish_parallel_input_impl();
        crate::interpreter::durability::end(operation, self.as_producer());
    }

    /// [`finish_parallel_input`](Self::finish_parallel_input) without the operation around it.
    fn finish_parallel_input_impl(&self) {}

    fn requires_ordered_input(&self) -> bool {
        false
    }

    /// Initialize per-run publication and loop control before the first package executes.
    fn begin_run(&self) {}

    /// The tiling of input `input`, which `consume_impl` pulls: what a package's guard is a guard of, and
    /// what a source pipeline's first packages cut.
    fn input_tiling(&self, input: InputId) -> Tiling;

    /// The guard this breaker has released of input `input`. For a sink it includes what the sink
    /// holds until it is durably sent, which the sink's releases to its producer lag
    /// (`SinkBreaker`). Before the breaker's [`finish`](Self::finish), a debug build checks that it
    /// covers the union of the guards of every package the pipeline acknowledged, closed over the
    /// input's positions (`crate::interpreter::dispatcher::finish_pipeline`). A breaker releases
    /// what its input stated complete, so a region acknowledged and not released holds cells that
    /// never arrived, and a finish would push what rests on them.
    fn input_released(&self, input: InputId) -> TileGuard;

    /// The part of a request its input still owes. Both kinds of scope keep this region
    /// when parking and use its emptiness to decide whether the request can end.
    fn unreleased_input(&self, input: InputId, request: &TileGuard) -> TileGuard {
        guard_minus(request, &self.input_released(input))
    }

    /// The breaker as a producer that other pipelines read: a [`BreakingProducer`] answers
    /// itself, and a breaker that is no producer, such as a sink's, answers `None`. A breaker
    /// that answers `None` pushes nothing, after a consume or at a finish.
    fn as_producer(&self) -> Option<&dyn BreakingProducer>;

    /// How many inputs the breaker consumes, each the input of a pipeline of its own: one, but for
    /// a transaction store, which consumes one per writer.
    fn inputs(&self) -> usize {
        1
    }

    /// Have every producer in this breaker's chain that reads the live source `source` read it
    /// again at its next pull: a dispatched run calls it once the source yields more, where the
    /// breaker is a transaction store, whose writer's drive caches what it read of its source. A
    /// no-op for every other breaker.
    fn read_source_again(&self, _source: &Arc<RwLock<dyn DataSourceDomainExtentImpl>>) {}

    /// Finish once the pipeline has consumed every package and nothing more can be queued for it,
    /// the breaker's last call. The default pushes what a
    /// producer's [`final_guard`](BreakingProducer::final_guard) names and no push named before,
    /// as one morsel per work package ([`morsels`](BreakingProducer::morsels)); an empty guard
    /// pushes nothing. It wakes no one.
    ///
    /// # Panics
    ///
    /// As [`BreakingProducer::final_guard`].
    fn finish_impl(&self, _input: InputId, pushes: &mut Pushes<'_>) {
        if let Some(producer) = self.as_producer() {
            pushes.push_final(producer);
        }
    }

    /// [`finish_impl`](Self::finish_impl) as one operation a durable run captures.
    fn finish(&self, input: InputId, pushes: &mut Pushes<'_>) {
        let operation = self
            .as_producer()
            .and_then(|producer| crate::interpreter::durability::begin(producer));
        self.finish_impl(input, pushes);
        crate::interpreter::durability::end(operation, self.as_producer());
    }
}

/// A pipeline breaker that consumes its input into state and answers reads from that state.
/// `complete` states which output is immutable. After each consume, the driver publishes
/// progress where [`pushes_while_consuming`](Self::pushes_while_consuming) permits it; otherwise
/// it publishes in a later pass. Once the input feeds close and every package is acknowledged,
/// the dispatcher calls [`Breaker::finish`].
/// A placed producer's [`get_impl`](TileProducer::get_impl) reads state without pulling its input.
pub trait BreakingProducer: TileProducer + Breaker + Checkpointed {
    /// The complete output region, including keys known absent and output already released.
    /// This statement comes from the breaker's state. Publication and downstream readiness
    /// derive from it; reclaiming payloads must preserve the statement.
    fn complete(&self) -> TileGuard;

    /// The keys under which the producer holds a cell, and the ends of the rows it completed:
    /// [`complete`](Self::complete) less the keys its readers have released whole
    /// ([`keys_released_whole`]), closed over the producer's tiling
    /// ([`TileGuard::closed_keeping_row_ends`]). A row released through its last position holds no cell, and
    /// its remainder past the positions stays, so a push names the row's end. A key some of whose
    /// cells a reader released, as a selector releases the fields it does not read, is still held,
    /// so a push of the final guard names it. A release of a record, a scalar or an aggregation is
    /// taken out of what is held as [`guard_minus`] takes it.
    ///
    /// # Panics
    ///
    /// Where the guard algebra has no exact difference of what is held and what is released
    /// ([`guard_minus`]), or a release of a collection's keys has an arm that is no region of keys
    /// and no codomain guard ([`keys_released_whole`]).
    fn final_guard(&self) -> TileGuard {
        held_final_guard(self)
    }

    /// `guard`, a guard of this producer's tiling it pushes, cut into morsels that target `rows`
    /// held rows each where the shape supports cutting, and that partition `guard` exactly. The
    /// default answers `guard` whole, as a producer whose output is one value does; a producer
    /// that holds a collection cuts at its held outermost keys ([`cut_at_keys`]).
    fn morsels(&self, guard: &TileGuard, _rows: usize) -> Vec<TileGuard> {
        vec![guard.clone()]
    }

    /// Whether a driver publishes this producer's output after each consume. The default
    /// answers `true`. A producer whose publication waits for pipeline completion returns
    /// `false`; its output is published through [`finish`](Breaker::finish).
    /// Loop rounds may publish completed round output through their scope-local pass.
    fn pushes_while_consuming(&self) -> bool {
        true
    }

    /// The placement of the entry at input `input`, which a planner sets to that input's
    /// pipeline. The default answers the producer's own (`ProducerBase::placement`), the entry of
    /// a breaker of one input.
    fn entry_placement(&self, input: InputId) -> Option<crate::interpreter::dispatcher::Placement> {
        debug_assert_eq!(
            input.0,
            0,
            "{} has one input, whose entry its own placement names",
            self.name()
        );
        self.base().placement.clone()
    }

    /// The placements of the entries the producer's seeds are subscribed behind, which a planner
    /// sets to the pipeline of the loop's scope that runs it: an induction store's. Empty for
    /// every other producer.
    fn seed_placements(&self) -> Vec<crate::interpreter::dispatcher::Placement> {
        Vec::new()
    }

    /// The placements of every entry at input `input`, which a planner sets to that input's
    /// pipeline: an input read through several entries, as a transaction store reads one per
    /// seed, has one per entry. The default answers [`entry_placement`](Self::entry_placement).
    fn entry_placements(&self, input: InputId) -> Vec<crate::interpreter::dispatcher::Placement> {
        self.entry_placement(input).into_iter().collect()
    }

    /// Whether this breaker's releases to its inputs are acknowledgements that its inputs wait for
    /// to go on: the commit operator's release to a writer acknowledges its commit, and a writer's
    /// release to its driver finishes a position (`docs/durability.md`, "Checkpoints"). A durable
    /// run gates no input of such a breaker, since a gate would hold the release for a further
    /// step.
    fn releases_acknowledge(&self) -> bool {
        false
    }

    /// Whether this breaker publishes commits and has no publication gate
    /// ([`gate_publication`](Self::gate_publication)). `false` for a breaker that publishes no
    /// commits.
    fn publishes_ungated(&self) -> bool {
        false
    }

    /// Gate this breaker's publication, where it publishes commits: from now on it publishes a
    /// commit only once the store's record that holds it is durable, when the committing writer has
    /// waited for that record (`CommitProducer::publish_through`). Answers whether it gated one: a
    /// breaker that publishes no commits answers `false`.
    fn gate_publication(&self) -> bool {
        false
    }
}

/// A breaker's state as a durable run copies it out and installs it again: a map from [`Part`] to
/// bytes ([`checkpoint::encode`]). A durable run (`crate::interpreter::durability`) is the only
/// caller, and holds the breaker exclusively for every call.
///
/// The parts hold what a recovered breaker needs to answer every region its readers have not
/// released, and nothing a run rebuilds. They can be taken where a loop's or a transaction's
/// request is open. They hold no handle on an operator or a data source, so they carry nothing of
/// the graph they came from into another. Each reads only state reached through the breaker
/// itself: a durable run skips the copy of a breaker that no call has reached since its last copy,
/// and this restriction makes the skip sound (`crate::interpreter::durability::Capture::touch`).
pub trait Checkpointed: TileProducer {
    /// What changed since this method last answered ([`Changes`]), with the part of each key it
    /// changed encoded. The answer covers every change since the previous call, and the call starts
    /// the next interval: the breaker clears what it gathered. A keyed breaker records each change
    /// under the lock that guards the state it changes, and takes its changes and encodes their
    /// parts under that same lock, so the parts a copy writes are the state as of the changes it
    /// takes. The default answers a change of the unkeyed part, as a whole-state breaker does at
    /// every copy.
    fn take_changes(&self) -> Changes {
        Changes::unkeyed()
    }

    /// Every [`Part::Key`] the breaker holds now, each with its part encoded. A durable run writes
    /// all of them where it has no record of the breaker to change. The default answers none, as a
    /// whole-state breaker holds none.
    fn keyed_parts(&self) -> KeyedParts {
        Vec::new()
    }

    /// The breaker's [`Part::Unkeyed`], encoded.
    fn encode_unkeyed(&self) -> Vec<u8>;

    /// Decode `unkeyed`, the breaker's [`Part::Unkeyed`], and `keyed`, every keyed part, for
    /// [`install_parts`](Self::install_parts). [`encode_unkeyed`](Self::encode_unkeyed) and
    /// [`keyed_parts`](Self::keyed_parts) copied them out of the breaker at the same position of a
    /// graph compiled from the same text. Decoding changes nothing in the breaker, so recovery
    /// decodes every breaker's parts before it installs any.
    ///
    /// # Errors
    ///
    /// Why a part does not decode: its bytes hold no state this breaker encodes, a keyed part of a
    /// breaker that holds its whole state as one part, or a constructor whose declaration this
    /// process has not compiled.
    fn decode_parts(&self, unkeyed: &[u8], keyed: KeyedParts) -> Result<DecodedParts, String>;

    /// Install `decoded`, which [`decode_parts`](Self::decode_parts) of this breaker answered, into
    /// this breaker, which has run nothing. It releases none of its inputs: recovery releases them
    /// once every breaker holds its state. A store publishes its rendering through its cyclic
    /// fan-out, as a step does, and the release that publication sends the store waits until the
    /// store is no longer borrowed.
    fn install_parts(&self, decoded: DecodedParts);

    /// [`decode_parts`](Self::decode_parts), then [`install_parts`](Self::install_parts).
    ///
    /// # Errors
    ///
    /// Why a part does not decode, and then nothing is installed.
    fn restore_parts(&self, unkeyed: &[u8], keyed: KeyedParts) -> Result<(), String> {
        let decoded = self.decode_parts(unkeyed, keyed)?;
        self.install_parts(decoded);
        Ok(())
    }

    /// Whether `a` and `b`, two encodings of the part `part`, decode to one value. A debug build
    /// compares each part a durable run recorded with a fresh encoding. The default compares the
    /// bytes.
    fn same_part(&self, _part: &Part, a: &[u8], b: &[u8]) -> bool {
        a == b
    }

    /// Called on each breaker once recovery has installed every breaker's state and replayed every
    /// breaker's recorded releases, before it replays the roots' releases, where the storage held
    /// a record of some breaker or root. It is called on a breaker with no record of its own too.
    /// A transaction writer reports to its drive the attempts it has decided, which no replayed
    /// release names. A `RekeySorted` notes that its readers' replayed releases can name keys whose
    /// rows it reads again, with or without a record of its own.
    fn recovered(&self) {}
}

/// [`TileProducer::release`]'s body: check `guard`'s shape, normalize it, and hand it to the
/// producer's release gate, or to [`TileProducer::release_past_gate`] for a producer without one.
pub(crate) fn accumulate_release<P: TileProducer + ?Sized>(producer: &P, guard: TileGuard) {
    assert!(
        guard.check_from(producer.tiling()),
        "{guard:?} vs {:?}",
        producer.tiling()
    );
    let guard = TileGuard::flatten_or(vec![guard]);
    match producer.base().release_gate.get() {
        Some(gate) => {
            let tokens = crate::interpreter::durability::current();
            assert!(
                !tokens.is_empty(),
                "{} is issued a release outside every operation a durable run captures",
                producer.name()
            );
            gate.issue(&guard, producer.tiling(), tokens);
        }
        None => producer.release_past_gate(guard),
    }
}

/// The region the release gate of the producer with base `base` holds: released for the consumer
/// and not yet reclaimed, so the producer can still answer it. `None` for a producer with no gate.
pub(crate) fn held_by_gate(base: &ProducerBase) -> Option<TileGuard> {
    base.release_gate.get().map(|gate| gate.issued())
}

/// Remove from `answer`, a pull's answer, `held`, the region the producer's release gate held as
/// the pull began ([`held_by_gate`]). Its keys leave the answer, deleted ones included, as a
/// producer that had reclaimed them would answer, so a consumer merging the answer gets no key
/// twice. A key the producer answered deleted outside the region stays deleted, for the consumer
/// to release. The region is taken before the pull: a pass on the commit thread can pass part of
/// it on during the pull, and the producer then reclaims what the answer may already hold.
pub(crate) fn cut_held(held: Option<TileGuard>, answer: &mut Tile) {
    if let Some(held) = held.filter(|held| !held.is_empty()) {
        answer.drop_guarded(held);
    }
}

/// A transform that preserves position keys can forward a release above its
/// output value. Only a release inside a computed value needs a local record.
fn release_over_keys(p: &dyn TileProducer, guard: TileGuard, levels: usize) {
    assert!(
        guard.check_from(p.tiling()),
        "{guard:?} vs {:?}",
        p.tiling()
    );
    let guard = TileGuard::flatten_or(vec![guard]);
    if crate::interpreter::tiling::through_shared_levels(guard.clone(), levels, p.tiling()) == guard
    {
        p.release_impl(guard);
    } else {
        accumulate_release(p, guard);
    }
}

fn including_local_release(p: &dyn TileProducer, keys: TileGuard) -> TileGuard {
    match p.base().applied_release() {
        Some(local) => keys.union(&local).closed_over(p.tiling()),
        None => keys.closed_over(p.tiling()),
    }
}

fn released_over_keys(
    p: &dyn TileProducer,
    positions: &dyn TileProducer,
    levels: usize,
) -> TileGuard {
    let keys = crate::interpreter::tiling::through_shared_levels(
        positions.obsolete_guard(),
        levels,
        p.tiling(),
    );
    including_local_release(p, keys)
}

/// Compact `answer`, an input's answer, and return the guard naming the rows it dropped
/// ([`Tile::deleted_keys_guard`]), or `None` when it dropped none.
///
/// A dropped row needs no release of its own. Every deleted row is stated complete or withheld
/// (`src/interpreter/design-operators.md`, "A deleted row is stated complete or withheld").
/// `released` is the input's withheld region ([`TileProducer::withheld_guard`]) in the answer's
/// coordinates. A consumer releases the rows the output states complete ([`Tile::to_guard`]), and
/// the reader's ordinary translation forwards that release, so a reader keeps no record of what it
/// dropped and its release is the same for any instance it is replayed onto.
///
/// # Panics
///
/// When a dropped row is neither stated complete nor in `released`. No release would ever name
/// such a row.
///
/// The check runs only on an answer that holds deleted rows. It computes `released`, which for a
/// fan-out slot takes the fan-out's shared read lock, one statement guard and one subsumption.
/// Over the `compilation_pipeline` tests in a release build it took 1.46 ms in all of a 96 s run,
/// a median of 1.3 µs per call with deletions.
pub(crate) fn compact_answer(
    answer: &mut Tile,
    released: impl FnOnce() -> TileGuard,
) -> Option<TileGuard> {
    let dropped = answer.deleted_keys_guard();
    if let Some(dropped) = &dropped {
        let stated = answer.statements_guard(0);
        assert!(
            released().union(&stated).subsumes(dropped),
            "an answer drops rows {dropped:?} that it neither states complete ({stated:?}) nor \
             were released: {answer:?}"
        );
    }
    answer.compact();
    dropped
}

/// Live runtime counterpart of a [`TileOperator`].
///
/// Created by [`TileOperator::subscribe`], a producer services `get` queries
/// and accepts `release` notifications from its consumer.
pub trait TileProducer: Send + Sync {
    /// The entry before `input`, where an enclosing breaker's planner can receive that input's
    /// pushes in its own keys. Unplaced inputs remain read by pull.
    fn input_entry(&self, _input: &str) -> Option<crate::interpreter::dispatcher::Placement> {
        None
    }

    /// Whether a bare union subscription can retire this region inside one payload.
    fn accepts_arm_release(&self, _tag: &crate::ccl::FieldKey, _payload: &TileGuard) -> bool {
        false
    }

    /// Return the shared identity/tiling state for this producer.
    fn base(&self) -> &ProducerBase;

    /// Return the shared identity/tiling state for this producer.
    fn base_mut(&mut self) -> &mut ProducerBase;

    /// Return the [`Tiling`] that describes this producer's output shape.
    fn tiling(&self) -> &Tiling {
        &self.base().tiling
    }

    /// Return the instance-unique numeric ID assigned at construction.
    fn producer_id(&self) -> usize {
        self.base().id
    }

    /// The [`NodeId`] of the operator that built this producer, or `None` for a
    /// producer built outside any [`TileOperator::subscribe`].
    ///
    /// One operator can build several producers — a `FanOut` slot is
    /// subscribed once per slot — so this identifies the operator and not the
    /// instance. [`producer_id`](Self::producer_id) is the instance.
    fn operator_id(&self) -> Option<NodeId> {
        self.base().node_id
    }

    /// Allocate the next instance ID for this producer type.
    ///
    /// The counter key is derived from `Self`'s type name with the `"Producer"`
    /// suffix stripped.  Call this from each producer's constructor to
    /// initialise its `id` field: `id: Self::alloc_id()`.
    fn alloc_id() -> usize
    where
        Self: Sized,
    {
        let raw: &'static str = short_type_name::<Self>();
        let key: &'static str = raw.strip_suffix("Producer").unwrap_or(raw);
        let map = PRODUCER_COUNTERS.get_or_init(|| Mutex::new(HashMap::new()));
        let mut counters = map.lock().unwrap();
        let counter = counters.entry(key).or_insert(0);
        *counter += 1;
        *counter
    }

    /// Return the name of the concrete producer type, disambiguated by instance.
    ///
    /// The default implementation derives the display name from the concrete
    /// type name by stripping the `"Producer"` suffix, then appends `#<id>`.
    /// For example, `MapResultProducer` with id 3 → `"MapResult#3"`.
    fn name(&self) -> String {
        producer_name::<Self>(self.producer_id())
    }

    /// Whole keys this subscription inherits as complete, with the reader to announce them to
    /// at plan startup. A later plan can retry until the reader releases them.
    fn inherited_completion(&self) -> Option<(SharedConsumer, Projection)> {
        None
    }

    /// The release this producer started at because it replaces a reader across a reload, read
    /// off that reader's fan-out slot (`FanOutSlot::subscribe`); `None` for a producer that
    /// replaces none. A store read starts its own release record there
    /// (`commit_operator::inherited_release`).
    fn inherited_release(&self) -> Option<&TileGuard> {
        None
    }

    /// The region this producer's consumer has released. The producer never returns any more
    /// data in it via `get`. Where a release gate holds part of it, the producer has not yet
    /// reclaimed that part ([`reclaimed_guard`](Self::reclaimed_guard)).
    ///
    /// The default moves only through [`release`](Self::release) on this producer. A forwarding
    /// producer that overrides it reads it off the subscription it forwards releases into, which
    /// only its consumer's releases move. A breaker's durable record holds each input's obsolete
    /// guard, so the record changes only through a call on the breaker
    /// (`crate::interpreter::durability::Capture::touch`).
    fn obsolete_guard(&self) -> TileGuard {
        match self.base().release_gate.get() {
            Some(gate) => gate.issued(),
            None => self.base().recorded_release(),
        }
    }

    /// The region this producer has reclaimed: [`obsolete_guard`](Self::obsolete_guard) less what
    /// a release gate holds. A producer reads its own released region through this one, and a
    /// consumer reads its input's through `obsolete_guard`, so no producer passes a held region on
    /// to its input; the `get` wrapper cuts a held region from the answer. A producer with no gate
    /// has reclaimed all of its `obsolete_guard`, including a forwarding producer's report of its
    /// input's release.
    fn reclaimed_guard(&self) -> TileGuard {
        match self.base().release_gate.get() {
            Some(_) => self.base().recorded_release(),
            None => self.obsolete_guard(),
        }
    }

    /// The region [`get`](Self::get) answers nothing in: the
    /// [`obsolete_guard`](Self::obsolete_guard), and what the producer's shared state has released
    /// for its consumer without a call of [`release`](Self::release). The debug checks in `get`
    /// hold an answer to this region. The default is the obsolete guard; a fan-out's current-value
    /// slot overrides it (`src/interpreter/design-operators.md`, "Reclaiming the changelog").
    fn withheld_guard(&self) -> TileGuard {
        self.obsolete_guard()
    }

    /// Call [`get_impl`](Self::get_impl), remove released scalar record cells, and check
    /// the result.
    /// Tiling conformance is asserted in every build; release, structural and completeness
    /// checks require debug assertions. Probe observations occur after those checks.
    /// A debug build also checks that the answer holds only what the projection guard names
    /// ([`Tile::within`]); an operator that forwards the projection to its input answers inside
    /// it because the input does, and any other cuts its own answer. A pull whose projection
    /// names keys at a level [`restates`](Self::restates) refuses is widened to the nearest level
    /// it restates, and the answer is cut to the projection.
    /// See `src/interpreter/design-operators.md`, "The producer protocol".
    fn get(&self, projection_guard: TileGuard) -> Tile {
        self.checked_get(projection_guard, &|guard| {
            let Some(rows) = guard.enclosing_rows() else {
                return self.get_impl(guard);
            };
            let projection = guard.projection_for(self);
            let mut answer = self.get_impl(rows);
            answer.restrict_to(&projection, self.tiling());
            answer
        })
    }

    /// Apply the producer protocol to a read. A memo cuts its cache directly; kernels
    /// that compute whole values may read enclosing keys and cut their answer once.
    fn checked_get(&self, projection_guard: TileGuard, read: &dyn Fn(TileGuard) -> Tile) -> Tile {
        // A pull at keys of a level the producer does not restate pulls the keys above them at
        // the nearest level it restates, and the answer is cut to the keys asked for: pulling
        // more is sound for a `get`, so every producer answers a projection at every level.
        // Every producer restates the outermost keys, so a guard that cannot name a deeper level
        // skips building the projection, which copies the guard's predicates.
        if Projection::may_name_inner_level(&projection_guard)
            && let Ok(asked) = Projection::of(&projection_guard)
            && let Some(level) = asked.level()
            && self.restates().refuses(level)
        {
            let mut answer = self.get(asked.restated_by(&self.restates()).guard(self.tiling()));
            answer.restrict_to(&asked, self.tiling());
            return answer;
        }
        #[cfg(test)]
        {
            self.base()
                .reads
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        #[cfg(debug_assertions)]
        let _pull = {
            pull_levels::check_not_answering_from_state(|| self.name(), &projection_guard);
            pull_levels::check_input_level(
                pull_levels::address_of(self),
                || self.name(),
                &projection_guard,
            );
            pull_levels::PullFrame::enter(self, &projection_guard)
        };
        let asked = cfg!(debug_assertions).then(|| projection_guard.clone());
        // What the producer released before the pull began, which the answer must not hold. A
        // release that lands while the pull runs comes from another package's thread; the answer
        // can predate it.
        let released_before = cfg!(debug_assertions).then(|| self.withheld_guard());
        // Read only where the history check runs, which a release build skips.
        #[cfg(debug_assertions)]
        let recorded_before = self
            .base()
            .answers_recorded
            .load(std::sync::atomic::Ordering::SeqCst);
        let held = held_by_gate(self.base());
        let mut result = read(projection_guard);
        // A held region can release record fields while their rows stay open; those fields
        // leave the answer as fields the producer has reclaimed do.
        let held_fields = held
            .as_ref()
            .and_then(|held| held.released_fields(self.tiling()));
        cut_held(held, &mut result);
        if let Some(cells) = held_fields {
            result.remove_guarded(cells);
        }
        // A forwarded release is already reflected in the input tile. Only local
        // releases can require removing fields from a newly assembled record here.
        if let Some(released) = self.base().applied_release()
            && let Some(cells) = released.released_fields(self.tiling())
        {
            result.remove_guarded(cells);
        }
        // A duplicate scalar delivery can append cells without identifying the repeated
        // positions. Check every released region here, not just universal releases.
        // See `src/interpreter/design-operators.md`, "The release contract".
        // Computed only in a debug build, where the checks read it: a current-value slot's
        // withheld guard locks the fan-out's shared state.
        #[cfg(debug_assertions)]
        let withheld = self.withheld_guard();
        if let Some(released_before) = &released_before {
            assert!(
                !result.contains_guarded(released_before),
                "{} returned data it had released: {result:?} overlaps {released_before:?}",
                self.name(),
            );
        }
        trace!(
            "{} produced {:?} for tiling {}",
            self.name(),
            result,
            self.tiling()
        );
        debug_assert!(
            validate_tile(&result),
            "{} answered an invalid tile: {result:?}",
            self.name()
        );
        if let Some(asked) = &asked {
            // A guard that is not a projection is left to a producer that restates projections,
            // which panics on it in `get_impl`; one that is, bounds the answer.
            if let Ok(projection) = Projection::of(asked)
                && let Err(outside) = result.within_over(&projection, self.tiling())
            {
                panic!(
                    "{} answered a pull at {asked:?} with {result:?}, but {outside}",
                    self.name()
                );
            }
        }
        #[cfg(debug_assertions)]
        {
            // A pull states completeness only for the region it returns, so the last output
            // is compared inside that region: a producer asked for one region after another
            // withdraws nothing it said of the first.
            let region = asked
                .as_ref()
                .and_then(|guard| Projection::of(guard).ok())
                .unwrap_or(Projection::Everything);
            let mut history = self
                .base()
                .last_output
                .write()
                .unwrap_or_else(PoisonError::into_inner);
            let before = recorded_before;
            for previous in history.iter() {
                let both = previous.region.intersect(&region);
                if both == Projection::Nothing {
                    continue;
                }
                let last = both.apply(&previous.tile, self.tiling());
                let now = both.apply(&result, self.tiling());
                let violation = if previous.sequence > before {
                    overlapping_violation(
                        &self.name(),
                        (&last, &previous.released),
                        (&now, &withheld),
                    )
                } else {
                    completeness_violation(&self.name(), &last, &now, &withheld)
                };
                if let Some(violation) = violation {
                    panic!(
                        "{violation}\nin the producer tree:\n{}",
                        crate::pretty_tree::render_with_max_depth(
                            &self.inspect(&VizOptions::default()),
                            Some(6)
                        )
                    );
                }
            }
            history.retain(|prior| {
                !(prior.sequence <= before && prior.region.minus(&region) == Projection::Nothing
                    || withheld.subsumes(&prior.region.guard(self.tiling())))
            });
            let sequence = self
                .base()
                .answers_recorded
                .fetch_add(1, std::sync::atomic::Ordering::SeqCst)
                + 1;
            history.push(RecordedAnswer {
                sequence,
                released: withheld,
                region,
                tile: result.clone(),
            });
        }
        assert!(
            result.check_from(self.tiling()),
            "{} produced {result:?}, which does not tile as {}",
            self.name(),
            self.tiling()
        );
        // After `get_impl` rather than around it: `get_impl` pulls this
        // producer's inputs, whose own `get` borrows the same probe table, and a
        // read held across that call overlaps the inner one.
        let base = self.base();
        if base.probes.is_enabled() {
            base.probes.observe_named(
                base.node_id,
                base.id,
                || self.name(),
                &result,
                &self.obsolete_guard(),
            );
        }

        result
    }

    /// Produce the tile for `projection_guard`, honoring accumulated releases and completeness.
    /// The [`get`](Self::get) wrapper supplies validation, not general projection or reclamation.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile;

    /// The collection levels whose keys this producer restates. A producer that declares more
    /// than the outermost keys reads its projection with [`TileGuard::projection_for`]
    /// (`src/interpreter/design-path-projections.md`, "Representation").
    fn restates(&self) -> Restates {
        Restates::Outermost
    }

    /// The deepest level a pull of this producer at a projection of the keys of `level` pulls its
    /// input `role` at; `None` where it reads that input whole at every such pull. It is monotone
    /// in `level`: a deeper pull declares no shallower input level. The default passes `level` to
    /// every input, which holds for an operator that keeps its input's keys level for level; an
    /// operator that shifts levels, or reads an input whole, overrides it. The `get` wrapper
    /// checks each pull against the declaration in a debug build (`check_input_level`).
    fn input_level(&self, _role: &str, level: CurryLevel) -> Option<CurryLevel> {
        Some(level)
    }

    /// Whether a pull of this producer answers from the state `consume_impl` built: `true` at every
    /// pull for a breaker, a store included, except a transaction's driver and writer
    /// (`TransactDriverProducer`, `TransactWriterProducer`); `false` for every other producer. Such
    /// a pull starts no pull of any producer, which the `get` wrapper checks in a debug build
    /// (`check_not_answering_from_state`).
    fn answers_from_state(&self) -> bool {
        false
    }

    /// Permanently release a region after checking its shape and normalizing it.
    /// Accumulate the region in [`obsolete_guard`](Self::obsolete_guard), closed over the tiling
    /// ([`TileGuard::closed_over`]), and deliver every release to [`release_impl`](Self::release_impl), including repeated or empty
    /// releases, so retained input rows discovered by later reads can be reclaimed. Pass the
    /// universal guard once the stored guard is universal, and the normalized argument
    /// otherwise. Native release callbacks must be idempotent. See
    /// `src/interpreter/design-operators.md`, "The release contract".
    ///
    /// A producer with its own release record uses [`accumulate_release`]. Forwarding producers
    /// can instead report the release of their input in output coordinates.
    ///
    /// A producer with a release gate holds the region in the gate instead, and the durable run
    /// passes it on through [`release_past_gate`](Self::release_past_gate) once a checkpoint
    /// covering it is durable.
    fn release(&self, guard: TileGuard) {
        #[cfg(debug_assertions)]
        if !self.answers_from_state() {
            self.base().authorize_release(&guard);
        }
        self.forward_release(guard);
        #[cfg(debug_assertions)]
        if !self.answers_from_state() {
            // Another worker can authorize a release while this one is forwarding.
            let reported = self.obsolete_guard();
            let allowed = self
                .base()
                .authorized_release
                .read()
                .unwrap_or_else(PoisonError::into_inner);
            assert!(
                allowed.subsumes(&reported),
                "{} reported {reported:?} beyond authorized {allowed:?}",
                self.name()
            );
        }
    }

    /// Deliver an authorized release in this subscription's coordinates.
    fn forward_release(&self, guard: TileGuard) {
        accumulate_release(self, guard);
    }

    /// [`release`](Self::release) without the release gate: what a durable run passes on once a
    /// checkpoint covering `guard` is durable, and what every release is outside a durable run.
    ///
    /// A producer with a gate has recorded `guard` already: the gate's passed-on release is
    /// everything it has reclaimed, which the durable run advanced to `guard` before this call
    /// ([`applied_release`](ProducerBase::applied_release)).
    fn release_past_gate(&self, guard: TileGuard) {
        if self.base().release_gate.get().is_some() {
            let released = if guard.is_universal() {
                self.tiling().universal_guard()
            } else {
                guard
            };
            self.release_impl(released);
            return;
        }
        let mut obsolete = self
            .base()
            .release_record()
            .write()
            .unwrap_or_else(PoisonError::into_inner);
        let accumulated = obsolete.union(&guard);
        *obsolete = accumulated.closed_over(self.tiling());
        let released = if obsolete.is_universal() {
            self.tiling().universal_guard()
        } else {
            guard
        };
        drop(obsolete);
        self.release_impl(released);
    }

    /// Honor or reject the normalized release argument, already included in the obsolete guard.
    /// Reclaim local state and forward releases according to this operator's input usage.
    /// Ignoring an unsupported guard does not cancel the wrapper's accumulated promise.
    fn release_impl(&self, obsolete_guard: TileGuard);

    /// What this producer keeps of its own between pulls ([`ProducerStateInfo`]).
    ///
    /// A producer that keeps nothing past a pull answers the default, which holds nothing.
    /// What its inputs keep is theirs to report.
    fn state_info(&self) -> ProducerStateInfo {
        ProducerStateInfo::default()
    }

    /// Inspect this producer as an [`InspectNode`] for visualization.
    ///
    /// Always includes name and tiling, and impls can add children with `add_inspect_children`.
    /// A producer holding state records its [`state_info`](Self::state_info) on the node.
    fn inspect(&self, opts: &VizOptions) -> InspectNode {
        self.inspect_in(&mut Inspection::new(opts))
    }

    /// Build this subtree using the current inspection's shared-input history.
    fn inspect_in(&self, walk: &mut Inspection<'_>) -> InspectNode {
        let node = InspectNode::new(self.name()).with_tiling(self.tiling().to_string());
        let node = match self.state_info().values {
            0 => node,
            held => node.with_held_values(held),
        };
        self.add_inspect_children(node, walk)
    }

    /// Hand `visit` each producer this one pulls, with the role it plays. It is what
    /// [`add_inspect_children`](Self::add_inspect_children) lists by default. A producer with
    /// no input visits nothing.
    fn visit_input_producers(&self, _visit: &mut dyn FnMut(&str, &dyn TileProducer)) {}

    /// Walk subscribed inputs for execution. A cyclic fan-out stops at its recurrence
    /// edge and waits for access to an ordinary input.
    fn visit_chain_inputs(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        self.visit_input_producers(visit);
    }

    /// The data sources this producer reads its keys from, where it is a range over a source's
    /// domain: a dispatched run notifies the pipeline above it of what each source yields.
    /// Empty for every other producer.
    fn data_sources(&self) -> Vec<Arc<RwLock<dyn DataSourceDomainExtentImpl>>> {
        Vec::new()
    }

    /// The canonical subscription this forwarding reader exposes to the execution plan.
    fn shared_breaker(&self) -> Option<&crate::interpreter::dispatcher::BreakerHandle> {
        None
    }

    /// This producer as a pipeline breaker, where it is one.
    fn as_breaking(&self) -> Option<&dyn BreakingProducer> {
        None
    }

    /// The id of the cyclic fan-out this producer reads through a recurrence slot, where it is
    /// one: an operator inside that fan-out's store's cycle reads the store through it.
    fn recurrence_of(&self) -> Option<usize> {
        None
    }

    /// Visit the inputs as [`visit_input_producers`](Self::visit_input_producers) does, where
    /// every lock it takes can be taken at once. Answers `false` where one cannot, having visited
    /// none of the inputs behind it. A durable run's copy of a store's group visits through it,
    /// since the copy runs inside operations that hold other locks. The default visits through
    /// `visit_input_producers`, which takes no lock another thread holds in a producer that owns
    /// its inputs; a producer that shares an input overrides it.
    fn try_visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) -> bool {
        self.visit_input_producers(visit);
        true
    }

    /// The cyclic fan-out this producer reads through a reader slot, where it is one: a reader
    /// of that fan-out's store.
    fn store_read(&self) -> Option<StoreRead> {
        None
    }

    fn as_transaction_store(&self) -> Option<&crate::interpreter::commit_operator::CommitProducer> {
        None
    }
    /// The transaction state behind a cyclic store cell, for dispatcher control.
    fn as_transaction_store_mut(
        &mut self,
    ) -> Option<&mut crate::interpreter::commit_operator::CommitProducer> {
        None
    }

    /// The concrete induction store behind a cyclic store cell, where this is one.
    fn as_induction_store(
        &self,
    ) -> Option<&crate::interpreter::commit_operator::InductionStoreProducer> {
        None
    }

    /// The mutable induction state behind a cyclic store cell, where this is one.
    fn as_induction_store_mut(
        &mut self,
    ) -> Option<&mut crate::interpreter::commit_operator::InductionStoreProducer> {
        None
    }

    /// Have every operator inside this producer's cycle read again at its next pull
    /// ([`read_again_toward`]), where it is a store that holds its cycle. A loop's scope has them
    /// read again at the start of each round: the store's last step pulled the operators in pull
    /// mode there, before the round's pipelines took its position.
    fn read_cycle_again(&mut self) {}

    /// Read the input `input` (a role [`visit_input_producers`](Self::visit_input_producers)
    /// names) again at the next pull, where this producer caches what it read of it: a store's
    /// step, or a live source's arrivals, changed what that input answers. A no-op for a producer
    /// that caches nothing.
    fn read_again(&self, _input: &str) {}

    /// Where this producer is the drive of a loop run in rounds, the path of the position it emits
    /// next, the next its source delivers, from the outermost level down, and `None` once the
    /// source delivers no more; `None` for any other producer. A loop's scope runs a round per
    /// position the drive emits.
    fn next_position(&self) -> Option<Option<Vec<Value>>> {
        None
    }

    /// This producer as the drive of a loop, which a durable run restores ([`Drive`]), and `None`
    /// for any other producer.
    fn as_drive(&self) -> Option<&dyn Drive> {
        None
    }

    /// A message from a reader behind this producer's fan-out ([`ReaderEvent`]). A producer that
    /// takes none of them ignores it. A fan-out forwards each event from a slot to the producer it
    /// reads, and a `BreakerReader` forwards it to its breaker. A producer read
    /// without a fan-out receives none.
    fn reader_event(&self, _event: ReaderEvent<'_>) {}

    /// How a durable run treats this producer's releases ([`Holding`]).
    fn holding(&self) -> Holding {
        Holding::ByShape
    }

    /// Where this producer is a loop's drive, the target the entry in front of its source records
    /// a decided push at while the drive reads the source by pull, and `None` for any other
    /// producer ([`CompletionTarget`](crate::interpreter::dispatcher::CompletionTarget)).
    fn completes_through(&self) -> Option<crate::interpreter::dispatcher::CompletionTarget> {
        None
    }

    /// Take `cycle`, the handle on the cyclic fan-out whose input this producer is. A store
    /// keeps it to publish its snapshot and have its cycle read again while it steps itself as a
    /// pipeline breaker; every other producer ignores it. A cyclic fan-out calls this once, when
    /// its input is subscribed.
    fn enter_cycle(&mut self, _cycle: Cycle) {}

    /// Hook for adding any children to the InspectNode: by default, each producer
    /// [`visit_input_producers`](Self::visit_input_producers) visits, under its role.
    fn add_inspect_children(&self, node: InspectNode, walk: &mut Inspection<'_>) -> InspectNode {
        let mut children = Vec::new();
        self.visit_input_producers(&mut |role, input| {
            children.push((role.to_string(), input.inspect_in(walk)));
        });
        children
            .into_iter()
            .fold(node, |node, (role, child)| node.child(role, child))
    }
}

/// Values retained by one producer between pulls, excluding its inputs' retained state.
/// The unit is values, not bytes.
/// See `src/interpreter/design-operators.md`, "What a producer holds".
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ProducerStateInfo {
    /// The values held: a cached tile's cells ([`Tile::cell_count`]), an accumulator's, or a
    /// store's changelog entries, decided positions and seeds.
    pub values: usize,
}

impl ProducerStateInfo {
    /// `values` held.
    pub fn holding(values: usize) -> Self {
        ProducerStateInfo { values }
    }
}

/// Represents a step on a path through a Tile structure
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TilePathStep {
    /// A step into a specific field of a Record
    Record(SmolStr),
    /// A step into the codomain of a function
    Codomain,
}

#[cfg(test)]
pub(crate) mod test_helpers {
    use std::sync::PoisonError;

    use super::{Changes, Checkpointed, KeyedParts, Part};
    #[derive(Default)]
    pub(crate) struct SharedCounter<T>(std::sync::RwLock<T>);
    impl<T: Copy> SharedCounter<T> {
        pub(crate) fn new(value: T) -> Self {
            Self(std::sync::RwLock::new(value))
        }
        pub(crate) fn get(&self) -> T {
            *self.0.read().unwrap_or_else(PoisonError::into_inner)
        }
        pub(crate) fn set(&self, value: T) {
            *self.0.write().unwrap_or_else(PoisonError::into_inner) = value;
        }
        pub(crate) fn replace(&self, value: T) -> T {
            std::mem::replace(
                &mut *self.0.write().unwrap_or_else(PoisonError::into_inner),
                value,
            )
        }
    }

    #[cfg(test)]
    pub(crate) trait ReadInPipeline: TileProducer {
        fn read_in_pipeline(&mut self, guard: TileGuard) -> Tile {
            crate::interpreter::dispatcher::read_for_test(self, guard)
        }
    }
    #[cfg(test)]
    impl<P: TileProducer + ?Sized> ReadInPipeline for P {}

    #[cfg(test)]
    pub(crate) trait ConsumeInPipeline: super::Breaker {
        fn consume_in_pipeline(&self, input: super::InputId, guard: TileGuard) {
            if let Some(producer) = self.as_producer()
                && let Some(placement) = &producer.base().placement
            {
                placement.set(Some(crate::interpreter::dispatcher::PipelineId(0)));
            }
            crate::interpreter::dispatcher::in_pipeline_for_test(|| {
                self.consume_impl(input, guard)
            });
        }
    }
    impl<P: super::Breaker + ?Sized> ConsumeInPipeline for P {}

    /// Recover `into`, a breaker of `from`'s shape that has run nothing, from `from` as a durable
    /// run does: install every part of `from`, then release each input of `into` at the guard
    /// `from` released of the same input. A restore releases no input itself
    /// ([`Checkpointed::restore_parts`](super::Checkpointed::restore_parts)), so without the
    /// replay `into` would read again what `from` had already folded.
    pub(crate) fn recover(from: &dyn super::BreakingProducer, into: &dyn super::BreakingProducer) {
        into.restore_parts(&from.encode_unkeyed(), from.keyed_parts())
            .expect("the parts decode");
        let mut released = Vec::new();
        from.visit_input_producers(&mut |_, input| released.push(input.obsolete_guard()));
        let mut released = released.into_iter();
        into.visit_input_producers(&mut |role, input| {
            let guard = released
                .next()
                .unwrap_or_else(|| panic!("{role} is an input of the breaker recovered from"));
            if !guard.is_empty() {
                input.release(guard);
            }
        });
        assert!(
            released.next().is_none(),
            "the recovered breaker visits as many inputs as the one it recovers from"
        );
    }

    /// The first shared breaker on the chain under `producer`, `producer` included. The walk
    /// stops at it, so it never follows a cycle back through the breaker.
    pub(crate) fn first_breaker(
        producer: &dyn TileProducer,
    ) -> Option<crate::interpreter::dispatcher::BreakerHandle> {
        if let Some(handle) = producer.shared_breaker() {
            return Some(handle.clone());
        }
        let mut found = None;
        producer.visit_input_producers(&mut |_, input| {
            if found.is_none() {
                found = first_breaker(input);
            }
        });
        found
    }

    /// The drive an induction store's body reads: the first shared breaker on the body's chain.
    pub(crate) fn drive_of(
        store: &dyn TileProducer,
    ) -> crate::interpreter::dispatcher::BreakerHandle {
        let mut found = None;
        store.visit_input_producers(&mut |role, input| {
            if role == "body" {
                found = first_breaker(input);
            }
        });
        found.expect("the store's body reads its drive")
    }

    /// Have every breaker in the chain under `producer` consume its input whole, the breakers
    /// beneath it first, as the pipelines feeding them do before a reader reads them. A breaker
    /// reached through several readers consumes once per reader; a consume after its input is
    /// released whole reads nothing.
    pub(crate) fn consume_breakers(producer: &dyn TileProducer) {
        producer.visit_chain_inputs(&mut |_, input| consume_breakers(input));
        if let Some(breaker) = producer.as_breaking() {
            let whole = breaker.input_tiling(super::InputId::ONLY).universal_guard();
            breaker.consume_in_pipeline(super::InputId::ONLY, whole);
        }
    }

    pub(crate) trait Announce: super::Consumer {
        fn announce(&self, region: &Projection) {
            crate::interpreter::dispatcher::notify_for_test(self, region);
        }
    }
    #[cfg(test)]
    impl<C: super::Consumer + ?Sized> Announce for C {}

    use super::{
        InspectNode, Inspection, ProducerBase, Tile, TileGuard, TileOperator, TileProducer, Tiling,
    };
    use crate::interpreter::{ColumnValue, FunctionGuard, Predicate, Projection, Value};
    use bit_set::BitSet;
    use intervalsets::{Interval, IntervalSet};

    /// Push `breaker`'s work into the queues of `readers`, pipelines whose breakers read it with
    /// nothing between, as an [`Entry`](crate::interpreter::dispatcher::Entry) at the input of
    /// each does: the reader's input is the breaker itself, so its tiling is the breaker's.
    pub(crate) fn push_to(breaker: &mut dyn TileProducer, readers: &[usize]) {
        use crate::interpreter::dispatcher::{Entry, PipelineId};
        if readers.is_empty() {
            return;
        }
        let entries = readers
            .iter()
            .map(|&reader| Entry::new(PipelineId(reader), breaker.tiling().clone()))
            .collect();
        breaker
            .base_mut()
            .pushing_to(std::sync::Arc::new(Readers(entries)));
    }

    /// Wire a hand-built breaker before sharing it with the dispatcher and its readers.
    pub(crate) fn breaker_with_readers(
        mut breaker: impl super::BreakingProducer + 'static,
        readers: &[usize],
    ) -> crate::interpreter::dispatcher::BreakerHandle {
        push_to(&mut breaker, readers);
        std::sync::Arc::new(breaker)
    }

    /// The entries of the pipelines that read one breaker: a push reaches each.
    struct Readers(Vec<crate::interpreter::dispatcher::Entry>);

    impl crate::interpreter::Consumer for Readers {
        fn notify(
            &self,
            region: &Projection,
            landing: &mut crate::interpreter::dispatcher::Landing<'_>,
        ) {
            for entry in &self.0 {
                crate::interpreter::Consumer::notify(entry, region, landing);
            }
        }
    }

    /// Whether `CAMBRA_EVERY_CRASH_POINT=1` asks a crash test to try every crash point and every
    /// configuration rather than a sample: the in-process recovery test (`program_run_tests.rs`)
    /// and the command line's (`tests/it/durable_cli.rs`).
    pub(crate) fn every_crash_point() -> bool {
        std::env::var("CAMBRA_EVERY_CRASH_POINT").is_ok_and(|value| value == "1")
    }

    /// The last crash point through which [`crash_sample`] names every point.
    pub(crate) const EVERY_CRASH_POINT_THROUGH: usize = 8;

    /// The crash points a crash test tries, rising from 1 without end: every point through
    /// [`EVERY_CRASH_POINT_THROUGH`], then each point half again past the one before, or every
    /// point where `every` is set.
    pub(crate) fn crash_sample(every: bool) -> impl Iterator<Item = usize> {
        std::iter::successors(Some(1), move |&point: &usize| {
            Some(if every || point < EVERY_CRASH_POINT_THROUGH {
                point + 1
            } else {
                point + point.div_ceil(2)
            })
        })
    }

    /// The parts `changes` names as changed, the keys it names as removed, and whether the
    /// unkeyed part changed.
    ///
    /// # Panics
    ///
    /// Where `changes` is [`Changes::Every`].
    pub(crate) fn since(changes: &Changes) -> (&KeyedParts, &[Vec<u8>], bool) {
        let Changes::Since {
            changed,
            removed,
            unkeyed,
            ..
        } = changes
        else {
            panic!("a copy after the first answers what changed, not every part");
        };
        (changed, removed, *unkeyed)
    }

    /// The keys `changes` names as changed and as removed, decoded.
    pub(crate) fn changed_keys<K: serde::de::DeserializeOwned + std::hash::Hash + Eq>(
        changes: &Changes,
    ) -> (std::collections::HashSet<K>, std::collections::HashSet<K>) {
        let decoded = |keys: &[Vec<u8>]| {
            keys.iter()
                .map(|key| super::checkpoint::decode_key(key))
                .collect()
        };
        let (changed, removed, _) = since(changes);
        let changed: Vec<Vec<u8>> = changed.iter().map(|(key, _)| key.clone()).collect();
        (decoded(&changed), decoded(removed))
    }

    /// Every part of `breaker`: its unkeyed part, and each keyed part in the order of their keys.
    pub(crate) fn parts_of(breaker: &dyn Checkpointed) -> (Vec<u8>, KeyedParts) {
        let mut keyed = breaker.keyed_parts();
        keyed.sort();
        (breaker.encode_unkeyed(), keyed)
    }

    /// A breaker's parts as a durable run's records hold them, kept up to date by copies.
    pub(crate) struct Mirror {
        unkeyed: Vec<u8>,
        keyed: std::collections::BTreeMap<Vec<u8>, Vec<u8>>,
    }

    impl Mirror {
        /// Every part of `breaker` now.
        pub(crate) fn of(breaker: &dyn Checkpointed) -> Self {
            let (unkeyed, keyed) = parts_of(breaker);
            Self {
                unkeyed,
                keyed: keyed.into_iter().collect(),
            }
        }

        /// Copy `breaker` as a durable run does: take its changes and write the parts they name,
        /// or every part where they name every one. Answers the changes, with each key of a part
        /// the mirror held that a filter removed and the changes do not write again listed in
        /// `removed`.
        ///
        /// # Panics
        ///
        /// Where the parts held then differ from a fresh encoding of every part.
        pub(crate) fn copy(&mut self, breaker: &dyn Checkpointed) -> Changes {
            let mut changes = breaker.take_changes();
            let Changes::Since {
                changed,
                removed,
                removed_where,
                unkeyed: unkeyed_changed,
            } = &mut changes
            else {
                *self = Self::of(breaker);
                return changes;
            };
            let filtered: Vec<Vec<u8>> = self
                .keyed
                .keys()
                .filter(|key| removed_where.iter().any(|covers| covers(key)))
                .cloned()
                .collect();
            for key in filtered {
                self.keyed.remove(&key);
                if !changed.iter().any(|(changed, _)| *changed == key) {
                    removed.push(key);
                }
            }
            for key in removed.iter() {
                self.keyed.remove(key);
            }
            for (key, bytes) in changed.iter() {
                self.keyed.insert(key.clone(), bytes.clone());
            }
            if *unkeyed_changed {
                self.unkeyed = breaker.encode_unkeyed();
            }
            let (unkeyed, keyed) = parts_of(breaker);
            let fresh: std::collections::BTreeMap<Vec<u8>, Vec<u8>> = keyed.into_iter().collect();
            let same = |key: &Vec<u8>| match (fresh.get(key), self.keyed.get(key)) {
                (Some(fresh), Some(held)) => {
                    breaker.same_part(&Part::Key(key.clone()), fresh, held)
                }
                _ => false,
            };
            let differ: Vec<&Vec<u8>> = fresh
                .keys()
                .chain(self.keyed.keys())
                .filter(|key| !same(key))
                .collect();
            let unkeyed_same = breaker.same_part(&Part::Unkeyed, &self.unkeyed, &unkeyed);
            assert!(
                unkeyed_same && differ.is_empty(),
                "{}'s parts after a copy are a fresh encoding of every part: unkeyed part equal \
                 {}, keys differing {differ:?}",
                breaker.name(),
                unkeyed_same
            );
            changes
        }
    }

    /// The projection guard naming the keys `[first, last]` of the outermost collection.
    pub(crate) fn keys_between(first: u64, last: u64) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::intervals(
            IntervalSet::from(Interval::closed(Value::UInt(first), Value::UInt(last))),
        )))
    }

    /// `values` as a collection of integers keyed by position `0..`, stating `complete` of its
    /// whole domain or only of the positions it holds.
    pub(crate) fn ints_by_position(values: &[i64], complete: bool) -> Tile {
        let domain_predicate = match (complete, values.len()) {
            (true, _) => Predicate::True,
            (false, 0) => Predicate::False,
            (false, n) => Predicate::at_or_below(Value::UInt(n as u64 - 1)),
        };
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts((0..values.len() as u64).collect())),
            Box::new(Tile::Scalar(ColumnValue::Ints(values.to_vec()))),
            domain_predicate,
            BitSet::new(),
        )
    }

    /// The `(position, value)` entries of a collection of integers keyed by position, in key
    /// order, whatever order the tile holds them in. A row the tile marks deleted is not an
    /// entry, as it is to a consumer.
    pub(crate) fn int_entries(tile: &Tile) -> Vec<(u64, i64)> {
        let Tile::DataFunction {
            domain,
            codomain,
            deleted,
            ..
        } = tile
        else {
            panic!("a collection, got {tile:?}");
        };
        let (Tile::Scalar(ColumnValue::UInts(keys)), Tile::Scalar(ColumnValue::Ints(values))) =
            (domain.as_ref(), codomain.as_ref())
        else {
            panic!("positions to integers, got {tile:?}");
        };
        let mut entries: Vec<(u64, i64)> = keys
            .iter()
            .copied()
            .zip(values.iter().copied())
            .enumerate()
            .filter(|(row, _)| !deleted.contains(*row))
            .map(|(_, entry)| entry)
            .collect();
        entries.sort_unstable();
        entries
    }

    /// `k ⤇ j ⤇ Int`: the keys 0 and 1, each holding the positions 0 to 2 valued `10k + j`, every
    /// level stated complete, and its tiling. The input a test of a projection beneath the
    /// outermost keys pulls.
    pub(crate) fn two_levels_of_ints() -> (Tile, Tiling) {
        use crate::interpreter::{BaseType, Extent};
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::data_function(
                Extent::uint_range(3),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 3],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2, 0, 1, 2])),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![0, 1, 2, 10, 11, 12]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        (tile, tiling)
    }

    /// The guard naming the paths `(k, j)` of a two-level collection that `paths` admits, a
    /// predicate over `j` qualified by `k`.
    pub(crate) fn paths_guard(paths: Predicate) -> TileGuard {
        TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
            FunctionGuard::Domain(paths),
        ))))
    }

    /// Assert that the producer of each operator `make` builds, over two levels of keys, answers
    /// a pull at a projection of paths as the whole of its answer cut to it
    /// ([`assert_conforms`]): one path, and paths of two rows.
    pub(crate) fn assert_conforms_beneath(make: impl Fn() -> std::sync::Arc<dyn TileOperator>) {
        let point = |k: u64| Predicate::point(Value::UInt(k));
        for paths in [
            Predicate::qualified(point(0), point(1)),
            Predicate::qualified(point(0), point(2))
                .union(&Predicate::qualified(point(1), point(0))),
        ] {
            assert_conforms(
                || {
                    let op = make();
                    let guard = op.tiling().universal_guard();
                    op.clone().subscribe(
                        guard,
                        Box::new(|| {}),
                        &mut super::SubscribeContext::new(),
                    )
                },
                paths_guard(paths),
            );
        }
    }

    /// Assert that a producer answers a projection as the whole of its answer cut to it. `make`
    /// builds the same producer twice: one is pulled at `guard`, the other at the universal
    /// guard, and the second's tile is cut to `guard` and compared. Both are compacted and
    /// ordered by key where the keys are scalars, since a producer may order its rows as it likes.
    pub(crate) fn assert_conforms(make: impl Fn() -> Box<dyn TileProducer>, guard: TileGuard) {
        let normal = |mut tile: Tile| {
            tile.compact();
            // Pairs and other record keys keep the order the producer gave them.
            match &tile {
                Tile::DataFunction { domain, .. }
                    if matches!(domain.as_ref(), Tile::Record { .. }) =>
                {
                    tile
                }
                _ => crate::interpreter::sort_function_by_domain(tile),
            }
        };
        let mut projected = make();
        let answer = normal(projected.read_in_pipeline(guard.clone()));
        let mut whole = make();
        let mut expected = whole.read_in_pipeline(whole.tiling().universal_guard());
        expected.restrict_to(
            &Projection::of(&guard).expect("assert_conforms takes a projection guard"),
            whole.tiling(),
        );
        assert_eq!(
            answer,
            normal(expected),
            "a pull at {guard:?} is the whole answer cut to it"
        );
    }

    /// A [`TileProducer`] that **conforms to projection**: it answers a fixed tile minus what
    /// has been released, cut to the projection guard it is pulled with. It logs every
    /// projection and every release it receives, which is how a test sees the guard an
    /// operator restated for its input.
    ///
    /// Pull it after releasing, never over a region already pulled and kept: the double is
    /// itself held to the completeness contract.
    pub(crate) struct ProjectionSpy {
        pub(crate) base: ProducerBase,
        pub(crate) tile: Tile,
        /// The tile it answers from instead of `tile`, which a test rewrites between pulls to
        /// grow its input.
        script: Option<std::sync::Arc<std::sync::RwLock<Tile>>>,
        pub(crate) pulled: GuardLog,
        pub(crate) released: GuardLog,
        /// The levels it restates, every level unless a test narrows it.
        pub(crate) restates: crate::interpreter::Restates,
    }

    /// The two logs of a [`ProjectionSpy`]: the projection guards it was pulled with, and the
    /// guards released to it.
    pub(crate) type GuardLog = std::sync::Arc<std::sync::RwLock<Vec<TileGuard>>>;

    impl ProjectionSpy {
        pub(crate) fn new(tile: Tile, tiling: Tiling) -> (Self, GuardLog, GuardLog) {
            let pulled = GuardLog::default();
            let released = GuardLog::default();
            (
                Self {
                    base: ProducerBase::unowned(Self::alloc_id(), &tiling),
                    tile,
                    script: None,
                    pulled: pulled.clone(),
                    released: released.clone(),
                    restates: crate::interpreter::Restates::Every,
                },
                pulled,
                released,
            )
        }

        /// A spy that answers what the returned cell holds, which a test rewrites between pulls to
        /// grow the input.
        pub(crate) fn scripted(
            tile: Tile,
            tiling: Tiling,
        ) -> (Self, std::sync::Arc<std::sync::RwLock<Tile>>) {
            let (mut spy, _, _) = Self::new(tile.clone(), tiling);
            let cell = std::sync::Arc::new(std::sync::RwLock::new(tile));
            spy.script = Some(cell.clone());
            (spy, cell)
        }
    }

    impl TileProducer for ProjectionSpy {
        impl_producer_base!();

        fn add_inspect_children(
            &self,
            node: InspectNode,
            _walk: &mut Inspection<'_>,
        ) -> InspectNode {
            node
        }

        fn restates(&self) -> crate::interpreter::Restates {
            use crate::interpreter::Restates;
            match &self.restates {
                Restates::Outermost => Restates::Outermost,
                Restates::Above(level) => Restates::Above(*level),
                Restates::Every => Restates::Every,
            }
        }

        fn get_impl(&self, projection_guard: TileGuard) -> Tile {
            self.pulled
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .push(projection_guard.clone());
            let mut tile = match &self.script {
                Some(script) => script
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .clone(),
                None => self.tile.clone(),
            };
            tile.remove_guarded(self.obsolete_guard().clone());
            tile.compact();
            let projection = projection_guard.projection_for(self);
            tile.restrict_to(&projection, self.tiling());
            tile
        }

        fn release_impl(&self, obsolete_guard: TileGuard) {
            self.released
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .push(obsolete_guard);
        }
    }

    /// An operator over a fixed tile whose producers are [`ProjectionSpy`]s sharing one pair of
    /// logs, so a test can build a fan-out or a memo over it and read what reaches the input.
    pub(crate) struct ProjectionSpyOp {
        tile: Tile,
        tiling: Tiling,
        pulled: GuardLog,
        released: GuardLog,
    }

    impl ProjectionSpyOp {
        pub(crate) fn new(tile: Tile, tiling: Tiling) -> (Self, GuardLog, GuardLog) {
            let (pulled, released) = (GuardLog::default(), GuardLog::default());
            (
                Self {
                    tile,
                    tiling,
                    pulled: pulled.clone(),
                    released: released.clone(),
                },
                pulled,
                released,
            )
        }
    }

    impl TileOperator for ProjectionSpyOp {
        // A test double holds no operator, and no session walks one.
        fn visit_inputs(&self, _visit: &mut dyn FnMut(super::InputEdgeSpec<'_>)) {}

        fn tiling(&self) -> &Tiling {
            &self.tiling
        }

        fn subscribe(
            self: std::sync::Arc<Self>,
            _intent_guard: TileGuard,
            _consumer: Box<dyn super::Consumer>,
            _cx: &mut super::SubscribeContext,
        ) -> Box<dyn TileProducer> {
            let (mut spy, _, _) = ProjectionSpy::new(self.tile.clone(), self.tiling.clone());
            spy.pulled = self.pulled.clone();
            spy.released = self.released.clone();
            Box::new(spy)
        }
    }

    /// A test helper TileProducer that returns a pre-determined tile.
    /// Useful for testing TileOperators by injecting tiles directly.
    pub(crate) struct TestTileProducer {
        pub(crate) base: ProducerBase,
        pub(crate) tile: Tile,
    }

    impl TestTileProducer {
        pub(crate) fn new(tile: Tile, tiling: Tiling) -> Self {
            Self {
                base: ProducerBase::unowned(Self::alloc_id(), &tiling),
                tile,
            }
        }
    }

    /// A collection of `Int` keyed by `keys`, each key holding its own value, with `decided`
    /// stated complete.
    pub(crate) fn int_column(keys: Vec<u64>, decided: Predicate) -> Tile {
        let values = keys.iter().map(|&key| key as i64).collect();
        Tile::data_function(
            Tile::from_uints(keys),
            Box::new(Tile::Scalar(ColumnValue::Ints(values))),
            decided,
            BitSet::new(),
        )
    }

    /// A [`TileProducer`] that answers each pull with the tile its shared cell holds, cut to
    /// the projection and minus what has been released to it, so a test can change its input
    /// between pulls. What a producer states on one pull
    /// constrains what it may answer on the next (`src/interpreter/design-operators.md`,
    /// "The completeness contract"), which a fixed tile cannot exercise.
    pub(crate) struct ScriptedProducer {
        pub(crate) base: ProducerBase,
        pub(crate) tile: std::sync::Arc<std::sync::RwLock<Tile>>,
    }

    impl ScriptedProducer {
        /// The producer, and the cell a test writes the next pull's answer into.
        pub(crate) fn new(
            tile: Tile,
            tiling: Tiling,
        ) -> (Self, std::sync::Arc<std::sync::RwLock<Tile>>) {
            let cell = std::sync::Arc::new(std::sync::RwLock::new(tile));
            let producer = Self {
                base: ProducerBase::unowned(Self::alloc_id(), &tiling),
                tile: cell.clone(),
            };
            (producer, cell)
        }
    }

    impl TileProducer for ScriptedProducer {
        impl_producer_base!();

        fn add_inspect_children(
            &self,
            node: InspectNode,
            _walk: &mut Inspection<'_>,
        ) -> InspectNode {
            node
        }

        fn get_impl(&self, projection_guard: TileGuard) -> Tile {
            let mut tile = self
                .tile
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .clone();
            tile.remove_guarded(self.obsolete_guard().clone());
            tile.compact();
            let projection = projection_guard.projection("ScriptedProducer");
            tile.restrict_to(&projection, self.tiling());
            tile
        }

        fn release_impl(&self, _obsolete_guard: TileGuard) {}
    }

    /// An operator whose producer is a [`ScriptedProducer`] over a cell the test keeps, so a
    /// test can feed a growing input through a real consumer. The producer answers the cell
    /// minus what has been released to it.
    pub(crate) struct ScriptedOp {
        cell: std::sync::Arc<std::sync::RwLock<Tile>>,
        tiling: Tiling,
    }

    impl ScriptedOp {
        pub(crate) fn new(
            tile: Tile,
            tiling: Tiling,
        ) -> (Self, std::sync::Arc<std::sync::RwLock<Tile>>) {
            let cell = std::sync::Arc::new(std::sync::RwLock::new(tile));
            (
                Self {
                    cell: cell.clone(),
                    tiling,
                },
                cell,
            )
        }
    }

    impl TileOperator for ScriptedOp {
        // A test double holds no operator, and no session walks one.
        fn visit_inputs(&self, _visit: &mut dyn FnMut(super::InputEdgeSpec<'_>)) {}

        fn tiling(&self) -> &Tiling {
            &self.tiling
        }

        fn subscribe(
            self: std::sync::Arc<Self>,
            _intent_guard: TileGuard,
            _consumer: Box<dyn super::Consumer>,
            _cx: &mut super::SubscribeContext,
        ) -> Box<dyn TileProducer> {
            Box::new(ScriptedProducer {
                base: ProducerBase::unowned(ScriptedProducer::alloc_id(), &self.tiling),
                tile: self.cell.clone(),
            })
        }
    }

    /// A consumer that logs the region of each notification it receives.
    pub(crate) struct RegionLog {
        regions: std::sync::Arc<std::sync::RwLock<Vec<Projection>>>,
    }

    impl RegionLog {
        pub(crate) fn new() -> (Self, std::sync::Arc<std::sync::RwLock<Vec<Projection>>>) {
            let regions = std::sync::Arc::new(std::sync::RwLock::new(Vec::new()));
            (
                Self {
                    regions: regions.clone(),
                },
                regions,
            )
        }
    }

    impl super::Consumer for RegionLog {
        fn notify(&self, region: &Projection, _: &mut crate::interpreter::dispatcher::Landing<'_>) {
            self.regions
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .push(region.clone());
        }
    }

    /// The consumer a [`NotifyingOp`] was subscribed with, which a test notifies through.
    pub(crate) type InputConsumer =
        std::sync::Arc<std::sync::RwLock<Option<crate::interpreter::SharedConsumer>>>;

    /// The consumer `consumer` holds, cloned out so no lock is held while it is notified.
    pub(crate) fn subscribed(consumer: &InputConsumer) -> crate::interpreter::SharedConsumer {
        consumer
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
            .expect("the operator was subscribed")
    }

    /// An operator over a fixed tile that keeps the consumer it is subscribed with, so a test
    /// notifies an operator above it from where the operator's input would.
    pub(crate) struct NotifyingOp {
        pub(crate) pushed_keys: bool,
        tile: Tile,
        tiling: Tiling,
        consumer: InputConsumer,
        script: Option<std::sync::Arc<std::sync::RwLock<Tile>>>,
        pulled: GuardLog,
    }

    impl NotifyingOp {
        pub(crate) fn new(tile: Tile, tiling: Tiling) -> (Self, InputConsumer) {
            let consumer = InputConsumer::default();
            (
                Self {
                    pushed_keys: false,
                    tile,
                    tiling,
                    consumer: consumer.clone(),
                    script: None,
                    pulled: GuardLog::default(),
                },
                consumer,
            )
        }

        /// An operator whose producer answers what the returned cell holds, cut to the guard it
        /// is pulled with, so a test grows its input between pulls, and the log of the guards
        /// it was pulled with.
        pub(crate) fn scripted(
            tile: Tile,
            tiling: Tiling,
        ) -> (
            Self,
            InputConsumer,
            std::sync::Arc<std::sync::RwLock<Tile>>,
            GuardLog,
        ) {
            let (mut op, consumer) = Self::new(tile.clone(), tiling);
            let cell = std::sync::Arc::new(std::sync::RwLock::new(tile));
            op.script = Some(cell.clone());
            let pulled = op.pulled.clone();
            (op, consumer, cell, pulled)
        }
    }

    impl TileOperator for NotifyingOp {
        // A test double holds no operator, and no session walks one.
        fn visit_inputs(&self, _visit: &mut dyn FnMut(super::InputEdgeSpec<'_>)) {}

        fn tiling(&self) -> &Tiling {
            &self.tiling
        }

        fn keys_arrive_by_push(&self) -> bool {
            self.pushed_keys
        }

        fn subscribe(
            self: std::sync::Arc<Self>,
            _intent_guard: TileGuard,
            consumer: Box<dyn super::Consumer>,
            _cx: &mut super::SubscribeContext,
        ) -> Box<dyn TileProducer> {
            *self
                .consumer
                .write()
                .unwrap_or_else(PoisonError::into_inner) = Some(consumer.into());
            let (mut spy, _, _) = ProjectionSpy::new(self.tile.clone(), self.tiling.clone());
            spy.script = self.script.clone();
            spy.pulled = self.pulled.clone();
            Box::new(spy)
        }
    }

    /// Notify through the consumer a [`NotifyingOp`] was subscribed with.
    pub(crate) fn notify_input(consumer: &InputConsumer, arrived: &Projection) {
        crate::interpreter::dispatcher::notify_for_test(&*subscribed(consumer), arrived);
    }

    /// A store's parts are collections held to the contract like any other: a decided set
    /// stated `True` that gains a position has added a key beneath a complete path. The same
    /// growth under a statement naming only what is decided passes.
    #[test]
    fn a_store_part_growing_beneath_its_own_statement_is_reported() {
        use crate::interpreter::commit_operator::{CommitEngine, full_store_tiling};
        use crate::interpreter::operator_conversion::store_key;
        use crate::interpreter::{BaseType, Extent, FunctionGuard, Position, Predicate, Value};
        use std::collections::HashMap;
        let tiling = full_store_tiling(
            Extent::Base(BaseType::UInt),
            HashMap::from([("acc".into(), Tiling::cells(Extent::Base(BaseType::Int)))]),
        );
        let mut engine = CommitEngine::unopened();
        let step = |engine: &mut CommitEngine, p: u64| {
            let writes = HashMap::from([(
                store_key(&crate::ccl::Label::new("acc")),
                Value::Int(p as i64),
            )]);
            engine.step(Position::new(Value::UInt(p)), Some(writes));
            engine.render_full_store_tile(&tiling)
        };
        let last = step(&mut engine, 0);
        let result = step(&mut engine, 1);
        let released = TileGuard::Function(FunctionGuard::Domain(Predicate::False));
        assert_eq!(
            super::completeness_violation("honest", &last, &result, &released),
            None
        );

        let claim_all = |mut tile: Tile| {
            if let Tile::Store { decided, .. } = &mut tile
                && let Tile::DataFunction {
                    domain_predicate, ..
                } = &mut **decided
            {
                *domain_predicate = Predicate::True;
            }
            tile
        };
        let message = super::completeness_violation(
            "claims_all",
            &claim_all(last.clone()),
            &claim_all(result.clone()),
            &released,
        )
        .expect("a decided set stated whole while it grows is reported");
        assert!(
            message.contains("#decided")
                && message.contains("beneath a path it had called complete"),
            "{message}"
        );
    }

    /// A value in a record's field filled in beneath a key already called complete is an
    /// addition beneath a complete path, which the completeness contract forbids.
    #[test]
    fn a_record_field_filled_beneath_a_complete_key_is_reported() {
        use crate::interpreter::{ColumnValue, Predicate};
        use bit_set::BitSet;
        use std::collections::HashMap;
        let with_n = |n: Tile| {
            // Built directly rather than through `Tile::data_function`, which a tile holding
            // a complete key with an empty field need not pass: this is the check's input.
            Tile::DataFunction {
                row_starts: vec![0],
                domain: Box::new(Tile::Scalar(ColumnValue::UInts(vec![0]))),
                codomain: Box::new(Tile::record(HashMap::from([
                    ("n".into(), n),
                    (
                        "xs".into(),
                        Tile::grouped(
                            vec![0],
                            Tile::Scalar(ColumnValue::UInts(vec![])),
                            Box::new(Tile::Scalar(ColumnValue::UInts(vec![]))),
                            Predicate::False,
                            BitSet::new(),
                        ),
                    ),
                ]))),
                domain_predicate: Predicate::True,
                deleted: BitSet::new(),
                keys_follow_beneath: crate::interpreter::tiling::KeysFollow::Unstated,
            }
        };
        let last = with_n(Tile::Scalar(ColumnValue::Ints(vec![])));
        let result = with_n(Tile::Scalar(ColumnValue::Ints(vec![5])));
        let violation = super::completeness_violation(
            "a_record_field",
            &last,
            &result,
            &TileGuard::Function(FunctionGuard::Domain(Predicate::False)),
        )
        .expect("an addition beneath a complete key is reported");
        assert!(
            violation.contains("beneath a path it had called complete"),
            "{violation}"
        );
    }

    /// A stream of `0..8` whose answer holds the keys `from..=to` and states `stated` complete.
    fn answered(from: u64, to: u64, stated: (u64, u64)) -> (Tile, Tiling) {
        use crate::interpreter::{BaseType, ColumnValue, Extent, Predicate, Value};
        use bit_set::BitSet;
        let region = |first: u64, last: u64| {
            Predicate::intervals(IntervalSet::from(Interval::closed(
                Value::UInt(first),
                Value::UInt(last),
            )))
        };
        let tile = Tile::data_function(
            Tile::from_uints((from..=to).collect()),
            Box::new(Tile::Scalar(ColumnValue::Ints(
                (from..=to).map(|key| key as i64).collect(),
            ))),
            region(stated.0, stated.1),
            BitSet::new(),
        );
        let tiling = Tiling::data_function(
            Extent::uint_range(8),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        (tile, tiling)
    }

    /// A level whose keys follow the level beneath is complete once the level beneath is, so a
    /// later answer holding a key the level did not hold breaks the earlier statement.
    #[test]
    fn a_key_added_after_a_following_level_was_complete_is_reported() {
        use crate::interpreter::{ColumnValue, Predicate};
        use bit_set::BitSet;
        // Outer keys `outer`, each holding one inner key, the inner level complete.
        let groups = |outer: Vec<u64>| Tile::DataFunction {
            row_starts: vec![0],
            domain: Box::new(Tile::Scalar(ColumnValue::UInts(outer.clone()))),
            codomain: Box::new(Tile::DataFunction {
                row_starts: (0..outer.len()).collect(),
                domain: Box::new(Tile::Scalar(ColumnValue::UInts(outer.clone()))),
                codomain: Box::new(Tile::Scalar(ColumnValue::Ints(
                    outer.iter().map(|&v| v as i64).collect(),
                ))),
                domain_predicate: Predicate::True,
                deleted: BitSet::new(),
                keys_follow_beneath: crate::interpreter::tiling::KeysFollow::Unstated,
            }),
            domain_predicate: Predicate::False,
            deleted: BitSet::new(),
            keys_follow_beneath: crate::interpreter::tiling::KeysFollow::Follows,
        };
        let violation = super::completeness_violation(
            "groups",
            &groups(vec![0]),
            &groups(vec![0, 1]),
            &TileGuard::Function(FunctionGuard::Domain(Predicate::False)),
        );
        let violation = violation.expect("a key beneath a complete level is reported");
        assert!(
            violation.contains("beneath a path it had called complete"),
            "{violation}"
        );
    }

    /// A producer pulled at one region after another keeps what it stated of each: a pull of a
    /// disjoint region between two pulls of the first withdraws nothing, and answering the first
    /// again as it did passes.
    #[test]
    fn a_producer_asked_for_two_regions_in_turn_may_repeat_its_first_answer() {
        use crate::interpreter::tile_operators::test_helpers::{ScriptedProducer, keys_between};
        let (first, tiling) = answered(0, 3, (0, 3));
        let (producer, answer) = ScriptedProducer::new(first.clone(), tiling);
        producer.get(keys_between(0, 3));
        *answer.write().unwrap_or_else(PoisonError::into_inner) = answered(4, 7, (4, 7)).0;
        producer.get(keys_between(4, 7));
        *answer.write().unwrap_or_else(PoisonError::into_inner) = first;
        producer.get(keys_between(0, 3));
    }

    /// An input that states a region complete, answers a pull of another region, and then
    /// retracts the first when it is pulled there again has broken the contract, though the
    /// pull before the retraction was at the other region.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "withdrew completion")]
    fn a_producer_that_retracts_a_region_after_a_pull_of_another_is_reported() {
        use crate::interpreter::tile_operators::test_helpers::{ScriptedProducer, keys_between};
        let (first, tiling) = answered(0, 3, (0, 3));
        let (producer, answer) = ScriptedProducer::new(first, tiling);
        producer.get(keys_between(0, 3));
        *answer.write().unwrap_or_else(PoisonError::into_inner) = answered(4, 7, (4, 7)).0;
        producer.get(keys_between(4, 7));
        *answer.write().unwrap_or_else(PoisonError::into_inner) = answered(0, 3, (0, 1)).0;
        producer.get(keys_between(0, 3));
    }

    #[test]
    fn a_release_of_other_keys_does_not_wait_for_an_in_flight_read() {
        use std::sync::{
            Mutex, RwLock,
            atomic::{AtomicBool, Ordering},
            mpsc,
        };
        use std::time::Duration;

        struct PausedSnapshot {
            base: ProducerBase,
            tile: RwLock<Tile>,
            pause_next_read: AtomicBool,
            entered: mpsc::Sender<()>,
            released: Mutex<mpsc::Receiver<()>>,
        }
        impl TileProducer for PausedSnapshot {
            impl_producer_base!();
            fn get_impl(&self, guard: TileGuard) -> Tile {
                let tile = guard
                    .projection_for(self)
                    .apply(&*self.tile.read().unwrap(), self.tiling());
                if self.pause_next_read.swap(false, Ordering::SeqCst) {
                    self.entered.send(()).unwrap();
                    self.released
                        .lock()
                        .unwrap()
                        .recv_timeout(Duration::from_secs(10))
                        .expect("releasing another key must not wait for this read");
                }
                tile
            }
            fn release_impl(&self, guard: TileGuard) {
                let mut tile = self.tile.write().unwrap();
                tile.remove_guarded(guard);
                tile.compact();
            }
        }

        let tiling = Tiling::data_function(
            crate::interpreter::Extent::uint_range(2),
            Tiling::cells(crate::interpreter::Extent::Base(
                crate::interpreter::BaseType::Int,
            )),
        );
        let (entered, started) = mpsc::channel();
        let (finished, released) = mpsc::channel();
        let producer = PausedSnapshot {
            base: ProducerBase::unowned(PausedSnapshot::alloc_id(), &tiling),
            tile: RwLock::new(int_column(vec![0, 1], Predicate::True)),
            pause_next_read: AtomicBool::new(true),
            entered,
            released: Mutex::new(released),
        };
        let first = keys_between(0, 0);
        let second = keys_between(1, 1);
        std::thread::scope(|scope| {
            let reader = scope.spawn(|| producer.get(first));
            started.recv_timeout(Duration::from_secs(10)).unwrap();
            let reclaimer = scope.spawn(|| {
                producer.release(second.clone());
                finished.send(()).unwrap();
            });
            reclaimer.join().unwrap();
            let answer = reader.join().unwrap();
            let Tile::DataFunction { domain, .. } = answer else {
                panic!("a collection snapshot")
            };
            assert_eq!(domain, Box::new(Tile::Scalar(ColumnValue::UInts(vec![0]))));
        });
        assert!(producer.obsolete_guard().subsumes(&second));
        assert!(!producer.tile.read().unwrap().contains_guarded(&second));
    }

    /// Assert that a producer's release replays: what its inputs receive is a function of the
    /// release alone, not of what the producer read. `make` builds the producer over inputs that
    /// log what they are released, one log per input. One instance reads everything and is
    /// released what it answered ([`Tile::to_guard`]); a fresh one is released the same guard
    /// without reading. Both must hand their inputs the same guards. Returns the logs of the
    /// instance that read, for the caller to assert on.
    pub(crate) fn assert_release_replays(
        make: impl Fn() -> (Box<dyn TileProducer>, Vec<GuardLog>),
    ) -> Vec<Vec<TileGuard>> {
        let logged = |logs: &[GuardLog]| -> Vec<Vec<TileGuard>> {
            logs.iter()
                .map(|log| log.read().unwrap_or_else(PoisonError::into_inner).clone())
                .collect()
        };
        let (mut read, read_logs) = make();
        let answer = read.read_in_pipeline(read.tiling().universal_guard());
        let guard = answer.to_guard();
        read.release(guard.clone());
        let (fresh, fresh_logs) = make();
        fresh.release(guard.clone());
        let read_released = logged(&read_logs);
        assert_eq!(
            read_released,
            logged(&fresh_logs),
            "a release of {guard:?} reaches the inputs differently after a read of {answer:?}"
        );
        read_released
    }

    /// A [`TileProducer`] that answers with a fixed tile, less what it has been released, and
    /// records every release guard it is handed, for asserting that a release *propagates*.
    pub(crate) struct ReleaseSpy {
        pub(crate) base: ProducerBase,
        pub(crate) tile: Tile,
        pub(crate) released: std::sync::Arc<std::sync::RwLock<Vec<TileGuard>>>,
    }

    impl ReleaseSpy {
        pub(crate) fn new(
            tile: Tile,
            tiling: Tiling,
        ) -> (Self, std::sync::Arc<std::sync::RwLock<Vec<TileGuard>>>) {
            let released = std::sync::Arc::new(std::sync::RwLock::new(Vec::new()));
            (
                Self {
                    base: ProducerBase::unowned(Self::alloc_id(), &tiling),
                    tile,
                    released: released.clone(),
                },
                released,
            )
        }
    }

    impl TileProducer for ReleaseSpy {
        impl_producer_base!();

        fn add_inspect_children(
            &self,
            node: InspectNode,
            _walk: &mut Inspection<'_>,
        ) -> InspectNode {
            node
        }

        fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
            self.tile.clone()
        }

        fn release_impl(&self, obsolete_guard: TileGuard) {
            self.released
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .push(obsolete_guard);
        }
    }

    impl TileProducer for TestTileProducer {
        impl_producer_base!();

        fn add_inspect_children(
            &self,
            node: InspectNode,
            _walk: &mut Inspection<'_>,
        ) -> InspectNode {
            node
        }

        fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
            self.tile.clone()
        }

        fn release_impl(&self, _obsolete_guard: TileGuard) {}
    }

    /// A [`TileProducer`] that **honors** the release contract: it answers with a
    /// fixed tile minus everything released so far, and logs each guard handed to
    /// it.
    ///
    /// Use this over [`ReleaseSpy`] whenever a test pulls again *after* releasing.
    /// A double that re-answers released rows is itself the contract violation, so
    /// the assertion in [`TileProducer::get`] fires on the double before the
    /// behavior under test is ever reached.
    pub(crate) struct QuietSpy {
        pub(crate) base: ProducerBase,
        pub(crate) tile: Tile,
        pub(crate) released: std::sync::Arc<std::sync::RwLock<Vec<TileGuard>>>,
    }

    impl QuietSpy {
        pub(crate) fn new(
            tile: Tile,
            tiling: Tiling,
        ) -> (Self, std::sync::Arc<std::sync::RwLock<Vec<TileGuard>>>) {
            let released = std::sync::Arc::new(std::sync::RwLock::new(Vec::new()));
            (
                Self {
                    base: ProducerBase::unowned(Self::alloc_id(), &tiling),
                    tile,
                    released: released.clone(),
                },
                released,
            )
        }
    }

    impl TileProducer for QuietSpy {
        impl_producer_base!();

        fn add_inspect_children(
            &self,
            node: InspectNode,
            _walk: &mut Inspection<'_>,
        ) -> InspectNode {
            node
        }

        fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
            let mut tile = self.tile.clone();
            tile.remove_guarded(self.obsolete_guard().clone());
            tile.compact();
            tile
        }

        fn release_impl(&self, obsolete_guard: TileGuard) {
            self.released
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .push(obsolete_guard);
        }
    }
}

#[cfg(test)]
mod tests {
    #[cfg(debug_assertions)]
    use super::test_helpers::ReadInPipeline as _;
    use super::{
        Consumer, InputEdgeSpec, OperatorBase, ProducerBase, SubscribeContext, Tile, TileGuard,
        TileOperator, TileProducer, Tiling,
    };
    use crate::interpreter::{Extent, types::BaseType, types::ColumnValue};

    fn int_tiling() -> Tiling {
        Tiling::cells(Extent::Base(BaseType::Int))
    }

    /// An answer that drops a row it neither states complete nor withholds is refused, in every
    /// build: no release would ever name the row.
    #[test]
    #[should_panic(expected = "neither states complete")]
    fn compact_answer_refuses_an_unstated_unreleased_deleted_row() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let mut answer = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::from_ints(vec![10, 11])),
            crate::interpreter::Predicate::False,
            bit_set::BitSet::from_iter([1]),
        );
        super::compact_answer(&mut answer, || tiling.empty_guard());
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "beyond authorized")]
    fn a_forwarding_override_may_not_report_a_release_its_reader_never_made() {
        struct Overreport {
            base: ProducerBase,
        }
        impl TileProducer for Overreport {
            impl_producer_base!();
            fn get_impl(&self, _: TileGuard) -> Tile {
                unreachable!()
            }
            fn forward_release(&self, _: TileGuard) {}
            fn obsolete_guard(&self) -> TileGuard {
                self.tiling().universal_guard()
            }
            fn release_impl(&self, _: TileGuard) {
                unreachable!()
            }
        }
        let reader = Overreport {
            base: ProducerBase::unowned(0, &int_tiling()),
        };
        reader.release(reader.tiling().empty_guard());
    }

    #[test]
    fn concurrent_reads_of_different_keys_can_restate_the_same_level_complete() {
        use super::{overlapping_violation, test_helpers::int_column};
        use crate::interpreter::Predicate;
        // A broad read includes 0 and 1; the narrow read returns only the value at 1.
        // Both carry the level's closure and both agree on the value they share.
        let broad = int_column(vec![0, 1], Predicate::True);
        let narrow = int_column(vec![1], Predicate::True);
        let tiling = Tiling::data_function(Extent::uint_range(2), int_tiling());
        let release = tiling.empty_guard();
        let mut common = broad.clone();
        let narrow_region = crate::interpreter::Projection::admitting(Predicate::point(
            crate::interpreter::Value::UInt(1),
        ));
        common.restrict_to(&narrow_region, &tiling);
        assert!(
            overlapping_violation("partial", (&common, &release), (&narrow, &release)).is_none()
        );
        assert!(
            overlapping_violation("same request", (&broad, &release), (&narrow, &release))
                .is_some()
        );
        assert!(
            overlapping_violation(
                "released",
                (&broad, &release),
                (&narrow, &tiling.universal_guard())
            )
            .is_none()
        );
        assert!(
            overlapping_violation(
                "unreleased absence",
                (&broad, &tiling.universal_guard()),
                (&narrow, &release)
            )
            .is_some()
        );
    }

    #[cfg(debug_assertions)]
    #[rstest_log::rstest]
    #[case::agree(false)]
    #[case::disagree(true)]
    fn overlapping_pulls_check_their_final_value(
        #[case] disagree: bool,
        #[values(false, true)] nested: bool,
    ) {
        use crate::interpreter::{CurryLevel, Predicate, Projection, Value};
        use std::sync::{
            Barrier,
            atomic::{AtomicUsize, Ordering},
        };
        fn row(k: u64, value: Tile) -> Tile {
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![k])),
                Box::new(value),
                Predicate::True,
                Default::default(),
            )
        }
        struct Overlap {
            base: ProducerBase,
            entered: AtomicUsize,
            both: Barrier,
            disagree: bool,
            nested: bool,
        }
        impl TileProducer for Overlap {
            impl_producer_base!();
            fn get_impl(&self, _: TileGuard) -> Tile {
                let call = self.entered.fetch_add(1, Ordering::SeqCst);
                self.both.wait();
                let value = Tile::Scalar(ColumnValue::Ints(vec![if self.disagree {
                    call as i64
                } else {
                    1
                }]));
                if self.nested {
                    row(
                        7,
                        Tile::record(
                            [
                                ("id".into(), Tile::Scalar(ColumnValue::Ints(vec![7]))),
                                ("history".into(), row(3, value)),
                            ]
                            .into(),
                        ),
                    )
                } else {
                    value
                }
            }
            fn release_impl(&self, _: TileGuard) {}
        }
        let (tiling, projection) = if nested {
            let keyed = |v| Tiling::data_function(Extent::uint_range(16), v);
            let tiling = keyed(Tiling::Record(
                [
                    ("id".into(), int_tiling()),
                    ("history".into(), keyed(int_tiling())),
                ]
                .into(),
            ));
            let history = Projection::of_field(
                "history",
                Projection::admitting(Predicate::point(Value::UInt(3))),
            );
            (
                tiling,
                Projection::within(
                    CurryLevel::OUTERMOST,
                    Predicate::point(Value::UInt(7)),
                    history,
                ),
            )
        } else {
            (int_tiling(), Projection::Everything)
        };
        let producer = Overlap {
            base: ProducerBase::unowned(Overlap::alloc_id(), &tiling),
            entered: AtomicUsize::new(0),
            both: Barrier::new(2),
            disagree,
            nested,
        };
        let pull = || {
            super::super::dispatcher::in_pipeline_for_test(|| {
                producer.get(projection.guard(&tiling))
            })
        };
        let panic = std::thread::scope(|s| {
            let one = s.spawn(pull);
            let two = s.spawn(pull);
            [one.join(), two.join()]
                .into_iter()
                .filter_map(Result::err)
                .collect::<Vec<_>>()
        });
        assert_eq!(panic.len(), usize::from(disagree));
        if let Some(err) = panic.first() {
            assert!(
                err.downcast_ref::<String>()
                    .unwrap()
                    .contains("incompatible completed values")
            );
        }
    }

    #[cfg(debug_assertions)]
    #[rstest_log::rstest]
    fn overlapping_pulls_check_their_final_tag(#[values(false, true)] disagree: bool) {
        use std::sync::{
            Barrier,
            atomic::{AtomicUsize, Ordering},
        };
        struct Overlap {
            base: ProducerBase,
            entered: AtomicUsize,
            both: Barrier,
            disagree: bool,
        }
        impl TileProducer for Overlap {
            impl_producer_base!();
            fn get_impl(&self, _: TileGuard) -> Tile {
                let call = self.entered.fetch_add(1, Ordering::SeqCst);
                self.both.wait();
                let tag = if self.disagree { call } else { 0 };
                Tile::Union(crate::ccl::TagMap::from_positional(
                    (0..2)
                        .map(|i| {
                            let present = i == tag;
                            crate::interpreter::UnionArm {
                                rows: if present { vec![0] } else { vec![] },
                                tile: Tile::Scalar(ColumnValue::Ints(if present {
                                    vec![42]
                                } else {
                                    vec![]
                                })),
                            }
                        })
                        .collect(),
                ))
            }
            fn release_impl(&self, _: TileGuard) {}
        }
        let tiling = Tiling::Union(crate::ccl::TagMap::from_positional(vec![
            int_tiling(),
            int_tiling(),
        ]));
        let producer = Overlap {
            base: ProducerBase::unowned(Overlap::alloc_id(), &tiling),
            entered: AtomicUsize::new(0),
            both: Barrier::new(2),
            disagree,
        };
        let pull = || {
            super::super::dispatcher::in_pipeline_for_test(|| {
                producer.get(tiling.universal_guard())
            })
        };
        let panic = std::thread::scope(|s| {
            let one = s.spawn(pull);
            let two = s.spawn(pull);
            [one.join(), two.join()]
                .into_iter()
                .filter_map(Result::err)
                .collect::<Vec<_>>()
        });
        assert_eq!(panic.len(), usize::from(disagree));
        if let Some(err) = panic.first() {
            assert!(
                err.downcast_ref::<String>()
                    .unwrap()
                    .contains("incompatible completed values")
            );
        }
    }

    #[test]
    #[cfg(debug_assertions)]
    fn a_read_recorded_after_release_uses_each_answers_release_snapshot() {
        use super::test_helpers::int_column;
        use crate::interpreter::{CurryLevel, Predicate, Value};
        use std::sync::{
            Barrier,
            atomic::{AtomicUsize, Ordering},
        };

        struct Reader {
            base: ProducerBase,
            snapshots: AtomicUsize,
            captured: Barrier,
            record: Barrier,
        }
        impl TileProducer for Reader {
            impl_producer_base!();

            fn get_impl(&self, _: TileGuard) -> Tile {
                let mut tile = int_column(vec![1], Predicate::True);
                tile.remove_guarded(self.obsolete_guard());
                tile.compact();
                tile
            }

            fn withheld_guard(&self) -> TileGuard {
                let snapshot = self.obsolete_guard();
                // The first pull has read its answer and captured its release state.
                if self.snapshots.fetch_add(1, Ordering::SeqCst) == 1 {
                    self.captured.wait();
                    self.record.wait();
                }
                snapshot
            }

            fn release_impl(&self, _: TileGuard) {}
        }

        let tiling = Tiling::data_function(Extent::uint_range(2), int_tiling());
        let reader = Reader {
            base: ProducerBase::unowned(Reader::alloc_id(), &tiling),
            snapshots: AtomicUsize::new(0),
            captured: Barrier::new(2),
            record: Barrier::new(2),
        };
        let pull = || {
            super::super::dispatcher::in_pipeline_for_test(|| reader.get(tiling.universal_guard()))
        };
        std::thread::scope(|s| {
            let first = s.spawn(pull);
            reader.captured.wait();
            reader.release(tiling.universal_guard());
            let second = pull();
            reader.record.wait();
            assert!(second.paths_at(CurryLevel::OUTERMOST).is_empty());
            assert_eq!(
                first.join().unwrap().paths_at(CurryLevel::OUTERMOST),
                [vec![Value::UInt(1)]]
            );
        });
    }

    #[test]
    #[cfg(debug_assertions)]
    fn a_delayed_open_answer_cannot_erase_a_completed_observation() {
        use crate::interpreter::{Predicate, Value};
        use std::sync::{
            Barrier,
            atomic::{AtomicUsize, Ordering},
        };
        struct Delayed {
            base: ProducerBase,
            calls: AtomicUsize,
            entered: Barrier,
            resume: Barrier,
        }
        impl TileProducer for Delayed {
            impl_producer_base!();
            fn get_impl(&self, _: TileGuard) -> Tile {
                match self.calls.fetch_add(1, Ordering::SeqCst) {
                    0 => {
                        self.entered.wait();
                        self.resume.wait();
                        super::test_helpers::int_column(vec![], Predicate::False)
                    }
                    1 => super::test_helpers::int_column(vec![1], Predicate::True),
                    _ => super::test_helpers::int_column(vec![], Predicate::True),
                }
            }
            fn release_impl(&self, _: TileGuard) {}
        }
        let tiling = Tiling::data_function(Extent::uint_range(2), int_tiling());
        let producer = Delayed {
            base: ProducerBase::unowned(Delayed::alloc_id(), &tiling),
            calls: AtomicUsize::new(0),
            entered: Barrier::new(2),
            resume: Barrier::new(2),
        };
        let pull = || {
            super::super::dispatcher::in_pipeline_for_test(|| {
                producer.get(tiling.universal_guard())
            })
        };
        std::thread::scope(|s| {
            let old = s.spawn(pull);
            producer.entered.wait();
            assert_eq!(
                pull().paths_at(crate::interpreter::CurryLevel::OUTERMOST),
                vec![vec![Value::UInt(1)]]
            );
            producer.resume.wait();
            old.join().unwrap();
        });
        let error = std::panic::catch_unwind(std::panic::AssertUnwindSafe(pull)).unwrap_err();
        assert!(
            error
                .downcast_ref::<String>()
                .unwrap()
                .contains("called complete")
        );
    }

    /// A producer over a two-level collection that pulls its input at member 1 under every row
    /// whatever it is pulled at, and keeps the default `input_level`, which declares the level
    /// it is pulled at.
    #[cfg(debug_assertions)]
    struct Deepening {
        base: ProducerBase,
        input: Box<dyn TileProducer>,
    }

    #[cfg(debug_assertions)]
    impl TileProducer for Deepening {
        impl_producer_base!();

        fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
            visit("input", &*self.input);
        }

        fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
            use super::FunctionGuard;
            use crate::interpreter::{Predicate, Value};
            self.input
                .get(TileGuard::Function(FunctionGuard::Codomain(Box::new(
                    TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(1)))),
                ))))
        }

        fn release_impl(&self, _obsolete_guard: TileGuard) {}
    }

    #[cfg(debug_assertions)]
    fn deepening() -> (Deepening, Tiling) {
        let (tile, tiling) = super::test_helpers::two_levels_of_ints();
        let (input, ..) = super::test_helpers::ProjectionSpy::new(tile, tiling.clone());
        let deepening = Deepening {
            base: ProducerBase::unowned(Deepening::alloc_id(), &tiling),
            input: Box::new(input),
        };
        (deepening, tiling)
    }

    /// A producer pulled at the outermost keys that pulls its input beneath them, where its
    /// `input_level` declares the outermost keys, fails the `get` wrapper's check.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "beneath what its `input_level` declares, the keys of level 0")]
    fn a_pull_beneath_the_declared_input_level_panics() {
        use super::FunctionGuard;
        use crate::interpreter::{Predicate, Value};
        let (mut deepening, _) = deepening();
        deepening.read_in_pipeline(TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(Value::UInt(0)),
        )));
    }

    /// The record of pulls in progress is emptied when a pull unwinds, so a later pull is held
    /// against its own consumer's declaration rather than the one that panicked.
    #[test]
    #[cfg(debug_assertions)]
    fn a_pull_that_unwinds_leaves_no_record_behind() {
        use super::FunctionGuard;
        use crate::interpreter::{Predicate, Value};
        let (deepening, tiling) = deepening();
        let outermost =
            TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(0))));
        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            deepening.get(outermost.clone())
        }));
        assert!(unwound.is_err(), "the pull beneath its declaration panics");
        assert!(super::pull_levels::PULLS.with_borrow(Vec::is_empty));
        let (tile, _) = super::test_helpers::two_levels_of_ints();
        let (input, ..) = super::test_helpers::ProjectionSpy::new(tile, tiling);
        input.get(outermost);
    }

    /// A producer that reports it answers from state ([`TileProducer::answers_from_state`]) and
    /// pulls its input at the guard it is pulled at, which such a producer may not.
    #[cfg(debug_assertions)]
    struct PullingStateAnswer {
        base: ProducerBase,
        input: Box<dyn TileProducer>,
    }

    #[cfg(debug_assertions)]
    impl TileProducer for PullingStateAnswer {
        impl_producer_base!();

        fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
            visit("input", &*self.input);
        }

        fn answers_from_state(&self) -> bool {
            true
        }

        fn get_impl(&self, projection_guard: TileGuard) -> Tile {
            self.input.get(projection_guard)
        }

        fn release_impl(&self, _obsolete_guard: TileGuard) {}
    }

    #[cfg(debug_assertions)]
    fn pulling_state_answer() -> (PullingStateAnswer, Tiling) {
        let (tile, tiling) = super::test_helpers::two_levels_of_ints();
        let (input, ..) = super::test_helpers::ProjectionSpy::new(tile, tiling.clone());
        let answer = PullingStateAnswer {
            base: ProducerBase::unowned(PullingStateAnswer::alloc_id(), &tiling),
            input: Box::new(input),
        };
        (answer, tiling)
    }

    /// A producer answering from the state `consume_impl` built that pulls its input fails the
    /// `get` wrapper's check, which names both producers.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(
        expected = "answers from the state `consume_impl` built and pulls nothing, but \
                               pulled ProjectionSpy"
    )]
    fn an_answer_from_state_that_pulls_its_input_panics() {
        let (answer, tiling) = pulling_state_answer();
        answer.get(tiling.universal_guard());
    }

    /// A pull answering from state is taken off the record of pulls in progress when it unwinds,
    /// so a later pull on the same thread is not held to it.
    #[test]
    #[cfg(debug_assertions)]
    fn an_answer_from_state_that_unwinds_leaves_no_record_behind() {
        let (answer, tiling) = pulling_state_answer();
        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            answer.get(tiling.universal_guard())
        }));
        assert!(unwound.is_err(), "the answer from state that pulls panics");
        assert!(super::pull_levels::PULLS.with_borrow(Vec::is_empty));
        let (tile, _) = super::test_helpers::two_levels_of_ints();
        let (input, ..) = super::test_helpers::ProjectionSpy::new(tile, tiling.clone());
        input.get(tiling.universal_guard());
    }

    /// A producer that pulls a [`PullingStateAnswer`] under `catch_unwind` and then its own input,
    /// recording how many pulls are in progress after the unwind.
    #[cfg(debug_assertions)]
    struct CatchingPull {
        base: ProducerBase,
        answer: PullingStateAnswer,
        input: Box<dyn TileProducer>,
        in_progress_after_unwind: std::sync::RwLock<Option<usize>>,
    }

    #[cfg(debug_assertions)]
    impl TileProducer for CatchingPull {
        impl_producer_base!();

        fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
            visit("answer", &self.answer);
            visit("input", &*self.input);
        }

        fn get_impl(&self, projection_guard: TileGuard) -> Tile {
            let whole = self.answer.tiling().universal_guard();
            let unwound =
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.answer.get(whole)));
            assert!(unwound.is_err(), "the answer from state that pulls panics");
            *self.in_progress_after_unwind.write().unwrap() =
                Some(super::pull_levels::PULLS.with_borrow(Vec::len));
            self.input.get(projection_guard)
        }

        fn release_impl(&self, _obsolete_guard: TileGuard) {}
    }

    /// An answer from state that unwinds inside another pull leaves that pull's record in place,
    /// and the pull goes on to pull its own input.
    #[test]
    #[cfg(debug_assertions)]
    fn an_answer_from_state_that_unwinds_inside_a_pull_restores_that_pull() {
        let (answer, tiling) = pulling_state_answer();
        let (tile, _) = super::test_helpers::two_levels_of_ints();
        let (input, ..) = super::test_helpers::ProjectionSpy::new(tile, tiling.clone());
        let outer = CatchingPull {
            base: ProducerBase::unowned(CatchingPull::alloc_id(), &tiling),
            answer,
            input: Box::new(input),
            in_progress_after_unwind: std::sync::RwLock::new(None),
        };
        outer.get(tiling.universal_guard());
        assert_eq!(
            *outer.in_progress_after_unwind.read().unwrap(),
            Some(1),
            "the outer pull alone is in progress"
        );
        assert!(super::pull_levels::PULLS.with_borrow(Vec::is_empty));
    }

    struct OneRow {
        base: ProducerBase,
    }

    impl TileProducer for OneRow {
        impl_producer_base!();

        fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
            Tile::Scalar(ColumnValue::Ints(vec![7]))
        }

        fn release_impl(&self, _obsolete_guard: TileGuard) {}
    }

    struct Leaf {
        base: OperatorBase,
    }

    impl TileOperator for Leaf {
        impl_operator_base!();

        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}

        fn subscribe(
            self: std::sync::Arc<Self>,
            _intent_guard: TileGuard,
            _consumer: Box<dyn Consumer>,
            cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            Box::new(OneRow {
                base: ProducerBase::new(OneRow::alloc_id(), &self.base.tiling, self.clone(), cx),
            })
        }
    }

    /// A producer subscribed before probing is switched on is probed once it
    /// is, under its operator's id: probes attach on demand, not at build.
    #[test]
    fn a_producer_is_probed_under_its_operator_once_its_subscribe_context_enables_probing() {
        let op = std::sync::Arc::new(Leaf {
            base: OperatorBase::new(int_tiling()),
        });
        let mut cx = SubscribeContext::new();
        let producer =
            op.clone()
                .subscribe(int_tiling().universal_guard(), Box::new(|| {}), &mut cx);
        assert_eq!(producer.operator_id(), op.operator_id());

        producer.get(int_tiling().universal_guard());
        assert!(!cx.probes().is_enabled());

        cx.probes().enable();
        producer.get(int_tiling().universal_guard());
        let keys: Vec<_> = cx
            .probes()
            .with_table(|table| table.probe_keys().collect())
            .expect("probing is on");
        assert_eq!(keys, vec![(op.operator_id(), producer.producer_id())]);

        drop(producer);
        assert_eq!(
            cx.probes().with_table(|table| table.probe_keys().count()),
            Some(0),
            "dropping a producer detaches its probe",
        );
    }

    /// The difference of two guards of a breaker's state, where the algebra can spell it exactly.
    mod guard_difference {
        use super::super::{TileGuard, guard_covers, guard_minus, keys_released_whole};
        use crate::interpreter::{FunctionGuard, Predicate, Value};
        use intervalsets::{Interval, IntervalSet};
        use std::collections::HashMap;

        fn keys(first: u64, last: u64) -> Predicate {
            Predicate::intervals(IntervalSet::from(Interval::closed(
                Value::UInt(first),
                Value::UInt(last),
            )))
        }

        fn domain(predicate: Predicate) -> TileGuard {
            TileGuard::Function(FunctionGuard::Domain(predicate))
        }

        /// Nothing released leaves any guard as it is, whatever its shape.
        #[test]
        fn nothing_released_leaves_any_shape() {
            let nested = TileGuard::Or(vec![domain(Predicate::True), domain(keys(1, 2))]);
            assert_eq!(guard_minus(&nested, &domain(Predicate::False)), nested);
        }

        #[test]
        fn outermost_keys_scalars_and_aggregations_have_a_difference() {
            assert_eq!(
                guard_minus(&domain(Predicate::True), &domain(keys(2, 3))),
                domain(Predicate::True.minus(&keys(2, 3)))
            );
            assert_eq!(
                guard_minus(
                    &TileGuard::Scalar(Predicate::True),
                    &TileGuard::Scalar(Predicate::True)
                ),
                TileGuard::Scalar(Predicate::False)
            );
            assert_eq!(
                guard_minus(
                    &TileGuard::Aggregation(Predicate::True),
                    &TileGuard::Aggregation(Predicate::True)
                ),
                TileGuard::Aggregation(Predicate::False)
            );
        }

        /// A record is exact field by field: a field the release does not name is kept whole.
        #[test]
        fn a_record_is_exact_per_field() {
            let held = TileGuard::Record(HashMap::from([
                ("a".into(), domain(Predicate::True)),
                ("b".into(), TileGuard::Scalar(Predicate::True)),
            ]));
            let released = TileGuard::Record(HashMap::from([("a".into(), domain(keys(0, 4)))]));
            let left = guard_minus(&held, &released);
            assert_eq!(
                left,
                TileGuard::Record(HashMap::from([
                    ("a".into(), domain(Predicate::True.minus(&keys(0, 4)))),
                    ("b".into(), TileGuard::Scalar(Predicate::True)),
                ]))
            );
        }

        /// A release beneath the keys of a group leaves every key's paths it does not name.
        #[test]
        fn a_release_beneath_a_group_leaves_the_paths_it_does_not_name() {
            let beneath =
                TileGuard::Function(FunctionGuard::Codomain(Box::new(domain(keys(0, 1)))));
            assert_eq!(
                guard_minus(&domain(Predicate::True), &beneath),
                TileGuard::Function(FunctionGuard::Codomain(Box::new(domain(
                    Predicate::True.minus(&keys(0, 1))
                ))))
            );
        }

        /// A key of the outermost collection qualified by an enclosing path names no region, and
        /// the difference names the gap.
        #[test]
        #[should_panic(expected = "the guard algebra has no difference")]
        fn a_qualified_predicate_has_no_difference() {
            let qualified = Predicate::Qualified {
                enclosing: Box::new(keys(1, 1)),
                here: Box::new(keys(0, 2)),
            };
            guard_minus(&domain(Predicate::True), &domain(qualified));
        }

        /// The cells of the fields `_0` and `_1` that `first` and `second` name, beneath every key
        /// of a stream of records.
        fn record_cells(first: TileGuard, second: TileGuard) -> TileGuard {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                HashMap::from([("_0".into(), first), ("_1".into(), second)]),
            ))))
        }

        /// A release of a key whole and of a field's cells beneath that key, which the meet of a
        /// `FanOut`'s readers releases, leaves the keys the first arm leaves.
        #[test]
        fn a_release_of_cells_beneath_a_released_key_leaves_the_other_keys() {
            let beneath_zero = Predicate::qualified(keys(0, 0), Predicate::True);
            let released = TileGuard::Or(vec![
                domain(keys(0, 0)),
                record_cells(TileGuard::Scalar(Predicate::False), domain(beneath_zero)),
            ]);
            assert_eq!(
                guard_minus(&domain(Predicate::True), &released),
                domain(Predicate::True.minus(&keys(0, 0)))
            );
        }

        /// A release of one field's cells under keys still held leaves those keys' other cells,
        /// which a record guard beneath the keys names.
        #[test]
        fn a_release_of_cells_of_a_held_key_leaves_its_other_cells() {
            let released = TileGuard::Or(vec![
                domain(keys(0, 0)),
                record_cells(
                    TileGuard::Scalar(Predicate::True),
                    TileGuard::Scalar(Predicate::False),
                ),
            ]);
            assert_eq!(
                guard_minus(&domain(keys(0, 1)), &released),
                record_cells(
                    TileGuard::Scalar(Predicate::False),
                    TileGuard::Scalar(Predicate::qualified(keys(1, 1), Predicate::True)),
                )
            );
        }

        /// A release's arms of keys, at any level, are the keys it names whole; an arm of cells
        /// beneath keys names none.
        #[test]
        fn the_keys_a_release_names_whole_leave_out_its_cells() {
            let cells = record_cells(
                TileGuard::Scalar(Predicate::True),
                TileGuard::Scalar(Predicate::False),
            );
            let released = TileGuard::Or(vec![domain(keys(0, 0)), cells.clone()]);
            assert_eq!(keys_released_whole(&released), Some(domain(keys(0, 0))));
            assert_eq!(keys_released_whole(&cells), None);
        }

        /// A release of cells alone, not in an `Or`, beneath keys not held leaves what is held.
        #[test]
        fn a_release_of_cells_alone_beneath_keys_not_held_leaves_what_is_held() {
            let beneath_zero = Predicate::qualified(keys(0, 0), Predicate::True);
            let released = record_cells(TileGuard::Scalar(Predicate::False), domain(beneath_zero));
            assert_eq!(
                guard_minus(&domain(keys(1, 1)), &released),
                domain(keys(1, 1))
            );
        }

        /// A domain guard qualified by more enclosing levels than it steps into is no projection
        /// and no codomain guard, so `guard_minus` panics.
        #[test]
        #[should_panic(expected = "is no projection and no codomain guard")]
        fn a_release_arm_that_is_no_codomain_guard_has_no_difference() {
            let qualified = Predicate::qualified(keys(1, 1), keys(0, 2));
            let released = TileGuard::Or(vec![domain(keys(0, 0)), domain(qualified)]);
            guard_minus(&domain(Predicate::True), &released);
        }

        /// `paths` beneath the keys: a guard of level 1.
        fn beneath(paths: Predicate) -> TileGuard {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(domain(paths))))
        }

        /// The cells of field `_0` of a stream of records two levels deep, beneath the paths
        /// `paths` names.
        fn first_field_beneath(paths: &TileGuard) -> TileGuard {
            let first = TileGuard::Function(FunctionGuard::Codomain(Box::new(record_cells(
                TileGuard::Scalar(Predicate::True),
                TileGuard::Scalar(Predicate::False),
            ))));
            first.intersect(paths)
        }

        /// A held row of paths released at a path whole and at a field's cells beneath that path
        /// holds the paths the first arm leaves.
        #[test]
        fn a_release_of_cells_beneath_a_released_path_leaves_the_other_paths() {
            let path = |j| beneath(Predicate::qualified(keys(0, 0), keys(j, j)));
            let released = TileGuard::Or(vec![path(0), first_field_beneath(&path(0))]);
            assert_eq!(
                guard_minus(
                    &beneath(Predicate::qualified(keys(0, 0), keys(0, 1))),
                    &released
                ),
                path(1)
            );
        }

        /// A held region with cells beneath keys still open, as a breaker over rows whose
        /// collection field grows completes it, less keys released whole, keeps the cells beneath
        /// every other key.
        #[test]
        fn held_cells_less_released_keys_keep_the_cells_beneath_the_other_keys() {
            let under = |rows: Predicate| {
                record_cells(
                    TileGuard::Scalar(Predicate::qualified(rows.clone(), Predicate::True)),
                    domain(Predicate::qualified(rows, keys(0, 1))),
                )
            };
            let above_one = Predicate::True.minus(&keys(0, 1));
            let held = TileGuard::Or(vec![domain(above_one.clone()), under(keys(0, 1))]);
            assert_eq!(
                guard_minus(&held, &domain(keys(0, 0))),
                TileGuard::Or(vec![domain(above_one), under(keys(1, 1))])
            );
            assert!(guard_minus(&under(keys(0, 1)), &domain(keys(0, 1))).is_empty());
        }

        /// Cells named under every key keep those beneath the keys not released.
        #[test]
        fn cells_under_every_key_less_released_keys_are_qualified_by_the_rest() {
            let cells = record_cells(
                TileGuard::Scalar(Predicate::True),
                TileGuard::Scalar(Predicate::False),
            );
            let held = TileGuard::Or(vec![domain(keys(5, 5)), cells]);
            let rest = Predicate::True.minus(&keys(0, 0));
            // An `Or` drops the cells beneath a key another arm names whole (`flatten_or`).
            assert_eq!(
                guard_minus(&held, &domain(keys(0, 0))),
                TileGuard::flatten_or(vec![
                    domain(keys(5, 5)),
                    record_cells(
                        TileGuard::Scalar(Predicate::qualified(rest, Predicate::True)),
                        TileGuard::Scalar(Predicate::False),
                    ),
                ])
            );
        }

        #[test]
        fn subtracting_an_outer_key_preserves_deep_fields_under_other_keys() {
            let held = |rows| {
                let inner_keys =
                    Predicate::qualified(Predicate::qualified(rows, Predicate::True), keys(0, 3));
                let deep = TileGuard::Function(FunctionGuard::Codomain(Box::new(record_cells(
                    TileGuard::Scalar(Predicate::qualified(inner_keys, Predicate::True)),
                    TileGuard::Scalar(Predicate::False),
                ))));
                TileGuard::flatten_or(vec![
                    domain(keys(5, 5)),
                    record_cells(deep, TileGuard::Scalar(Predicate::False)),
                ])
            };
            let released = keys(0, 0);
            assert_eq!(
                guard_minus(&held(Predicate::True), &domain(released.clone())),
                held(Predicate::True.minus(&released)),
            );
        }

        /// A field predicate that is an `Or` of differently qualified arms loses the arms whose
        /// outermost keys are released and keeps the others.
        #[test]
        fn cells_named_by_an_or_lose_the_arms_of_released_keys() {
            let either = Predicate::Or(vec![
                Predicate::qualified(keys(0, 0), keys(0, 4)),
                Predicate::qualified(keys(1, 1), keys(0, 2)),
            ]);
            let held = TileGuard::Or(vec![
                domain(keys(5, 5)),
                record_cells(TileGuard::Scalar(Predicate::False), domain(either)),
            ]);
            assert_eq!(
                guard_minus(&held, &domain(keys(0, 0))),
                TileGuard::Or(vec![
                    domain(keys(5, 5)),
                    record_cells(
                        TileGuard::Scalar(Predicate::False),
                        domain(Predicate::qualified(keys(1, 1), keys(0, 2))),
                    ),
                ])
            );
        }

        /// A release with cells beneath keys covers only the keys it names whole.
        #[test]
        fn a_release_with_cells_covers_the_keys_it_names_whole() {
            let cells = record_cells(
                TileGuard::Scalar(Predicate::qualified(keys(1, 1), Predicate::True)),
                TileGuard::Scalar(Predicate::False),
            );
            let released = TileGuard::Or(vec![domain(keys(0, 0)), cells]);
            assert!(guard_covers(&released, &domain(keys(0, 0))));
            assert!(!guard_covers(&released, &domain(keys(0, 1))));
            assert!(guard_covers(&domain(Predicate::True), &domain(keys(0, 9))));
            assert!(!guard_covers(&domain(keys(0, 0)), &domain(keys(0, 1))));
        }

        /// A release of a field's cells beneath a held path leaves that path's other cells.
        #[test]
        fn a_release_of_cells_beneath_a_held_path_leaves_its_other_cells() {
            let path = |j| beneath(Predicate::qualified(keys(0, 0), keys(j, j)));
            let released = TileGuard::Or(vec![path(0), first_field_beneath(&path(1))]);
            let qualified = Predicate::qualified(keys(0, 0), keys(1, 1));
            assert_eq!(
                guard_minus(
                    &beneath(Predicate::qualified(keys(0, 0), keys(0, 1))),
                    &released,
                ),
                TileGuard::Function(FunctionGuard::Codomain(Box::new(record_cells(
                    TileGuard::Scalar(Predicate::False),
                    TileGuard::Scalar(Predicate::qualified(qualified, Predicate::True)),
                ))))
            );
        }
    }
}

/// Whether every key of `extent` has an order ([`has_order`]): no key holds a function value.
pub(crate) fn keys_have_order(extent: &Extent) -> bool {
    match extent {
        Extent::Function { .. } => false,
        Extent::Record(fields) => fields.values().all(keys_have_order),
        Extent::Union(arms) => arms.values().all(keys_have_order),
        Extent::Restricted { base, .. } => keys_have_order(base),
        Extent::Base(_) | Extent::UIntRange(_) | Extent::DataSourceDomain(_) => true,
    }
}
