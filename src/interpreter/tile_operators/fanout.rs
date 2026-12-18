#[cfg(test)]
use crate::interpreter::ColumnValue;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::Announce as _;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ConsumeInPipeline as _;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::SharedCounter as Cell;
use log::trace;
use std::sync::PoisonError;
use std::sync::RwLock;
use std::sync::{Arc, Weak};

use super::*;
use crate::ccl::provenance::NodeId;
use crate::interpreter::Prefix;
use crate::interpreter::commit_operator::{CommitEngine, StoreView, store_frontier};
use crate::interpreter::operator_graph::{share, value};
#[cfg(test)]
use crate::interpreter::{commit_operator::MapReference, operator_conversion::store_key_name};
use crate::{
    interpreter::{
        Consumer, Position, Projection, SubscribeContext, notifications::shared_consumer,
    },
    pretty_graph::Inspection,
    pretty_tree::InspectNode,
};

/// Re-entrancy bookkeeping for cyclic op graphs.  Stored in
/// [`FanOutShared::reentrancy`] only for fan-outs constructed via
/// [`FanOut::new_cyclic`]; non-cyclic fan-outs leave it `None` and pay
/// none of the cyclic-mode overhead.
///
/// A fan-out is "cyclic" iff one of its slots feeds (transitively)
/// back into its own input.  In practice this is the commit store's
/// recurrence: one slot feeds back into the store's own input and the
/// body's prior-value reads (`get_prev_txn`) close the cycle.  In that setup,
/// subscribing or pulling one slot can synchronously trigger the same
/// operation on a sibling slot — the re-entrancy state below catches
/// that and serves from the cache instead of recursively re-entering the
/// inner producer.
struct FanOutReentrancy {
    /// Port zero is the store clock. Appending a view preserves the indices of
    /// existing views across a handover, even when a slot disappears.
    views: Vec<Arc<StoreView>>,
    /// Cache of the most-recently-returned tile from the inner producer,
    /// used to serve re-entrant `FanOutProducer::get_impl` calls.
    ///
    /// **Replace, not merge**: typical inner producers ([`Memo`] in
    /// particular) already return cumulative tiles, so each non-reentrant
    /// pull supplants the previous cache rather than appending to it.
    cached_tile: Arc<Tile>,
    history: Weak<RwLock<CommitEngine>>,
    retained: Option<u64>,
    /// Re-entrancy guard for the inner subscribe path.  `FanOutSlot::subscribe`
    /// of one slot can transitively trigger `subscribe` on a sibling
    /// (e.g. an induction loop's drive subscribes to its store slot while
    /// the store is subscribing the body that reads the drive).
    /// The re-entrant call sees this set, skips the inner subscribe (the
    /// outer call is doing it), and just returns a `FanOutProducer`.
    subscribing_inner: bool,
}

/// Mutable state shared across all slots from the same [`FanOut`] and all
/// [`FanOutProducer`]s it creates.  Wrapping this in `Arc<RwLock<...>>` and
/// creating it eagerly in [`FanOut::new`] ensures that every slot produced by
/// [`FanOut::slot`] shares the same object from the start — even before any
/// [`TileOperator::subscribe`] call has initialised the inner producer.
pub(crate) struct FanOutShared {
    owners: Vec<Weak<std::sync::atomic::AtomicBool>>,
    /// Instance ID shared by all [`FanOutProducer`]s from the same fan-out group.
    id: usize,
    /// Inner producer, set on the first [`FanOutSlot::subscribe`] call.
    producer: Option<Inner>,
    /// Subscriptions in delivery order. Each producer learns its slot's new index on compaction.
    slots: Vec<Subscription>,
    /// What every slot [`counted_slots`](Self::counted_slots) names, and every retired slot,
    /// had agreed to release the last time one released, and so what this fan-out has already
    /// passed upstream.
    ///
    /// It decides what the input may reclaim and nothing else. A subscriber starts at the
    /// release of the reader it replaces ([`retired`](Self::retired)), and at this region only
    /// where it replaces none: the region is gone, so a subscriber claiming to want it would
    /// hold the intersection back at a frontier no one is waiting on. Within one version every
    /// subscription is made before any data flows, so this is the empty guard then.
    released: TileGuard,
    /// An ordinary input pull may discover more rows inside a previously released group.
    // shared-state-ok: set by the slot completing a shared input pull, cleared by its release callback.
    read_since_release: std::sync::atomic::AtomicBool,
    /// The slots a version handover found dead, with the readers they served, so that a
    /// subscriber replacing one starts at that reader's release
    /// ([`FanOutSlot::subscribe`]). They hold the reclamation intersection back until the
    /// handover settles ([`FanOut::settle_handover`]), so nothing a replacement still reads is
    /// reclaimed in between.
    /// `Some` from reopen until settle, even if every slot was live at reopen. A named
    /// slot that dies during that interval still constrains reclamation.
    retired: Option<Vec<RetiredSlot>>,
    /// Re-entrancy bookkeeping for cyclic op graphs.  `None` for non-cyclic
    /// fan-outs (the overwhelming majority); `Some` only when constructed
    /// via [`FanOut::new_cyclic`].
    reentrancy: Option<FanOutReentrancy>,
    /// The name of every producer [`producer`](Self::producer)'s chain
    /// registered with a data source when it was subscribed.
    ///
    /// The chain is subscribed once and owned here, so these producers live as
    /// long as this fan-out does. What a program branch that holds this fan-out
    /// holds of each source is read off it ([`FanOut::source_producers`]).
    source_producers: Vec<String>,
}

/// The reader a fan-out slot serves across a reload: the node of the term whose conversion minted
/// the slot. A slot minted in a new version for a term that corresponds to one in the version it
/// replaces starts at the release of that term's slot (`src/ccl/design/program-evolution.md`,
/// "Where a rebuilt reader picks up"). A term mints at most one slot of a fan-out a reload can
/// keep, which subscribing asserts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotReader {
    node: NodeId,
}

impl SlotReader {
    /// The slot the term at `node` mints.
    pub fn new(node: NodeId) -> Self {
        Self { node }
    }
}

/// One compiled version of a program, alive while an operator map of it is held: by the branch
/// that runs it, or by a compilation that replaces it, from the offer until the handover settles.
/// A fan-out drops the names a version gave its readers once that version is not held, at its
/// next alias or compaction ([`FanOut::alias_readers`]).
#[derive(Clone, Default)]
pub struct Version(Arc<std::sync::atomic::AtomicBool>);

/// The outputs of a compilation share one boundary. Weak references avoid retaining
/// either the reader names or a graph after the operator map goes away.
pub(crate) struct VersionBoundary {
    served: Weak<std::sync::atomic::AtomicBool>,
    operators: Vec<Weak<FanOut>>,
}

impl Version {
    pub(crate) fn boundary(&self, operators: &[Arc<FanOut>]) -> Arc<VersionBoundary> {
        for fan in operators {
            let mut shared = fan.shared.write().unwrap();
            let owners = &mut shared.owners;
            owners.retain(|owner| owner.strong_count() != 0);
            owners.push(Arc::downgrade(&self.0));
        }
        Arc::new(VersionBoundary {
            served: Arc::downgrade(&self.0),
            operators: operators.iter().map(Arc::downgrade).collect(),
        })
    }

    pub(crate) fn served(&self) -> bool {
        self.0.load(std::sync::atomic::Ordering::Acquire)
    }
}

impl VersionBoundary {
    pub(crate) fn serve(&self) {
        use std::sync::atomic::Ordering::Release;
        if let Some(served) = self.served.upgrade() {
            served.store(true, Release);
        }
        for fan in self.operators.iter().filter_map(Weak::upgrade) {
            for owner in fan
                .shared
                .read()
                .unwrap()
                .owners
                .iter()
                .filter_map(Weak::upgrade)
            {
                owner.store(true, Release);
            }
        }
    }
}

/// A name that a version gives the reader of a slot ([`ReaderHistory::names`]).
#[derive(Clone)]
struct Named {
    reader: SlotReader,
    version: Weak<std::sync::atomic::AtomicBool>,
}

impl Named {
    fn new(reader: SlotReader, version: &Version) -> Self {
        Self {
            reader,
            version: Arc::downgrade(&version.0),
        }
    }
}

/// Drop the names of `names` whose version no operator map holds any more.
fn drop_dead_names(names: &mut Vec<Named>) {
    names.retain(|named| named.version.strong_count() > 0);
}

/// Whether a slot with the names `names` serves `reader`.
fn serves(names: &[Named], reader: SlotReader) -> bool {
    names.iter().any(|named| named.reader == reader)
}

/// A subscription's delivery and reclamation state. Only a named reader can have a successor.
struct Subscription {
    port: usize,
    consumer: SharedConsumer,
    release: TileGuard,
    current_values: bool,
    snapshot: SnapshotState,
    /// The producer owns the strong token. Compaction writes its new index through this handle.
    subscriber: Weak<std::sync::atomic::AtomicUsize>,
    history: Option<Box<ReaderHistory>>,
}

/// A pull can overlap publication before its pending tick is known.
#[derive(Default)]
struct SnapshotState {
    durable_map: bool,
    retained: Option<u64>,
    reading: bool,
    pending: Option<u64>,
}

/// A pull hands its pending tick back under the same lock that ends the read.
pub struct SnapshotRead {
    pending: std::cell::Cell<Option<u64>>,
    shared: Arc<RwLock<FanOutShared>>,
    slot: Arc<std::sync::atomic::AtomicUsize>,
}

impl SnapshotRead {
    pub(crate) fn enable_history(&self) {
        self.shared.write().unwrap().slots[self.slot.load(std::sync::atomic::Ordering::Acquire)]
            .snapshot
            .durable_map = true;
    }

    pub(crate) fn retain_history(&self, tick: Option<u64>) {
        let mut state = self.shared.write().unwrap();
        let snapshot =
            &mut state.slots[self.slot.load(std::sync::atomic::Ordering::Acquire)].snapshot;
        if snapshot.durable_map {
            snapshot.retained = tick;
        }
    }

    /// Only a published seed and tick authorize a read. Validation can already
    /// be ahead of this frontier while waiting for the durable commit.
    #[cfg(test)]
    pub(crate) fn point_map(&self, key: &Value) -> Option<(u64, MapReference)> {
        let state = self.shared.read().unwrap();
        let cycle = state.reentrancy.as_ref()?;
        let tile = &cycle.cached_tile;
        let tick = store_frontier(tile)?.value().as_uint();
        let base = tile.store_base(&store_key_name(key)?)?;
        if let Some(crate::interpreter::types::StoreRow::Map(map)) = base.store_row(0) {
            return Some((tick, MapReference::Published(map.current.clone())));
        }
        None
    }
    pub(crate) fn retain(&self, tick: u64) {
        self.pending(Some(tick))
    }
    pub(crate) fn pending(&self, tick: Option<u64>) {
        self.pending.set(tick);
    }
}
impl Drop for SnapshotRead {
    fn drop(&mut self) {
        let mut shared = self.shared.write().unwrap_or_else(PoisonError::into_inner);
        let index = self.slot.load(std::sync::atomic::Ordering::Acquire);
        let snapshot = &mut shared.slots[index].snapshot;
        let durable_map = snapshot.durable_map;
        snapshot.reading = false;
        let old = std::mem::replace(&mut snapshot.pending, self.pending.get());
        if old != snapshot.pending || old.is_none() {
            shared.retire_validation();
        }
        drop(shared);
        if durable_map {
            release_shared(&self.shared);
        }
    }
}

impl FanOutShared {
    fn common_release(&self) -> Option<TileGuard> {
        let mut guards = self
            .counted_slots()
            .map(|slot| &slot.release)
            .chain(self.retired.iter().flatten().map(|r| &r.guard));
        let first = guards.next()?;
        Some(guards.fold(first.clone(), |guard, other| guard.intersect(other)))
    }

    fn retire_validation(&self) {
        let Some(cycle) = &self.reentrancy else {
            return;
        };
        let Some(engine) = cycle.history.upgrade() else {
            return;
        };
        let Some(frontier) = store_frontier(&cycle.cached_tile) else {
            return;
        };
        let mut floor = frontier.value().as_uint();
        for slot in self.slots.iter().filter(|s| s.live() && s.current_values) {
            if slot.snapshot.reading {
                return;
            }
            if let Some(tick) = slot.snapshot.pending {
                floor = floor.min(tick)
            }
        }
        // A busy store can defer pruning until the next publication.
        if let Ok(mut e) = engine.try_write() {
            e.retire_validation(floor)
        }
    }
}

impl Subscription {
    fn live(&self) -> bool {
        self.subscriber.strong_count() > 0
    }
}

/// The evidence a replacement reader can inherit from this subscription.
struct ReaderHistory {
    names: Vec<Named>,
    /// Actual releases across preceding versions, excluding rows reclaimed after a reader died.
    predecessors: Option<TileGuard>,
    /// Releases made by this reader since subscription, including keys it inherited.
    acknowledged: TileGuard,
    /// The prefix a handover can resume after. On a durable graph only a prefix of
    /// the accumulated release supplies a position. A terminal release keeps it.
    position: Option<Position>,
}

impl ReaderHistory {
    /// Combine the full guards before the successor determines which keys they name whole.
    fn for_successor(&self, tiling: &Tiling) -> TileGuard {
        match &self.predecessors {
            Some(previous) => previous.union(&self.acknowledged).closed_over(tiling),
            None => self.acknowledged.clone(),
        }
    }

    /// The whole keys a new plan should announce through this reader's consumer.
    fn pending_completion(&self, tiling: &Tiling) -> Option<Projection> {
        let inherited = Projection::keys_named_whole(self.predecessors.as_ref()?, tiling);
        let pending = inherited.minus(&Projection::keys_named_whole(&self.acknowledged, tiling));
        (pending != Projection::Nothing).then_some(pending)
    }
}

struct RetiredSlot {
    /// Includes rows reclaimed after this reader died.
    guard: TileGuard,
    history: Box<ReaderHistory>,
}

impl FanOutShared {
    fn cached_values(&self) -> usize {
        self.reentrancy
            .as_ref()
            .map_or(0, |re| re.cached_tile.cell_count())
    }

    /// The effective release and reader history a replacement inherits.
    fn release_of(&self, reader: SlotReader) -> Option<(&TileGuard, &ReaderHistory)> {
        self.slots
            .iter()
            .filter_map(|slot| Some((&slot.release, slot.history.as_deref()?)))
            .chain(
                self.retired
                    .iter()
                    .flatten()
                    .map(|slot| (&slot.guard, slot.history.as_ref())),
            )
            .find(|(_, history)| serves(&history.names, reader))
    }

    fn histories_mut(&mut self) -> impl Iterator<Item = &mut ReaderHistory> {
        self.slots
            .iter_mut()
            .filter_map(|slot| slot.history.as_deref_mut())
            .chain(
                self.retired
                    .iter_mut()
                    .flatten()
                    .map(|slot| slot.history.as_mut()),
            )
    }

    /// A dead named slot can still be replaced while the handover is open.
    fn counted_slots(&self) -> impl Iterator<Item = &Subscription> {
        self.slots.iter().filter(|slot| {
            slot.live()
                || (self.retired.is_some()
                    && slot
                        .history
                        .as_ref()
                        .is_some_and(|history| !history.names.is_empty()))
        })
    }

    /// Compact only at a version boundary, while no producer can be mid-pull. Retire
    /// named slots so their successors can find them and hold back upstream reclamation.
    fn compact(&mut self) {
        for history in self.histories_mut() {
            drop_dead_names(&mut history.names);
        }
        let mut next = 0;
        self.slots.retain_mut(|slot| {
            if let Some(index) = slot.subscriber.upgrade() {
                index.store(next, std::sync::atomic::Ordering::Relaxed);
                next += 1;
                return true;
            }
            if let Some(retired) = &mut self.retired
                && let Some(history) = slot.history.take()
                && !history.names.is_empty()
            {
                retired.push(RetiredSlot {
                    guard: slot.release.union(&self.released),
                    history,
                });
            }
            false
        });
    }
}

/// A fan-out's input producer, as [`FanOutShared::producer`] holds it.
#[derive(Clone)]
enum Inner {
    /// A pull or release can reach the breaker that is notifying this fan-out. Hold the
    /// input separately so notifications can read the slots throughout either call.
    // shared-state-ok: the subscribed producer, shared by the slots for pulls, releases and
    // mutable plan traversal. No tile passes between operators through this handle.
    Owned(Arc<RwLock<Box<dyn TileProducer>>>),
    /// A cyclic fan-out's input, a store, in a cell of its own. A slot pulls it under that
    /// cell's read alone, with the fan-out's shared state free, so a pull that re-enters
    /// through the store's recurrence finds the cell borrowed and is answered from the snapshot,
    /// and the store can publish its snapshot through the shared state while it steps itself
    /// ([`Cycle`]).
    // shared-state-ok: a cyclic fan-out's input producer, held apart from the fan-out's state
    // so the two read separately; what crosses it is the producer, never a tile passed
    // between operators.
    Store(StoreCell),
}

/// The cell a cyclic fan-out holds its store in ([`Inner::Store`]), which a planner reaches.
// shared-state-ok: the name of the cell `Inner::Store` holds, which a planner reaches to drive
// the store as a pipeline breaker; what crosses it is the producer, never a tile.
pub(crate) type StoreCell = Arc<Store>;

#[derive(Default)]
struct PendingStore {
    release: Option<TileGuard>,
}

/// A cyclic store and releases waiting for its current mutable operation to end.
pub(crate) struct Store {
    // shared-state-ok: the store producer owned by its cyclic fan-out, never a tile channel.
    producer: RwLock<Box<dyn TileProducer>>,
    // shared-state-ok: deferred input releases while a store borrow is active.
    pending: RwLock<PendingStore>,
}

impl Store {
    fn new(producer: Box<dyn TileProducer>) -> Self {
        Self {
            producer: RwLock::new(producer),
            pending: RwLock::default(),
        }
    }

    pub(crate) fn read(&self) -> StoreRef<'_> {
        self.try_read()
            .expect("a store is not mutably borrowed while read")
    }

    fn inspect_diagnostic(&self, walk: &mut Inspection<'_>) -> InspectNode {
        // Dropping a StoreRef can settle deferred releases and acquire the producer again.
        match try_unpoison(self.producer.try_read()) {
            Ok(producer) => producer.inspect_in(walk),
            Err(()) => InspectNode::leaf("store, busy"),
        }
    }

    pub(crate) fn try_read(&self) -> Result<StoreRef<'_>, ()> {
        Ok(StoreRef {
            producer: Some(try_unpoison(self.producer.try_read())?),
            store: self,
        })
    }

    pub(crate) fn write(&self) -> StoreBorrow<'_> {
        StoreBorrow {
            producer: Some(
                self.producer
                    .write()
                    .unwrap_or_else(PoisonError::into_inner),
            ),
            pending: &self.pending,
        }
    }

    pub(crate) fn try_write(&self) -> Result<StoreBorrow<'_>, ()> {
        Ok(StoreBorrow {
            producer: Some(try_unpoison(self.producer.try_write())?),
            pending: &self.pending,
        })
    }

    fn release(&self, guard: TileGuard) {
        let mut pending = self.pending.write().unwrap_or_else(PoisonError::into_inner);
        pending.release = Some(match pending.release.take() {
            Some(before) => before.union(&guard),
            None => guard,
        });
        drop(pending);
        // An available store settles now; a borrowed store settles when its operation ends.
        drop(self.try_write());
    }
}

/// A read of the store: the releases deferred while it was read settle once the last read ends.
pub(crate) struct StoreRef<'a> {
    producer: Option<std::sync::RwLockReadGuard<'a, Box<dyn TileProducer>>>,
    store: &'a Store,
}

impl std::ops::Deref for StoreRef<'_> {
    type Target = Box<dyn TileProducer>;
    fn deref(&self) -> &Self::Target {
        self.producer.as_deref().expect("the store is borrowed")
    }
}

impl Drop for StoreRef<'_> {
    fn drop(&mut self) {
        drop(self.producer.take());
        if !std::thread::panicking() {
            drop(self.store.try_write());
        }
    }
}

/// A mutable store operation: the releases deferred while it ran settle when it ends.
pub(crate) struct StoreBorrow<'a> {
    producer: Option<std::sync::RwLockWriteGuard<'a, Box<dyn TileProducer>>>,
    pending: &'a RwLock<PendingStore>,
}

impl std::ops::Deref for StoreBorrow<'_> {
    type Target = dyn TileProducer;
    fn deref(&self) -> &Self::Target {
        self.producer
            .as_deref()
            .expect("the store is borrowed")
            .as_ref()
    }
}

impl std::ops::DerefMut for StoreBorrow<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.producer
            .as_deref_mut()
            .expect("the store is borrowed")
            .as_mut()
    }
}

impl Drop for StoreBorrow<'_> {
    fn drop(&mut self) {
        if self.producer.is_none() {
            return;
        }
        // A failed operation leaves the pending release for a subsequent successful read.
        if std::thread::panicking() {
            return;
        }
        loop {
            let mut pending = self.pending.write().unwrap_or_else(PoisonError::into_inner);
            let Some(guard) = pending.release.take() else {
                // Hand off atomically: a new release either joins this drain or
                // observes an unlocked producer and starts its own drain.
                drop(self.producer.take());
                return;
            };
            drop(pending);
            self.producer.as_deref_mut().unwrap().release(guard);
        }
    }
}

/// A cyclic fan-out as a reader slot of it names it to a planner (`TileProducer::store_read`).
pub struct StoreRead {
    /// The fan-out's id, which every slot's producer names.
    pub(crate) fan: usize,
    /// The store, the fan-out's input.
    pub(crate) store: StoreCell,
}

/// A store's handle on the cyclic fan-out whose input it is ([`TileProducer::enter_cycle`]).
/// It does what a pull of the fan-out does around the store's own step: it publishes the snapshot
/// a re-entrant pull is answered from, and it names the fan-out its recurrence slots read, so the
/// store can have the operators inside its cycle read again before a step.
#[derive(Clone)]
pub struct Cycle {
    shared: Weak<RwLock<FanOutShared>>,
    /// The store's tiling, the fan-out's.
    tiling: Tiling,
}

impl Cycle {
    /// At restart current-value readers release through the restored frontier on publication.
    /// Only historical readers can require an earlier tick in the first tile.
    pub(crate) fn restored_release(&self) -> Predicate {
        let shared = self.shared.upgrade().expect(DEAD_RECURRENCE);
        let state = shared.read().unwrap();
        state
            .counted_slots()
            .filter(|s| !s.current_values)
            .map(|s| &s.release)
            .chain(state.retired.iter().flatten().map(|r| &r.guard))
            .fold(self.tiling.universal_guard(), |g, r| g.intersect(r))
            .whole_keys()
    }

    /// Recovery needs the edits strictly after the oldest retained attempt.
    pub(crate) fn retained_tick(&self) -> Option<u64> {
        let shared = self.shared.upgrade().expect(DEAD_RECURRENCE);
        let state = shared.read().unwrap();
        state.reentrancy.as_ref().unwrap().retained
    }

    pub(crate) fn bind_history(&self, history: Weak<RwLock<CommitEngine>>) {
        let shared = self.shared.upgrade().expect(DEAD_RECURRENCE);
        shared.write().unwrap().reentrancy.as_mut().unwrap().history = history;
    }

    pub(crate) fn views<R>(&self, read: impl FnOnce(&[Arc<StoreView>]) -> R) -> R {
        let shared = self.shared.upgrade().expect(DEAD_RECURRENCE);
        let state = shared.read().unwrap_or_else(PoisonError::into_inner);
        read(
            &state
                .reentrancy
                .as_ref()
                .expect("a store fan-out is cyclic")
                .views,
        )
    }

    pub(crate) fn view_outputs(&self) -> Vec<crate::interpreter::dispatcher::Output> {
        let shared = self.shared.upgrade().expect(DEAD_RECURRENCE);
        let state = shared.read().unwrap_or_else(PoisonError::into_inner);
        let views = &state
            .reentrancy
            .as_ref()
            .expect("a store fan-out is cyclic")
            .views;
        // Group once per plan. Walking one output then visits only its subscribers.
        let mut readers: Vec<_> = views.iter().map(|_| Vec::new()).collect();
        for slot in &state.slots {
            if slot.port != 0 && slot.live() {
                readers[slot.port - 1].push(slot.subscriber.clone());
            }
        }
        views
            .iter()
            .zip(readers)
            .map(|(view, slots)| crate::interpreter::dispatcher::Output {
                tiling: view.tiling(),
                downstream: Arc::new(FanOutInput {
                    shared: self.shared.clone(),
                    slots: Some(slots),
                }),
            })
            .collect()
    }

    /// Make `tile` the snapshot a re-entrant pull of the fan-out is answered from, as a
    /// completed pull of the store does, and widen the release of every current-value slot by the
    /// history its reader no longer needs (`commit_operator::current_values_release`).
    pub(crate) fn publish(&self, tile: &Tile) {
        let shared = self.shared.upgrade().expect(DEAD_RECURRENCE);
        {
            let mut state = shared.write().unwrap_or_else(PoisonError::into_inner);
            state
                .reentrancy
                .as_mut()
                .expect("a store's fan-out is cyclic")
                .cached_tile = Arc::new(tile.clone());
            if state
                .slots
                .iter()
                .any(|slot| slot.live() && slot.current_values)
                && let Some(prefix) =
                    crate::interpreter::commit_operator::current_values_release(tile, &self.tiling)
            {
                for slot in state
                    .slots
                    .iter_mut()
                    .filter(|slot| slot.live() && slot.current_values)
                {
                    slot.release = slot.release.union(&prefix);
                }
            }
            state.retire_validation();
        }
        release_shared(&shared);
    }
}

/// The consumer a fan-out installs on its input.
struct FanOutInput {
    /// A planned store view follows its slots through compaction. The ordinary
    /// input fans out to all live clock readers, including later subscribers.
    slots: Option<Vec<Weak<std::sync::atomic::AtomicUsize>>>,
    shared: Weak<RwLock<FanOutShared>>,
}

impl Consumer for FanOutInput {
    /// Recurrence slots receive deliveries like other live slots. The planner stops
    /// walking the cycle at these slots, but their consumers still receive updates.
    fn notify(
        &self,
        region: &Projection,
        landing: &mut crate::interpreter::dispatcher::Landing<'_>,
    ) {
        for consumer in &self.reader_consumers() {
            crate::interpreter::notifications::notify_shared(consumer, region, landing);
        }
    }
}

impl FanOutInput {
    /// Clones live consumers so the fan-out holds no lock while notifying them.
    fn reader_consumers(&self) -> Vec<SharedConsumer> {
        let Some(shared_rc) = self.shared.upgrade() else {
            return Vec::new();
        };
        let shared = shared_rc.read().unwrap_or_else(PoisonError::into_inner);
        if let Some(slots) = &self.slots {
            return slots
                .iter()
                .filter_map(Weak::upgrade)
                .map(|token| {
                    let index = token.load(std::sync::atomic::Ordering::Relaxed);
                    shared.slots[index].consumer.clone()
                })
                .collect();
        }
        shared
            .slots
            .iter()
            .filter(|slot| slot.port == 0 && slot.live())
            .map(|slot| slot.consumer.clone())
            .collect()
    }
}

/// RAII guard for the cyclic `FanOut` `subscribing_inner` flag.  Created
/// when we set the flag `true` to drive the inner `subscribe`; its `Drop`
/// resets the flag to `false`.  This makes the path panic-safe — if
/// the inner `subscribe` unwinds, the flag is still reset so a later
/// (re-)subscribe attempt doesn't get silently skipped.
struct SubscribingInnerGuard<'a> {
    shared: &'a Arc<RwLock<FanOutShared>>,
}

impl<'a> Drop for SubscribingInnerGuard<'a> {
    fn drop(&mut self) {
        if let Some(re) = self
            .shared
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .reentrancy
            .as_mut()
        {
            re.subscribing_inner = false;
        }
    }
}

/// Readers of an input whose uses are known only after conversion. A converted
/// arm can discard its input, so only edges the resulting operators retain count.
/// Store outputs and named reload slots have their own sharing protocols.
pub(crate) struct InputReaders {
    input: Arc<dyn TileOperator>,
    readers: Vec<Weak<OperatorSlot>>,
}

impl InputReaders {
    pub(crate) fn new(input: Arc<dyn TileOperator>) -> Self {
        Self {
            input,
            readers: Vec::new(),
        }
    }

    pub(crate) fn reader(&mut self) -> Arc<dyn TileOperator> {
        let reader = OperatorSlot::with_shape(self.input.clone());
        self.readers.push(Arc::downgrade(&reader));
        reader
    }

    /// The first two live edges establish sharing. A lone reader subscribes directly.
    pub(crate) fn finish(self) {
        let mut live = self
            .readers
            .into_iter()
            .filter_map(|r| r.upgrade())
            .peekable();
        let Some(first) = live.next() else { return };
        let fan = live
            .peek()
            .map(|_| FanOut::new(Arc::new(Memo::new(self.input.clone()))));
        for reader in std::iter::once(first).chain(live) {
            let op = fan
                .as_ref()
                .map_or_else(|| self.input.clone(), FanOut::slot);
            reader.wire(op);
        }
    }
}

/// Allows for creating multiple TileOperators that all point to the same
/// underlying operator.  Call [`FanOut::slot`] to get additional handles;
/// subscribing to any handle will reuse the same inner producer.
pub struct FanOut {
    view: Option<Arc<StoreView>>,
    publisher: Option<Publisher>,
    // shared-state-ok: the fan-out's own input operator, shared with the slots
    // that are views of this one operator. It holds an *operator*, not values
    // passed between operators — the same reason `OperatorSlot` is legitimate.
    input: Arc<dyn TileOperator>,
    tiling: Tiling,
    /// All mutable shared state.  Created eagerly so that slots produced by
    /// [`FanOut::slot`] always share the same object.
    shared: Arc<RwLock<FanOutShared>>,
}

/// An additional output has a graph dependency, without a subscription
/// to the primary output. Feedback must never own its enclosing store.
#[derive(Clone)]
enum Publisher {
    External(Arc<FanOut>),
    Feedback(usize),
}

impl FanOut {
    pub(crate) fn published_by(&self, store: &Arc<FanOut>, feedback: bool) -> Self {
        Self {
            view: self.view.clone(),
            publisher: Some(if feedback {
                Publisher::Feedback(store.id())
            } else {
                Publisher::External(store.clone())
            }),
            input: self.input.clone(),
            tiling: self.tiling.clone(),
            shared: self.shared.clone(),
        }
    }

    pub(crate) fn output(&self) -> crate::interpreter::dispatcher::Output {
        crate::interpreter::dispatcher::Output {
            tiling: self.tiling.clone(),
            downstream: Arc::new(FanOutInput {
                slots: None,
                shared: Arc::downgrade(&self.shared),
            }),
        }
    }

    /// Construct a new `FanOut` wrapping `input`.  Use this for ordinary
    /// (non-cyclic) op graphs; the resulting fan-out doesn't pay any
    /// cyclic-mode overhead.  If a slot of this fan-out ends up
    /// feeding back into its own input (e.g. a store recurrence closing
    /// through the fan-out), use [`FanOut::new_cyclic`] instead.
    pub fn new(input: Arc<dyn TileOperator>) -> Self {
        Self::new_with_reentrancy(input, None)
    }

    /// Construct a cyclic [`FanOut`].  Sets up the re-entrancy bookkeeping
    /// (a cached tile snapshot + a subscribe-in-progress flag) needed when
    /// a slot of this fan-out transitively feeds back into its own input.
    ///
    /// The cost relative to [`FanOut::new`] is one `Tile` clone per pull
    /// (to refresh the cache), so non-cyclic users should stick with `new`.
    /// Called for the stores a recurrence is built around — the commit store and
    /// the induction store. The slot that closes the cycle is a
    /// [`recurrence_slot`](Self::recurrence_slot), not a
    /// [`slot`](Self::slot).
    pub fn new_cyclic(input: Arc<dyn TileOperator>) -> Self {
        let cached_tile = Arc::new(input.tiling().empty_tile());
        Self::new_with_reentrancy(
            input,
            Some(FanOutReentrancy {
                views: Vec::new(),
                cached_tile,
                history: Weak::new(),
                retained: None,
                subscribing_inner: false,
            }),
        )
    }

    fn new_with_reentrancy(
        input: Arc<dyn TileOperator>,
        reentrancy: Option<FanOutReentrancy>,
    ) -> Self {
        let tiling = input.tiling().clone();
        let shared = Arc::new(RwLock::new(FanOutShared {
            owners: Vec::new(),
            id: FanOutProducer::alloc_id(),
            producer: None,
            slots: Vec::new(),
            released: tiling.empty_guard(),
            read_since_release: false.into(),
            retired: None,
            reentrancy,

            source_producers: Vec::new(),
        }));
        Self {
            view: None,
            publisher: None,
            input,
            tiling,
            shared,
        }
    }

    /// A view selects which publication wakes its slots. Each slot still reads
    /// the same store and contributes its own release to the shared intersection.
    pub fn view(&self, output: StoreView) -> Self {
        Self {
            publisher: self.publisher.clone(),
            view: Some(Arc::new(output)),
            input: self.input.clone(),
            tiling: self.tiling.clone(),
            shared: self.shared.clone(),
        }
    }

    /// Return a new slot handle on this fan-out.  All slots share the same
    /// inner producer and consumer list; subscribing to any of them is
    /// equivalent.
    ///
    /// This is the handle for a reader downstream of the fan-out, and it owns
    /// the fan-out. An operator that this fan-out's own input chain contains
    /// takes a [`recurrence_slot`](Self::recurrence_slot) instead — see
    /// [`FanHold`].
    pub fn slot(&self) -> Arc<dyn TileOperator> {
        self.slot_holding(
            FanHold::Reader {
                shared: self.shared.clone(), // shares the Arc — always connected
                input: self.input.clone(),
            },
            false,
            None,
        )
    }

    /// A slot for the reader `reader`, which starts at the release of `predecessor`'s slot,
    /// the slot of the reader it replaces in the version before, where this fan-out holds one
    /// ([`FanOutSlot::subscribe`]).
    ///
    /// For a reader of a fan-out a reload can keep: a binding, a store or an iteration input
    /// ([`OperatorMap`](crate::interpreter::operator_conversion::OperatorMap)).
    pub fn slot_read_by(
        &self,
        reader: SlotReader,
        predecessor: Option<SlotReader>,
        version: &Version,
    ) -> Arc<dyn TileOperator> {
        self.slot_holding(
            FanHold::Reader {
                shared: self.shared.clone(),
                input: self.input.clone(),
            },
            false,
            Some((Named::new(reader, version), predecessor)),
        )
    }

    /// A slot for an operator that this fan-out's own input chain contains.
    ///
    /// A store's driver and its writer read the store they are part of, to
    /// recover each position's prior value. Such a reader must not own the
    /// fan-out — see [`FanHold`].
    pub fn recurrence_slot(&self) -> Arc<dyn TileOperator> {
        self.recurrence(false)
    }

    /// A transaction driver reads the latest snapshot on its own decisions
    /// and source deliveries. Other writers can advance while it is idle.
    pub(crate) fn current_recurrence_slot(&self) -> Arc<dyn TileOperator> {
        self.recurrence(true)
    }

    fn recurrence(&self, current: bool) -> Arc<dyn TileOperator> {
        self.slot_holding(
            FanHold::Recurrence {
                shared: Arc::downgrade(&self.shared),
                input: Arc::downgrade(&self.input),
            },
            current,
            None,
        )
    }

    /// A per-row read of a nested store, for the reader `reader`, that retains each row's current
    /// value without retaining the row's history. Each publication of the store widens the slot's
    /// release to the positions below every row's frontier ([`Cycle::publish`]). The slot starts
    /// at the release of `predecessor`'s slot, as [`Self::slot_read_by`] does.
    pub(crate) fn current_slot_read_by(
        &self,
        reader: SlotReader,
        predecessor: Option<SlotReader>,
        version: &Version,
    ) -> Arc<dyn TileOperator> {
        assert!(
            self.tiling.levels() > 0
                && matches!(self.tiling.deepest_values(), Tiling::Store { .. }),
            "a per-row current-value read reads a store under rows"
        );
        self.slot_holding(
            FanHold::Reader {
                shared: self.shared.clone(),
                input: self.input.clone(),
            },
            true,
            Some((Named::new(reader, version), predecessor)),
        )
    }

    /// A flat store read that retains each key's current value without retaining its history.
    pub(crate) fn current_slot(&self) -> Arc<dyn TileOperator> {
        assert!(
            matches!(self.tiling, Tiling::Store { .. }),
            "current-value retention reads a flat store"
        );
        self.slot_holding(
            FanHold::Reader {
                shared: self.shared.clone(),
                input: self.input.clone(),
            },
            true,
            None,
        )
    }

    fn slot_holding(
        &self,
        hold: FanHold,
        current_values: bool,
        reader: Option<(Named, Option<SlotReader>)>,
    ) -> Arc<dyn TileOperator> {
        Arc::new(FanOutSlot {
            view: self.view.clone(),
            publisher: self.publisher.clone(),
            hold,
            current_values,
            base: OperatorBase::new(self.tiling.clone()),
            reader,
        })
    }

    pub fn tiling(&self) -> &Tiling {
        &self.tiling
    }

    /// The operator this fan-out reads.
    ///
    /// For a caller that wants the subgraph rather than a place in it: a slot
    /// is minted fresh on every call, so reaching the input through one would
    /// answer about a node that did not exist a moment ago.
    pub fn with_input<R>(&self, f: impl FnOnce(&dyn TileOperator) -> R) -> R {
        f(&*self.input)
    }

    /// The tile this fan-out most recently served, for a cyclic fan-out;
    /// `None` for an ordinary one, which keeps no memo.
    ///
    /// Reads the cyclic-mode memo rather than pulling the input, so it is safe
    /// wherever the graph is not mid-traversal and observes exactly what the
    /// fan's consumers last saw. A store's value is carried on its fan, so this
    /// is how a version replacing this program reads what its variables hold
    /// without a second channel out of the operator.
    pub fn cached_tile(&self) -> Option<Tile> {
        self.shared
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .reentrancy
            .as_ref()
            .map(|r| r.cached_tile.as_ref().clone())
    }

    /// The id every slot's producer of this fan-out names.
    pub(crate) fn id(&self) -> usize {
        self.shared
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .id
    }

    /// A cyclic fan-out's store, which a test drives as a pipeline breaker. `None` for an
    /// ordinary fan-out, and before the store is subscribed.
    pub(crate) fn store(&self) -> Option<StoreCell> {
        match &self
            .shared
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .producer
        {
            Some(Inner::Store(cell)) => Some(cell.clone()),
            _ => None,
        }
    }

    /// Whether every subscriber has released everything this fan-out could
    /// offer.
    ///
    /// Such a fan-out answers empty from here on: it has told its input that
    /// nothing will be read again, and a `Memo` input drops what it holds in
    /// response. A version replacing another reads this where it would take an
    /// operator over, and what it does with the answer depends on what it wants
    /// the operator for. A binding is what a name reads, so one standing behind a
    /// spent operator is rebuilt: keeping it binds the name to nothing. An
    /// iteration input is taken instead — a recurrence continuing over it wants
    /// the position it reached, which
    /// [`released_position_of`](Self::released_position_of) reports as well from a
    /// spent operator as from a live one, and a spent one is what a finished
    /// iteration looks like. The handover carries such an operator either way: a
    /// store that can no longer produce still holds the value its variables hand
    /// on.
    pub fn released_in_full(&self) -> bool {
        self.shared
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .released
            .is_universal()
    }

    /// The last position the slot that served `reader` released as a prefix, for an output
    /// that is a function of an ordered domain.
    ///
    /// What a version keeping this fan-out has to know to place a recurrence over it where
    /// `reader` is the recurrence's predecessor: a drive told to start anywhere else either
    /// decides a position a second time or waits for one that has gone.
    ///
    /// `None` when that slot released no prefix, when no slot served `reader`, and when the
    /// output is not position-domained, which are one answer to the caller: there is no
    /// position to start above. A drive that finished the iteration is not one of those cases:
    /// the position it got to is kept past the universal release that closed it
    /// ([`ReaderHistory::position`]).
    pub fn released_position_of(&self, reader: SlotReader) -> Option<Position> {
        let shared = self.shared.read().unwrap_or_else(PoisonError::into_inner);
        shared
            .release_of(reader)
            .and_then(|(_, history)| history.position.clone())
    }

    #[cfg(test)]
    pub(crate) fn pending_inherited_keys(&self) -> Vec<Projection> {
        self.shared
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .slots
            .iter()
            .filter(|slot| slot.live())
            .filter_map(|slot| slot.history.as_deref())
            .filter_map(|history| history.pending_completion(self.tiling()))
            .collect()
    }

    /// The most names one slot of this fan-out answers to, over its live, dead and retired
    /// slots.
    #[cfg(test)]
    pub(crate) fn most_names_of_a_slot(&self) -> usize {
        let shared = self.shared.read().unwrap_or_else(PoisonError::into_inner);
        shared
            .slots
            .iter()
            .filter_map(|slot| slot.history.as_deref())
            .chain(
                shared
                    .retired
                    .iter()
                    .flatten()
                    .map(|slot| slot.history.as_ref()),
            )
            .map(|history| history.names.len())
            .max()
            .unwrap_or(0)
    }

    /// What the slot that served `reader` released, live, dead or retired; `None` where no
    /// slot served it.
    pub fn released_by(&self, reader: SlotReader) -> Option<TileGuard> {
        let shared = self.shared.read().unwrap_or_else(PoisonError::into_inner);
        shared.release_of(reader).map(|(guard, _)| guard.clone())
    }

    /// Record that the readers this fan-out's slots served under the nodes `renamed` maps from
    /// are also the readers at the nodes it maps to: a version that keeps a reader, inside a
    /// kept region, keeps its slot, and the version after it names that reader by the kept
    /// version's nodes ([`OpConversionContext::keep_region`]). `version` is the version that names
    /// them so. The slot answers to the names of every version still held, since
    /// branch-and-reload keeps a reader for a second branch that names it by its own nodes, and
    /// drops the names of every version no longer held.
    ///
    /// [`OpConversionContext::keep_region`]: crate::interpreter::operator_conversion::OpConversionContext
    pub fn alias_readers(&self, renamed: &HashMap<NodeId, NodeId>, version: &Version) {
        let mut shared = self.shared.write().unwrap_or_else(PoisonError::into_inner);
        for history in shared.histories_mut() {
            let readers = &mut history.names;
            drop_dead_names(readers);
            let aliases: Vec<Named> = readers
                .iter()
                .filter_map(|named| renamed.get(&named.reader.node))
                .map(|&node| SlotReader { node })
                .filter(|&alias| !serves(readers, alias))
                .map(|alias| Named::new(alias, version))
                .collect();
            readers.extend(aliases);
        }
    }

    /// End a version handover: the slots it found dead, and the ones that died while it was open,
    /// stop holding the reclamation intersection back and are dropped, now that every replacement
    /// has subscribed and started at its predecessor's release.
    pub fn settle_handover(&self) {
        let mut shared = self.shared.write().unwrap_or_else(PoisonError::into_inner);
        shared.retired = None;
        shared.compact();
        drop(shared);
        if self.publisher.is_some() {
            settle_output(&self.shared, self.tiling());
        }
    }

    /// The name of every producer registered with a data source from inside
    /// this fan-out's input chain, nested fan-outs included, when the chain was
    /// subscribed. Empty before the first subscription.
    pub fn source_producers(&self) -> Vec<String> {
        self.shared
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .source_producers
            .clone()
    }

    /// Reopen this fan-out for a fresh set of slots, keeping the inner
    /// producer and everything it has accumulated.
    ///
    /// Across a program reload the dead slots retire, and the handover stays open until
    /// [`settle_handover`](Self::settle_handover): until then every slot that served a reader holds
    /// the reclamation intersection back, dead or alive, so a replacement starts at a guard nothing
    /// has reclaimed past. A subscriber the reload carried forward keeps its guard.
    pub fn reopen(&self) {
        let mut shared = self.shared.write().unwrap_or_else(PoisonError::into_inner);
        shared.retired.get_or_insert_default();
        shared.compact();
    }
}

/// How a handle holds the fan-out it belongs to.
///
/// A downstream reader owns it: the fan-out's state and its input chain must
/// outlive everything that reads them. A recurrence does not, because the
/// operator doing the reading sits *inside* the input chain the fan-out owns —
/// a store's body reading the store's own prior value. Owning it from there
/// closes a cycle through `FanOutShared::producer` that keeps the whole
/// subgraph alive for the life of the process, which across a program reload
/// means every retired version's operators are retained and the release
/// records their producers hold are never handed back.
///
/// Reading through a `Weak` is sound in that position because the read happens only while the
/// fan-out's store is pulled or steps itself ([`Cycle`]), by a caller holding the fan-out, so the
/// fan-out is alive for the whole of it.
#[derive(Clone)]
enum FanHold {
    /// A downstream reader's handle, which owns the fan-out.
    Reader {
        shared: Arc<RwLock<FanOutShared>>,
        // shared-state-ok: the fan-out's own input operator, the same handle as
        // [`FanOut::input`] — a slot is a view of one fan-out, not a second
        // one. It holds an *operator*, not values passed between operators.
        input: Arc<dyn TileOperator>,
    },
    /// A recurrence's handle on a fan-out whose input chain contains it.
    Recurrence {
        shared: Weak<RwLock<FanOutShared>>,
        input: Weak<dyn TileOperator>,
    },
}

/// Why a recurrence's `Weak` is always upgradable where it is read.
const DEAD_RECURRENCE: &str = "a recurrence reads the fan-out whose input chain it sits in, and \
     that read happens only while the fan-out's store is pulled or steps itself";

impl FanHold {
    fn ensure_input(&self, intent_guard: TileGuard, tiling: &Tiling, cx: &mut SubscribeContext) {
        let shared_rc = self.shared();
        // Decide whether *this* call should drive the inner subscribe.
        // `producer.is_none()` is the standard "first subscription" check;
        // in cyclic mode, `!reentrancy.subscribing_inner` makes the path
        // re-entrancy-safe: a sibling-slot subscribe triggered from
        // inside the inner subscribe call sees the flag set and just
        // returns a producer (the outer call will populate `producer`
        // before anyone pulls).
        let should_subscribe = {
            let mut shared = shared_rc.write().unwrap_or_else(PoisonError::into_inner);
            if shared.producer.is_some() {
                false
            } else if let Some(re) = shared.reentrancy.as_mut() {
                if re.subscribing_inner {
                    false
                } else {
                    re.subscribing_inner = true;
                    true
                }
            } else {
                true
            }
        };

        // Drive the inner subscribe (first non-reentrant subscriber only).
        // We must not hold a read of `shared` during `input.subscribe`
        // because that call may synchronously fire the notification closure,
        // which itself borrows `shared`.
        if should_subscribe {
            // RAII: any path out of this block (success or panic) resets
            // `subscribing_inner` to `false`.  Without the guard, a panic
            // from the inner `subscribe` would leave the flag set
            // forever and silently skip every future subscribe attempt
            // on this fan-out.
            let _guard = SubscribingInnerGuard { shared: &shared_rc };
            let shared_weak = Arc::downgrade(&shared_rc);
            cx.begin_source_producers();
            let inner = self.subscribe_input(
                intent_guard,
                Box::new(FanOutInput {
                    slots: None,
                    shared: shared_weak,
                }),
                cx,
            );
            let producers = cx.end_source_producers();
            let mut shared = shared_rc.write().unwrap_or_else(PoisonError::into_inner);
            let (held, cell) = match shared.reentrancy.is_some() {
                true => {
                    let cell = Arc::new(Store::new(inner));
                    (Inner::Store(cell.clone()), Some(cell))
                }
                false => (Inner::Owned(Arc::new(RwLock::new(inner))), None),
            };
            shared.producer = Some(held);
            shared.source_producers = producers;
            drop(shared);
            if let Some(cell) = cell {
                cell.write().enter_cycle(Cycle {
                    shared: Arc::downgrade(&shared_rc),
                    tiling: tiling.clone(),
                });
            }
            // `_guard` drops here, resetting `subscribing_inner`.
        }
    }

    fn shared(&self) -> Arc<RwLock<FanOutShared>> {
        match self {
            FanHold::Reader { shared, .. } => shared.clone(),
            FanHold::Recurrence { shared, .. } => shared.upgrade().expect(DEAD_RECURRENCE),
        }
    }

    /// Read the fan-out's input operator. The cell never leaves `FanHold`, so
    /// the one place an operator handle is shared is the `Reader` field.
    fn with_input<R>(&self, f: impl FnOnce(&dyn TileOperator) -> R) -> R {
        match self {
            FanHold::Reader { input, .. } => f(&**input),
            FanHold::Recurrence { input, .. } => f(&*input.upgrade().expect(DEAD_RECURRENCE)),
        }
    }

    /// Subscribe to the fan-out's input operator, the one use that needs it
    /// mutably.
    fn subscribe_input(
        &self,
        intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        match self {
            FanHold::Reader { input, .. } => input.clone().subscribe(intent_guard, consumer, cx),
            FanHold::Recurrence { input, .. } => input
                .upgrade()
                .expect(DEAD_RECURRENCE)
                .clone()
                .subscribe(intent_guard, consumer, cx),
        }
    }
}

struct FanOutSlot {
    view: Option<Arc<StoreView>>,
    publisher: Option<Publisher>,
    // shared-state-ok: the same operator handle as [`FanOut::input`] and the same
    // mutable state as [`FanOut::shared`] — a slot is a view of one fan-out,
    // not a second one. Operators and their bookkeeping, not values.
    hold: FanHold,
    /// The tiling is the fan-out's, forwarded to every slot of it.
    base: OperatorBase,
    /// The reader this slot serves, named by the version that minted it, and the one it
    /// replaces ([`FanOut::slot_read_by`]).
    reader: Option<(Named, Option<SlotReader>)>,
    current_values: bool,
}

impl FanOutSlot {
    fn shared(&self) -> Arc<RwLock<FanOutShared>> {
        self.hold.shared()
    }
}

impl TileOperator for FanOutSlot {
    impl_operator_base!();

    /// A slot's record fields equal what its shared input's do.
    fn field_correlation(&self, field: &str) -> Option<Vec<TilePathStep>> {
        self.hold.with_input(|op| op.field_correlation(field))
    }

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        self.hold.with_input(|op| visit(share(op)));
        if let Some(Publisher::External(owner)) = &self.publisher {
            owner.with_input(|op| {
                visit(InputEdgeSpec {
                    role: crate::interpreter::operator_graph::EdgeRole::Named("publisher"),
                    ..share(op)
                })
            });
        }
    }

    fn inspect_in(&self, walk: &mut Inspection<'_>) -> InspectNode {
        let id = self
            .shared()
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .id;
        if walk.first_fanout(id) {
            let node = InspectNode::new(format!("FanOut#{id}"))
                .with_tiling(self.tiling().to_string())
                .child("input", self.hold.with_input(|op| op.inspect_in(walk)));
            if let Some(Publisher::External(owner)) = &self.publisher
                && walk.first_fanout(owner.id())
            {
                node.child("publisher", owner.with_input(|op| op.inspect_in(walk)))
            } else {
                node
            }
        } else {
            InspectNode::leaf(format!("→ FanOut#{id}"))
        }
    }

    fn subscribe(
        self: Arc<Self>,
        intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let shared_rc = self.shared();
        if let Some(Publisher::External(owner)) = &self.publisher {
            // Store construction may install a feedback reader on this same
            // output. Finish it before deciding who subscribes the tap.
            FanHold::Reader {
                shared: owner.shared.clone(),
                input: owner.input.clone(),
            }
            .ensure_input(owner.tiling.universal_guard(), &owner.tiling, cx);
        }
        // Register the consumer and reserve its release-guard slot. The slot
        // number lives in the cell the producer holds, so `compact` can renumber.
        let slot = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let (seed, inherited) = {
            let mut shared = shared_rc.write().unwrap_or_else(PoisonError::into_inner);
            slot.store(shared.slots.len(), std::sync::atomic::Ordering::Relaxed);
            let previous = self
                .reader
                .as_ref()
                .and_then(|(_, predecessor)| predecessor.and_then(|p| shared.release_of(p)));
            let inherited = previous.map(|(guard, _)| guard.clone());
            let seed = inherited.as_ref().unwrap_or(&shared.released).clone();
            debug_assert!(
                seed.subsumes(&shared.released),
                "a slot starts past the rows already reclaimed"
            );
            let history = self.reader.as_ref().map(|(name, _)| {
                debug_assert!(
                    shared
                        .slots
                        .iter()
                        .filter(|slot| slot.live())
                        .filter_map(|slot| slot.history.as_deref())
                        .all(|history| !serves(&history.names, name.reader)),
                    "one live slot of a fan-out serves each reader: {:?}",
                    name.reader
                );
                Box::new(ReaderHistory {
                    names: vec![name.clone()],
                    predecessors: previous.map(|(_, history)| history.for_successor(self.tiling())),
                    acknowledged: self.tiling().empty_guard(),
                    position: previous.and_then(|(_, history)| history.position.clone()),
                })
            });
            let port = self.view.as_ref().map_or(0, |view| {
                let views = &mut shared
                    .reentrancy
                    .as_mut()
                    .expect("only cyclic stores have views")
                    .views;
                views.iter().position(|v| v == view).unwrap_or_else(|| {
                    views.push(view.clone());
                    views.len() - 1
                }) + 1
            });
            shared.slots.push(Subscription {
                port,
                subscriber: Arc::downgrade(&slot),
                consumer: Arc::from(consumer),
                release: seed.clone(),
                history,
                current_values: self.current_values,
                snapshot: SnapshotState::default(),
            });
            (seed, inherited)
        }; // the lock is released here before we might call input.subscribe

        self.hold.ensure_input(intent_guard, self.tiling(), cx);
        // The fan-out's own id rather than a fresh one, so every slot's
        // producer reads as the same `FanOut#n`. `ProbeTable` keys on
        // `(node_id, producer_id)`, and that stays unique here because each
        // slot is its own operator with its own `NodeId` — the first
        // component separates them, not the second. Subscribing one slot
        // twice would land both producers in one slot; nothing does, and
        // `FanOut::slot` mints a fresh slot per call.
        let mut base = ProducerBase::new(
            shared_rc.read().unwrap_or_else(PoisonError::into_inner).id,
            self.tiling(),
            self.clone(),
            cx,
        );
        base.inherit_release(seed);
        Box::new(FanOutProducer {
            publisher: self.publisher.clone(),
            base,
            // The producer a subscription hands out holds the fan-out the same
            // way this slot does: a recurrence's producer must not own it
            // either.
            hold: self.hold.clone(),
            named: self.reader.is_some(),
            slot,
            inherited,
        })
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        self.hold.with_input(|op| op.result_correlation())
    }
}

struct FanOutProducer {
    publisher: Option<Publisher>,
    base: ProducerBase,
    /// A recurrence holds its fan-out weakly because the store owns the recurrence.
    hold: FanHold,
    /// Anonymous producers can release without locking the slots again to record reload history.
    named: bool,
    /// Index rewritten at compaction. Its strong token keeps the subscription live.
    // shared-state-ok: which slot this subscription owns — bookkeeping between a
    // producer and the fan-out it subscribed to, not a back channel for data. No
    // tile, tile guard, or program value passes through it; a producer only reads
    // it to index its own release guard, which it would have done with a plain
    // `usize` if dead slots never had to be reclaimed.
    slot: Arc<std::sync::atomic::AtomicUsize>,
    /// The release this subscription started at because its slot replaces a reader across a
    /// reload: that reader's release, read off its slot. `None` for a slot that replaces no
    /// reader of this fan-out, which starts at [`FanOutShared::released`] instead.
    inherited: Option<TileGuard>,
}

impl FanOutProducer {
    fn slot_withheld(&self, after_input_pull: bool) -> TileGuard {
        let obsolete = self.local_obsolete_guard();
        let shared = self.shared();
        let shared = shared.read().unwrap_or_else(PoisonError::into_inner);
        if after_input_pull && !shared.released.is_empty() {
            shared
                .read_since_release
                .store(true, std::sync::atomic::Ordering::Relaxed);
        }
        let index = self.index();
        match shared.slots[index].current_values {
            true => obsolete.union(&shared.slots[index].release),
            false => obsolete,
        }
    }

    /// This producer's current slot number.
    fn index(&self) -> usize {
        self.slot.load(std::sync::atomic::Ordering::Relaxed)
    }

    fn shared(&self) -> Arc<RwLock<FanOutShared>> {
        self.hold.shared()
    }
}

impl Drop for FanOutProducer {
    fn drop(&mut self) {
        // An independently closing output may never see another release.
        // Remove this reader from the ordinary meet before the token drops.
        // During handover counted_slots still protects named predecessors.
        if self.publisher.is_some() {
            let shared = self.shared();
            {
                let mut state = shared.write().unwrap_or_else(PoisonError::into_inner);
                state.slots[self.index()].subscriber = Weak::new();
            }
            settle_output(&shared, self.tiling());
        }
    }
}

/// Outside handover an additional output with no subscribers stops retaining
/// rows. A later subscriber opens a new input on the still-running publisher.
fn settle_output(shared: &Arc<RwLock<FanOutShared>>, tiling: &Tiling) {
    {
        let mut state = shared.write().unwrap_or_else(PoisonError::into_inner);
        if state.retired.is_none() && !state.slots.iter().any(Subscription::live) {
            state.producer = None;
            // A retired reader may have released even future positions.
            // That promise ends with its subscription.
            state.slots.clear();
            state.released = tiling.empty_guard();
            return;
        }
    }
    release_shared(shared);
}

impl TileProducer for FanOutProducer {
    impl_producer_base!();

    /// Record the release as the reader gave it. The release delivered to `release_impl`
    /// can already include the keys this reader inherited.
    fn forward_release(&self, obsolete_guard: TileGuard) {
        if !self.named {
            accumulate_release(self, obsolete_guard);
            return;
        }
        accumulate_release(self, obsolete_guard.clone());
        let shared_rc = self.shared();
        let mut shared = shared_rc.write().unwrap_or_else(PoisonError::into_inner);
        let index = self.index();
        let tiling = self.tiling();
        let history = shared.slots[index]
            .history
            .as_mut()
            .expect("a named subscription has reader history");
        history.acknowledged = history
            .acknowledged
            .union(&obsolete_guard)
            .closed_over(tiling);
    }

    fn snapshot_read(&self) -> Option<SnapshotRead> {
        let shared = self.shared();
        let pending = {
            let mut state = shared.write().unwrap_or_else(PoisonError::into_inner);
            let slot = &mut state.slots[self.index()];
            if !slot.current_values || self.named {
                return None;
            }
            assert!(
                !slot.snapshot.reading,
                "one driver reads a transaction slot at a time"
            );
            slot.snapshot.reading = true;
            std::cell::Cell::new(slot.snapshot.pending)
        };
        Some(SnapshotRead {
            pending,
            shared,
            slot: self.slot.clone(),
        })
    }

    fn inherited_completion(&self) -> Option<(SharedConsumer, Projection)> {
        self.inherited.as_ref()?;
        let shared = self.shared();
        let shared = shared.read().unwrap_or_else(PoisonError::into_inner);
        let slot = &shared.slots[self.index()];
        let pending = slot.history.as_ref()?.pending_completion(self.tiling())?;
        debug_assert!(
            slot.release.subsumes(&pending.guard(self.tiling())),
            "a slot announces only inherited keys that it answers with no rows"
        );
        Some((slot.consumer.clone(), pending))
    }

    fn inherited_release(&self) -> Option<&TileGuard> {
        self.inherited.as_ref()
    }

    /// Visit the shared input when both its handle and its producer can be read immediately.
    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        if let Some(Publisher::External(owner)) = &self.publisher
            && let Some(cell) = owner.store()
            && let Ok(store) = cell.try_read()
        {
            visit("publisher", &**store);
        }
        let shared = match &self.hold {
            FanHold::Reader { shared, .. } => Some(shared.clone()),
            FanHold::Recurrence { shared, .. } => shared.upgrade(),
        };
        let Some(shared) = shared else {
            return;
        };
        let Ok(shared) = try_unpoison(shared.try_read()) else {
            return;
        };
        let input = shared.producer.clone();
        drop(shared);
        match input {
            Some(Inner::Owned(input)) => {
                if let Ok(producer) = try_unpoison(input.try_read()) {
                    visit("input", &**producer);
                }
            }
            Some(Inner::Store(cell)) => {
                if let Ok(input) = cell.try_read() {
                    visit("input", &**input);
                }
            }
            None => {}
        }
    }

    /// A reader slot visits its fan-out's input. A recurrence slot visits nothing: it sits in a
    /// store's cycle, and the walk reaches the store through a reader slot
    /// (`TileProducer::store_read`).
    fn visit_chain_inputs(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        let FanHold::Reader { shared, .. } = &self.hold else {
            return;
        };
        let shared = match &self.publisher {
            Some(Publisher::External(owner)) => &owner.shared,
            Some(Publisher::Feedback(_)) => return,
            None => shared,
        };
        let input = shared
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .producer
            .clone();
        match input {
            Some(Inner::Owned(input)) => {
                visit(
                    "input",
                    &**input.read().unwrap_or_else(PoisonError::into_inner),
                );
            }
            Some(Inner::Store(cell)) => {
                // A walk can reach a store already reserved by this chain.
                if let Ok(input) = cell.try_write() {
                    visit("input", &*input);
                }
            }
            None => {}
        }
    }

    fn store_read(&self) -> Option<StoreRead> {
        if let Some(Publisher::External(owner)) = &self.publisher {
            return Some(StoreRead {
                fan: owner.id(),
                store: owner.store()?,
            });
        }
        let FanHold::Reader { shared, .. } = &self.hold else {
            return None;
        };
        let shared = shared.read().unwrap_or_else(PoisonError::into_inner);
        shared.reentrancy.as_ref()?;
        let Some(Inner::Store(store)) = &shared.producer else {
            return None;
        };
        Some(StoreRead {
            fan: shared.id,
            store: store.clone(),
        })
    }

    fn recurrence_of(&self) -> Option<usize> {
        if let Some(Publisher::Feedback(id)) = &self.publisher {
            return Some(*id);
        }
        match &self.hold {
            FanHold::Recurrence { shared, .. } => shared
                .upgrade()
                .map(|shared| shared.read().unwrap_or_else(PoisonError::into_inner).id),
            FanHold::Reader { .. } => None,
        }
    }

    /// No children: a fan-out's input is one producer however many slots read it, so a
    /// slot does not list it.
    fn add_inspect_children(&self, node: InspectNode, _walk: &mut Inspection<'_>) -> InspectNode {
        node
    }

    /// A cyclic fan-out's cached snapshot, shared by every slot, so counted at the first.
    fn state_info(&self) -> ProducerStateInfo {
        if self.index() != 0 {
            return ProducerStateInfo::default();
        }
        let shared = self.shared();
        let shared = shared.read().unwrap_or_else(PoisonError::into_inner);
        ProducerStateInfo::holding(shared.cached_values())
    }

    fn inspect_in(&self, walk: &mut Inspection<'_>) -> InspectNode {
        if walk.first_fanout(self.producer_id()) {
            let node = walk.producer_node(self);
            let (held, input) = {
                let shared = self.shared();
                let Ok(shared) = inspection_read(&shared, walk) else {
                    return node.annotate("busy");
                };
                (
                    shared.cached_values(),
                    shared
                        .producer
                        .clone()
                        .expect("an inspected slot is subscribed"),
                )
            };
            let node = match held {
                0 => node,
                held => node.with_held_values(held),
            };
            let input = match input {
                Inner::Owned(input) => match inspection_read(&input, walk) {
                    Ok(input) => input.inspect_in(walk),
                    Err(()) => InspectNode::leaf("input, busy"),
                },
                Inner::Store(cell) if walk.diagnostic => cell.inspect_diagnostic(walk),
                // A store stepping itself has its cell borrowed, and is drawn as a leaf then.
                Inner::Store(cell) => match cell.try_read() {
                    Ok(store) => store.inspect_in(walk),
                    Err(_) => InspectNode::leaf("store, stepping".to_string()),
                },
            };
            let node = node.child("input", input);
            if let Some(Publisher::External(owner)) = &self.publisher
                && let Some(cell) = owner.store()
                && walk.first_fanout(owner.id())
            {
                let publisher = if walk.diagnostic {
                    cell.inspect_diagnostic(walk)
                } else if let Ok(store) = cell.try_read() {
                    store.inspect_in(walk)
                } else {
                    InspectNode::leaf("store, stepping")
                };
                node.child("publisher", publisher)
            } else {
                node
            }
        } else {
            InspectNode::leaf(format!("→ {}", self.name()))
        }
    }

    fn restates(&self) -> Restates {
        Restates::Every
    }

    /// A current-value slot's release guard, which [`Cycle::publish`] widens through the store's
    /// frontier with no call of [`release`](TileProducer::release), and which
    /// [`get_impl`](Self::get_impl) removes from every answer. Any other slot's release guard is
    /// its obsolete guard.
    fn withheld_guard(&self) -> TileGuard {
        let held = self.slot_withheld(false);
        match self.base().release_gate.get() {
            Some(gate) => held.union(&gate.issued()),
            None => held,
        }
    }

    /// A cyclic fan-out reads its input whole ([`get_impl`](Self::get_impl)); any other pulls
    /// it at the level it is pulled at.
    fn input_level(&self, _role: &str, level: CurryLevel) -> Option<CurryLevel> {
        let shared = self.shared();
        let shared = shared.read().unwrap_or_else(PoisonError::into_inner);
        match &shared.reentrancy {
            Some(_) => None,
            None => Some(level),
        }
    }

    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        let shared_rc = self.shared();
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let input = shared_rc
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .producer
            .clone()
            .expect("a pulled slot is subscribed");
        // A cyclic store pulls the whole input so its snapshot can answer any sibling. A
        // busy cell may belong to this thread re-entering through the recurrence, the store's
        // own step, or another slot. In all three cases the reader uses the last snapshot.
        let cell = match input {
            Inner::Store(cell) => cell,
            Inner::Owned(input) => {
                let mut answer = input
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .get(projection.guard(self.tiling()));
                answer.remove_guarded(self.slot_withheld(true));
                answer.restrict_to(&projection, self.tiling());
                return answer;
            }
        };
        let snapshot = match cell.try_write() {
            Ok(producer) => {
                let snapshot = Arc::new(producer.get(self.tiling().universal_guard()));
                trace!("{} received {snapshot:?}", self.name());
                shared_rc
                    .write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .reentrancy
                    .as_mut()
                    .expect("a fan-out holding a store is cyclic")
                    .cached_tile = Arc::clone(&snapshot);
                snapshot
            }
            Err(_) => {
                let snapshot = Arc::clone(
                    &shared_rc
                        .read()
                        .unwrap_or_else(PoisonError::into_inner)
                        .reentrancy
                        .as_ref()
                        .expect("a fan-out holding a store is cyclic")
                        .cached_tile,
                );
                trace!("{} serving cached (re-entrant): {snapshot:?}", self.name());
                snapshot
            }
        };
        snapshot.restricted_after_release(&projection, self.tiling(), self.withheld_guard())
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        let shared_rc = self.shared();
        let mut shared = shared_rc.write().unwrap_or_else(PoisonError::into_inner);
        let index = self.index();
        // Union with the existing stored guard so that the accumulated set of
        // delivered data grows monotonically.  Replacing (instead of union-ing)
        // would forget previously-released ranges, causing FanOutSlot to
        // re-deliver data that a consumer has already released.
        let slot = &mut shared.slots[index];
        let accumulated = slot.release.union(&obsolete_guard);
        trace!(
            "{} slot {index} accumulate {:?} + {obsolete_guard:?} = {accumulated:?}",
            self.name(),
            slot.release
        );
        if let Some(history) = slot.history.as_mut() {
            let domain = self.tiling().domain_extent();
            let through = |guard: &TileGuard| {
                let prefix = match guard {
                    TileGuard::Function(FunctionGuard::Domain(rows)) => {
                        rows.as_prefix_in(domain.as_ref())
                    }
                    _ if domain.is_some() => released_rows(guard)?.as_prefix_in(domain.as_ref()),
                    _ => None,
                };
                match prefix {
                    Some(Prefix::Through(last)) => Some(last),
                    _ => None,
                }
            };
            if obsolete_guard.is_universal() {
                // A finite range supplies its own last index. An open stream keeps the
                // position proved by the last release before the terminal one.
                if let Some(last) = domain.as_ref().and_then(last_position_of_range) {
                    history.position = Some(last);
                } else if !slot.release.is_universal()
                    && history
                        .names
                        .iter()
                        .filter_map(|name| name.version.upgrade())
                        .any(|served| served.load(std::sync::atomic::Ordering::Acquire))
                {
                    // A terminal release erases the preceding guard. Retain a cursor
                    // only if all whole rows formed a prefix immediately beforehand.
                    history.position = through(&slot.release);
                }
            } else {
                // A handover also needs the drive's own prefix when absent keys
                // above it leave holes in the accumulated release.
                history.position = history
                    .position
                    .clone()
                    .max(through(&accumulated))
                    .max(through(&obsolete_guard));
            }
        }
        slot.release = accumulated;
        drop(shared);
        release_shared(&shared_rc);
    }
}

/// Whole rows of a release over collection keys. An unsupported shape leaves
/// the set unknown, so a durable diff that needs those rows must fail.
pub(crate) fn released_rows(guard: &TileGuard) -> Option<Predicate> {
    let selection = Projection::of(guard).ok()?;
    match selection {
        Projection::Everything | Projection::Nothing | Projection::Keys { .. } => {
            Some(selection.whole_keys_at(CurryLevel::OUTERMOST))
        }
        _ => None,
    }
}

/// The last position of `extent` where it is a finite range of positions (`Extent::UIntRange`),
/// `None` for any other extent and for an empty or unbounded range.
fn last_position_of_range(extent: &Extent) -> Option<Position> {
    use intervalsets::Bounding as _;
    let Extent::UIntRange(positions) = extent else {
        return None;
    };
    let run = positions.intervals().last()?;
    let bound = run.right()?;
    let last = if bound.is_closed() {
        *bound.value()
    } else {
        bound.value().checked_sub(1)?
    };
    Some(Position::new(Value::index(last)))
}

/// Release upstream what every live slot, and every slot an open handover holds, has released
/// ([`FanOutShared::released`]).
fn release_shared(shared_rc: &Arc<RwLock<FanOutShared>>) {
    let mut shared = shared_rc.write().unwrap_or_else(PoisonError::into_inner);
    // Live subscribers and the slots an open handover holds constrain the release: the ones it
    // retired and the ones that died since. Outside a handover a subscriber whose producer has
    // been dropped never releases again, so counting its guard would hold the intersection
    // wherever that subscriber left it and the input would retain everything from there on.
    let Some(intersection) = shared.common_release() else {
        return;
    };
    // A reader can release output while recovery still needs its history. When the
    // oldest snapshot advances, retry reclamation even if the readers released no new tick.
    let moved = if shared.reentrancy.is_some() {
        let mut oldest = None;
        for slot in shared.counted_slots().filter(|s| s.snapshot.durable_map) {
            if slot.snapshot.reading {
                return;
            }
            if let Some(tick) = slot.snapshot.retained {
                oldest = Some(oldest.map_or(tick, |old: u64| old.min(tick)));
            }
        }
        let old = std::mem::replace(&mut shared.reentrancy.as_mut().unwrap().retained, oldest);
        old.is_some() && old != oldest
    } else {
        false
    };
    let read = *shared.read_since_release.get_mut();
    *shared.read_since_release.get_mut() = false;
    let release = if !moved && intersection == shared.released {
        // An ordinary input may have discovered more members of a released group.
        // An empty callback reclaims them without widening the shared release.
        // At a recurrence an unchanged guard must stop the release cycle.
        if !read || shared.reentrancy.is_some() {
            return;
        }
        None
    } else {
        shared.released = intersection.clone();
        Some(intersection)
    };
    let input = shared.producer.clone();
    drop(shared);
    match input {
        Some(Inner::Owned(producer)) => {
            let producer = producer.write().unwrap_or_else(PoisonError::into_inner);
            producer.release(release.unwrap_or_else(|| producer.tiling().empty_guard()));
        }
        Some(Inner::Store(cell)) => {
            cell.release(release.expect("an unchanged cyclic release stops at the store"))
        }
        None => {}
    }
}

/// An operator that logically forwards data from its input to its
/// consumer, but caches it so that the data doesn't have to be recomputed.
/// This involves storing the current Tile, merging new Tiles in as they arrive,
/// and immediately releasing upstream according to the received Tiles.
pub struct Memo {
    pub input: Arc<dyn TileOperator>,
    /// The tiling is `input`'s, forwarded unchanged.
    base: OperatorBase,
}

impl Memo {
    pub fn new(input: Arc<dyn TileOperator>) -> Self {
        let tiling = input.tiling().clone();
        Self {
            base: OperatorBase::new(tiling),
            input,
        }
    }
}

impl TileOperator for Memo {
    impl_operator_base!();

    /// A memo's record fields equal what its input's do.
    fn field_correlation(&self, field: &str) -> Option<Vec<TilePathStep>> {
        self.input.field_correlation(field)
    }

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let consumer = shared_consumer(consumer);
        let (entry, placement) =
            crate::interpreter::dispatcher::Entry::unplaced(self.input.tiling().clone());
        share_breaker(MemoProducer::new(
            ProducerBase::new(MemoProducer::alloc_id(), self.tiling(), self.clone(), cx)
                .breaking(consumer.clone(), placement),
            self.input.clone().subscribe(
                intent_guard,
                Box::new(entry.inline_through(forwarding_consumer_keeping_keys(&consumer))),
                cx,
            ),
        ))
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        self.input.result_correlation()
    }
}

struct MemoCache {
    tile: Tile,
    dirty: Option<std::collections::HashSet<Value>>,
    removed: Vec<(Value, Value)>,
}

pub(crate) struct MemoProducer {
    // shared-state-ok: a copy excludes the interval between mutation and forwarding
    // the input release. Mutators share this lock through forwarding and drop the state lock first.
    releasing: RwLock<()>,
    base: ProducerBase,
    input: Box<dyn TileProducer>,
    // shared-state-ok: this producer's own state, which `get`, `consume_impl` and `release` change
    // through `&self` on any worker thread; no other operator holds it.
    cached_tile: RwLock<MemoCache>,
    // shared-state-ok: held shared by each consume while it reads the input and exclusively by a
    // release of the input, so a release waits for the consumes in flight; no other operator
    // holds it.
    reading_input: RwLock<()>,
}

impl MemoProducer {
    /// A memo over `input` with an empty cache.
    fn new(base: ProducerBase, input: Box<dyn TileProducer>) -> Self {
        let cached_tile = base.tiling.empty_tile();
        Self {
            releasing: RwLock::new(()),
            base,
            input,
            cached_tile: RwLock::new(MemoCache {
                tile: cached_tile,
                dirty: None,
                removed: Vec::new(),
            }),
            reading_input: RwLock::new(()),
        }
    }

    /// A memo over `input` that nothing subscribed, for a test that builds a chain by hand.
    #[cfg(test)]
    pub(crate) fn over(input: Box<dyn TileProducer>, tiling: &Tiling) -> Self {
        Self::new(ProducerBase::unowned(Self::alloc_id(), tiling), input)
    }

    /// The cache cut to `projection`: it holds whatever was read, which can be more than the
    /// pull asks for.
    fn answer(&self, projection: &Projection) -> Tile {
        let mut answer = {
            let cache = self
                .cached_tile
                .read()
                .unwrap_or_else(PoisonError::into_inner);
            projection.gather(std::borrow::Cow::Borrowed(&cache.tile), self.tiling())
        };
        projection.finish(&mut answer, self.tiling());
        answer
    }
}

/// Where to cut a published memo delta into morsels.
enum MemoCut {
    Single,
    InputKeys(Tile),
    Positions,
}

impl MemoProducer {
    /// Append the input answer and release it before the dispatcher can land this claim's pushes.
    fn consume_input(&self, guard: TileGuard, pushes: Option<&mut Pushes<'_>>) {
        assert!(guard.check_from(self.input.tiling()));
        let projection = guard.projection_for(self);
        // On either path, the memo skips a morsel its input has released only where `complete()`
        // covers it. A memo rebuilt over a slot that inherited its predecessor's release has
        // stated none of that release, so it reads such a morsel: the slot answers its keys with
        // no rows and states them complete.
        if projection == Projection::Nothing
            || (guard_covers(&self.input.obsolete_guard(), &guard)
                && guard_covers(&self.complete(), &guard))
        {
            return;
        }
        // Disjoint field reads can run beside reclamation. A whole-value read
        // holds its input until its consume has finished releasing it.
        let partial = projection.names_part_of_values();
        let _reading = (!partial).then(|| {
            self.reading_input
                .read()
                .unwrap_or_else(PoisonError::into_inner)
        });
        let mut input = self.input.get(guard.clone());
        input.retain_finished_state_fields();
        let mut released = input.to_guard();
        // A static operand can wake this memo while a variant's payload is still
        // growing. Leave cells that no projection can name with the input until
        // the whole row arrives, so a later pull can still read and release them.
        if matches!(
            released,
            TileGuard::Function(FunctionGuard::Codomain(_)) | TileGuard::Or(_)
        ) && names_collection_keys(&released)
            && Projection::of(&released).is_err()
        {
            let Some(whole) = keys_released_whole(&released) else {
                return;
            };
            let keys = Projection::of(&whole).expect("whole keys form a projection");
            input.restrict_to(&keys, self.input.tiling());
            released = whole;
        }
        let pushes = pushes.filter(|p| p.has_readers());
        let cut = match pushes.as_deref() {
            Some(pushes) if !partial => match flat_answer_keys(&input, &guard, &released) {
                Some(keys) if keys.len() > pushes.morsel_rows() => MemoCut::InputKeys(keys.clone()),
                Some(_) => MemoCut::Single,
                None => MemoCut::Positions,
            },
            _ => MemoCut::Single,
        };
        input.compact();
        #[cfg(debug_assertions)]
        if !partial {
            let mut unreleased = input.clone();
            unreleased.remove_guarded(released.clone());
            unreleased.compact();
            debug_assert!(
                !unreleased.holds_a_plain_value(),
                "a memo releases every plain value it takes: {unreleased:?}"
            );
        }

        let write_cache = || {
            self.cached_tile
                .write()
                .unwrap_or_else(PoisonError::into_inner)
        };
        // A field reader must trim under the same lock as reclamation. A whole-value
        // reader holds reading_input and can trim before taking the cache write lock.
        let _forwarding = self
            .releasing
            .read()
            .unwrap_or_else(PoisonError::into_inner);
        let locked = partial.then(write_cache);
        let obsolete = self.local_obsolete_guard();
        if !obsolete.is_empty() {
            input.remove_guarded(obsolete);
            input.compact();
            if partial {
                input.restrict_to(&projection, self.tiling());
            }
        }
        let mut cache = locked.unwrap_or_else(write_cache);
        if let Some(keys) = &mut cache.dirty
            && let Tile::DataFunction { domain, .. } = &input
        {
            keys.extend((0..domain.len()).map(|i| domain.index_at(i)));
        }
        let delta = cache.tile.append(
            input,
            &projection,
            self.tiling(),
            &self.local_obsolete_guard(),
        );

        if let Projection::Keys { level, keys } = &projection {
            let complete = if matches!(cache.tile.deepest_values(), Tile::Scalar(_)) {
                let stated = cache.tile.completion_at(*level);
                debug_assert!(
                    stated.subsumes(&cache.tile.complete_paths_at(*level)),
                    "a scalar memo states every held path before input release"
                );
                stated
            } else {
                cache.tile.complete_paths_at(*level)
            }
            .intersect(keys);
            released =
                released.union(&Projection::keys_at(*level, complete).guard(self.input.tiling()));
        }
        drop(cache);
        self.input.release(released);
        let Some(pushes) = pushes else { return };
        pushes.publish(
            0,
            &delta,
            Some(&self.local_obsolete_guard()),
            |new, rows| match cut {
                MemoCut::InputKeys(keys) => cut_at_keys(
                    new,
                    (0..keys.len()).map(|i| keys.index_at(i)),
                    rows,
                    self.tiling(),
                ),
                // The interval width may far exceed the live row count. Bound speculative cuts
                // without reacquiring the cache to enumerate keys another worker may be appending.
                MemoCut::Positions => {
                    morsels::cut_positions(new, self.tiling().domain_extent().as_ref(), rows, 64)
                }
                MemoCut::Single => vec![new.clone()],
            },
        );
    }
}

/// Only a flat answer contributes whole keys directly. Deleted rows may release input
/// without adding output, and a widened answer may include a peer's in-flight region.
fn flat_answer_keys<'a>(
    input: &'a Tile,
    requested: &TileGuard,
    completed: &TileGuard,
) -> Option<&'a Tile> {
    let Tile::DataFunction {
        domain,
        codomain,
        deleted,
        ..
    } = input
    else {
        return None;
    };
    let TileGuard::Function(FunctionGuard::Domain(keys)) = requested else {
        return None;
    };
    let TileGuard::Function(FunctionGuard::Domain(done)) = completed else {
        return None;
    };
    (!codomain.holds_a_level()
        && deleted.is_empty()
        && !keys.qualifies()
        && !done.qualifies()
        && guard_covers(requested, completed))
    .then_some(domain)
}

impl Breaker for MemoProducer {
    /// A consume caches the answer and releases what it states ([`MemoProducer::consume_input`]).
    ///
    /// Reads the input at `guard` whether or not the cache holds the region, since the caller asks
    /// for the pipeline to run, unless the input has released the region and the memo states it
    /// complete. It wakes no consumer: a consuming memo's only reader is the pipeline the
    /// dispatcher pushes to, and what the consume merged reaches it through the morsels pushed
    /// after the consume.
    fn consume_impl(&self, _: InputId, guard: TileGuard) {
        self.consume_input(guard, None);
    }

    fn consume_for_dispatch(&self, _: InputId, guard: TileGuard, pushes: &mut Pushes<'_>) {
        self.consume_input(guard, Some(pushes));
    }

    fn finish(&self, _: InputId, pushes: &mut Pushes<'_>) {
        // Every input pipeline is closed and every claim is integrated, so the input adds no key
        // and no reader asks for more of a value than the cache took: the cache holds every key
        // complete. A reader of one field of a record leaves the others unconsumed, so the
        // input itself need not be released whole. The statement is spelled `True` because a
        // union of per-key statements need not simplify to it, as for nominal keys whose values
        // are records.
        if let Tile::DataFunction {
            domain_predicate, ..
        } = &mut self
            .cached_tile
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .tile
        {
            *domain_predicate = Predicate::True;
        }
        pushes.push_final(self);
    }

    fn finish_parallel_input(&self) {
        let _forwarding = self
            .releasing
            .read()
            .unwrap_or_else(PoisonError::into_inner);
        self.input.release(self.input.tiling().universal_guard());
    }
    fn input_tiling(&self, _: InputId) -> Tiling {
        self.input.tiling().clone()
    }

    fn input_released(&self, _: InputId) -> TileGuard {
        self.input.obsolete_guard().clone()
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }
}

impl BreakingProducer for MemoProducer {
    /// The region the cached tile states, and what its readers released whole, which they release
    /// only once it is decided. A release of a collection's rows leaves its statement as it was,
    /// but a release of a scalar empties it, so the cache alone no longer states it. A release of
    /// some fields' cells beneath a row leaves the row in the cache, which states it, so only the
    /// keys released whole are added (`keys_released_whole`). The dispatcher removes those keys
    /// from delivery after reserving the newly completed region.
    fn complete(&self) -> TileGuard {
        let stated = self
            .cached_tile
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .tile
            .to_guard();
        let released = self.local_obsolete_guard();
        if released.is_empty() {
            return stated;
        }
        let released = match names_collection_keys(&released) {
            true => match keys_released_whole(&released) {
                Some(keys) => keys,
                None => return stated,
            },
            false => released.clone(),
        };
        stated.union(&released)
    }
}

impl Checkpointed for MemoProducer {
    fn reserve_checkpoint(&self, mode: Reservation) -> Option<Reserved<'_>> {
        let releasing = mode.write(&self.releasing)?;
        let mut state = mode.write(&self.cached_tile)?;
        Some(Box::new(move || {
            let _held = &releasing;
            let name = self.name();
            let guard = self.input.obsolete_guard();
            let MemoCache {
                tile,
                dirty,
                removed,
            } = &mut *state;
            let Some(live) = tile.live_keys() else {
                return checkpoint::detach(name, tile.clone(), vec![guard]);
            };
            let mut indices = Vec::new();
            let mut deleted = Vec::new();
            if let Some(mut pending) = dirty.replace(Default::default()) {
                if !pending.is_empty() {
                    for (i, key) in live.rev() {
                        if pending.remove(&key) {
                            indices.push(i);
                        }
                        if pending.is_empty() {
                            break;
                        }
                    }
                    indices.reverse();
                    deleted.extend(pending);
                }
            } else {
                indices.extend(live.map(|(i, _)| i));
            }
            let rows = (!indices.is_empty()).then(|| tile.checkpoint_rows(&indices));
            let header = tile.statements();
            let removed = std::mem::take(removed);
            Box::new(move || {
                let key = |v| checkpoint::parts::path(vec![v]);
                let mut parts: Vec<_> = deleted.into_iter().map(|k| (key(k), None)).collect();
                if let Some(rows) = rows {
                    for (i, k) in rows
                        .live_keys()
                        .expect("a detached memo batch is a collection")
                    {
                        parts.push((key(k), Some(checkpoint::encode(&name, &rows.row_at(i)))));
                    }
                }
                Snapshot {
                    state: checkpoint::encode(&name, &header),
                    guards: checkpoint::encode("input guards", std::slice::from_ref(&guard)),
                    parts,
                    ranges: removed
                        .into_iter()
                        .map(|(first, last)| key(first)..=key(last))
                        .collect(),
                }
            })
        }))
    }
    fn restore(&self, state: &[u8], guards: &[TileGuard]) {
        self.restore_parts(state, Vec::new(), guards)
            .expect("a memo restores its own checkpoint")
    }
    fn restore_parts(
        &self,
        state: &[u8],
        parts: Vec<(Vec<u8>, Vec<u8>)>,
        _: &[TileGuard],
    ) -> Result<(), String> {
        let name = self.name();
        let header: Tile = checkpoint::try_decode(&name, state)?;
        let mut cache = self
            .cached_tile
            .write()
            .unwrap_or_else(PoisonError::into_inner);
        if matches!(self.tiling(), Tiling::DataFunction { .. }) {
            let rows = parts
                .into_iter()
                .map(|(key, value)| {
                    let [key]: [Value; 1] = checkpoint::parts::read(&key)?
                        .try_into()
                        .map_err(|_| "a memo row has one key")?;
                    Ok((key, checkpoint::try_decode(&name, &value)?))
                })
                .collect::<Result<Vec<(Value, Tile)>, String>>()?;
            Tile::check_parts(self.tiling(), &header, &rows)?;
            cache.tile = Tile::from_parts(&header, rows.into_iter().map(|(_, row)| row));
            cache.dirty = Some(Default::default());
        } else {
            if !parts.is_empty() {
                return Err("unexpected keyed rows in a scalar memo".into());
            }
            if !header.check_from(self.tiling()) || !validate_tile(&header) {
                return Err("a scalar memo must match its output tiling".into());
            }
            cache.tile = header;
        }
        Ok(())
    }
}

impl TileProducer for MemoProducer {
    /// Cut at the cached keys.
    fn morsels(&self, guard: &TileGuard, rows: usize) -> Vec<TileGuard> {
        let cache = self
            .cached_tile
            .read()
            .unwrap_or_else(PoisonError::into_inner);
        let keys = cache.tile.live_keys().into_iter().flatten();
        cut_at_keys(guard, keys.map(|(_, key)| key), rows, self.tiling())
    }

    fn state_info(&self) -> ProducerStateInfo {
        ProducerStateInfo::holding(
            self.cached_tile
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .tile
                .cell_count(),
        )
    }

    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    fn as_breaking(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    fn restates(&self) -> Restates {
        Restates::Every
    }

    fn answers_from_state(&self) -> bool {
        true
    }

    fn get(&self, guard: TileGuard) -> Tile {
        self.checked_get(guard, &|part| self.get_impl(part))
    }

    fn get_impl(&self, guard: TileGuard) -> Tile {
        self.answer(&guard.projection_for(self))
    }

    fn release_impl(&self, guard: TileGuard) {
        // A whole consume takes reading_input before releasing. A waiting
        // checkpoint can exclude new readers of releasing, so use that order here too.
        let _no_reads = self
            .reading_input
            .write()
            .unwrap_or_else(PoisonError::into_inner);
        let _forwarding = self
            .releasing
            .read()
            .unwrap_or_else(PoisonError::into_inner);
        let mut cache = self
            .cached_tile
            .write()
            .unwrap_or_else(PoisonError::into_inner);
        // Releasing complementary fields can complete the release of their row. Apply
        // the accumulated guard so a later whole-row read cannot return its bare key.
        let applied = if matches!(guard, TileGuard::Function(FunctionGuard::Domain(_))) {
            guard.clone()
        } else {
            self.local_obsolete_guard()
        };
        let MemoCache {
            tile,
            dirty,
            removed,
        } = &mut *cache;
        if let Some(keys) = dirty {
            if let TileGuard::Function(FunctionGuard::Domain(p)) = &applied
                && let Some((first, last)) = p.position_bounds()
            {
                removed.push((first.clone(), last.clone()));
                keys.retain(|k| !p.contains(k));
            } else {
                let touched = applied.touched_keys();
                keys.extend(
                    tile.live_keys()
                        .into_iter()
                        .flatten()
                        .map(|(_, k)| k)
                        .filter(|k| touched.contains(k)),
                );
            }
        }
        tile.remove_guarded_stated(applied);
        tile.compact();
        drop(cache);
        self.input.release(guard);
    }
}

#[cfg(test)]
mod nested_projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        ProjectionSpy, ProjectionSpyOp, assert_conforms_beneath, paths_guard, two_levels_of_ints,
    };
    use crate::interpreter::{Predicate, Value};

    fn spy() -> Arc<dyn TileOperator> {
        let (tile, tiling) = two_levels_of_ints();
        Arc::new(ProjectionSpyOp::new(tile, tiling).0)
    }

    #[test]
    fn a_memo_answers_a_projection_of_paths() {
        assert_conforms_beneath(|| Arc::new(Memo::new(spy())));
    }

    fn path(k: u64, j: u64) -> TileGuard {
        paths_guard(Predicate::qualified(
            Predicate::point(Value::index(k)),
            Predicate::point(Value::index(j)),
        ))
    }

    /// A memo consumed at one path reads its input there, answers a second path from a second
    /// read, and a pull of everything after a consume of everything is the input's whole answer:
    /// what it read at the paths merges into the cache with what it reads after.
    #[test]
    fn a_memo_reads_each_path_it_is_consumed_at_and_caches_them() {
        let (tile, tiling) = two_levels_of_ints();
        let (input, pulled, _) = ProjectionSpy::new(tile.clone(), tiling.clone());
        let producer = MemoProducer::over(Box::new(input), &tiling);
        for (k, j) in [(0, 1), (1, 0)] {
            let mut expected = tile.clone();
            expected.restrict_to(&Projection::of(&path(k, j)).unwrap(), &tiling);
            producer.consume_in_pipeline(InputId::ONLY, path(k, j));
            assert_eq!(producer.get(path(k, j)), expected);
        }
        assert_eq!(
            pulled.read().unwrap_or_else(PoisonError::into_inner)[..2],
            [path(0, 1), path(1, 0)]
        );
        let cells = |tile: &Tile| {
            let mut live = tile.clone();
            live.compact();
            let paths = live.paths_at(CurryLevel::new(1));
            let Tile::Scalar(ColumnValue::Ints(values)) = live.values_at(CurryLevel::new(2)) else {
                panic!("ints beneath two levels: {live:?}")
            };
            let mut cells: Vec<(Vec<Value>, i64)> = paths
                .into_iter()
                .zip(values.as_small().unwrap().iter().copied())
                .collect();
            cells.sort_by(|a, b| a.0.partial_cmp(&b.0).expect("positions are ordered"));
            cells
        };
        producer.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        let whole = producer.get(tiling.universal_guard());
        assert_eq!(
            cells(&whole),
            cells(&tile),
            "a merge appends the paths it adds"
        );
        assert!(whole.is_terminal());
    }

    /// Settling the last leaf closes its group and the enclosing row. An empty sibling
    /// then closes the outer domain without replaying any of the first row's paths.
    #[test]
    fn nested_memo_publishes_each_enclosing_row_end() {
        use crate::interpreter::dispatcher::{Dispatcher, Next, PipelineId};
        use crate::interpreter::tile_operators::test_helpers::push_to;
        use crate::interpreter::{BaseType, Extent};
        let collection = |n, values| Tiling::data_function(Extent::uint_range(n), values);
        let tiling = collection(
            2,
            collection(1, collection(2, Tiling::cells(Extent::Base(BaseType::Int)))),
        );
        // 0 -> {0 -> {0 -> 7, 1 -> 8}}, 1 -> {}
        let leaves = Tile::data_function(
            Tile::from_indices(vec![0, 1]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![7, 8]))),
            Predicate::True,
            Default::default(),
        );
        let groups = Tile::grouped(
            vec![0, 1],
            Tile::from_indices(vec![0]),
            Box::new(leaves),
            Predicate::True,
            Default::default(),
        );
        let tile = Tile::data_function(
            Tile::from_indices(vec![0, 1]),
            Box::new(groups),
            Predicate::True,
            Default::default(),
        );
        let mut memo = MemoProducer::over(
            Box::new(ProjectionSpy::new(tile, tiling.clone()).0),
            &tiling,
        );
        push_to(&mut memo, &[1]);
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], 1).with_source(&memo);
        let consume = |claim: Projection, expected: Projection| {
            let mut pushes = dispatcher.pushes(PipelineId(0));
            memo.consume_for_dispatch(InputId::ONLY, claim.guard(&tiling), &mut pushes);
            dispatcher.land(pushes);
            let mut emitted = Projection::Nothing;
            while let Next::Morsel(morsel) = dispatcher.try_claim(Some(PipelineId(1))) {
                let part = Projection::of(&morsel.guard).unwrap();
                assert_eq!(emitted.intersect(&part), Projection::Nothing);
                emitted = emitted.union(&part);
                dispatcher.acknowledge(morsel);
            }
            assert_eq!(emitted.minus(&expected), Projection::Nothing);
            assert_eq!(expected.minus(&emitted), Projection::Nothing);
        };
        let path = |p: &[u64]| {
            let keys: Vec<_> = p.iter().copied().map(Value::index).collect();
            Projection::keys_at(CurryLevel::new(p.len() - 1), Predicate::exactly(&keys))
        };
        let first = path(&[0, 0, 1]);
        let row = path(&[0]);
        consume(first.clone(), first.clone());
        consume(path(&[0, 0, 0]), row.minus(&first));
        assert!(guard_covers(&memo.complete(), &row.guard(&tiling)));
        assert!(!memo.complete().is_universal());
        consume(path(&[1]), Projection::Everything.minus(&row));
        assert!(memo.complete().is_universal());
    }

    #[test]
    fn a_memo_releases_deleted_rows_but_publishes_only_the_surviving_answer() {
        use crate::interpreter::dispatcher::{Dispatcher, Next, PipelineId};
        use crate::interpreter::tile_operators::test_helpers::{
            TestTileProducer, indices_between, int_list_column, push_to,
        };
        use crate::interpreter::{BaseType, Extent};

        let tiling = Tiling::data_function(
            Extent::uint_range(4),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let mut tile = int_list_column(vec![1, 2], Predicate::False);
        tile.remove_guarded(indices_between(2, 2));
        let mut memo = MemoProducer::over(
            Box::new(TestTileProducer::new(tile, tiling.clone())),
            &tiling,
        );
        push_to(&mut memo, &[1]);
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], 4).with_source(&memo);
        let mut pushes = dispatcher.pushes(PipelineId(0));
        memo.consume_for_dispatch(InputId::ONLY, tiling.universal_guard(), &mut pushes);
        dispatcher.land(pushes);
        assert!(guard_covers(
            &memo.input.obsolete_guard(),
            &indices_between(1, 2)
        ));
        let Next::Morsel(morsel) = dispatcher.try_claim(Some(PipelineId(1))) else {
            panic!("the surviving row is ready")
        };
        assert_eq!(morsel.guard, indices_between(1, 1));
        dispatcher.acknowledge(morsel);
        assert_eq!(dispatcher.outstanding(PipelineId(1)), 0);
    }

    /// A memo consumed at the paths of two rows releases what its input states complete of
    /// them, a path it holds none of included: all of a row the input calls complete, and of a
    /// row complete in part only the paths the input calls complete.
    #[test]
    fn a_memo_consumed_at_paths_releases_what_its_input_states_complete() {
        use crate::interpreter::{BaseType, Extent};
        use bit_set::BitSet;
        let point = |k: u64| Predicate::point(Value::index(k));
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::data_function(
                Extent::uint_range(3),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        // Each row holds its positions 0 and 1. Row 0 is complete, its position 2 included,
        // and of row 1 the positions 0 and 1 are.
        let tile = Tile::data_function(
            Tile::from_indices(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::from_indices(vec![0, 1, 0, 1]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![0, 1, 10, 11]))),
                Predicate::qualified(point(1), point(0).union(&point(1))),
                BitSet::new(),
            )),
            point(0),
            BitSet::new(),
        );
        let (input, _, released) = ProjectionSpy::new(tile, tiling.clone());
        let memo = MemoProducer::over(Box::new(input), &tiling);

        let every = point(0).union(&point(1)).union(&point(2));
        memo.consume_in_pipeline(
            InputId::ONLY,
            paths_guard(Predicate::qualified(
                point(0).union(&point(1)),
                every.clone(),
            )),
        );
        let expected = Predicate::qualified(point(0), every)
            .union(&Predicate::qualified(point(1), point(0).union(&point(1))));
        let releases = released.read().unwrap_or_else(PoisonError::into_inner);
        let Some(Ok(Projection::Keys { level, keys })) = releases.last().map(Projection::of) else {
            panic!("a consume releases paths: {releases:?}")
        };
        assert_eq!(level, CurryLevel::new(1));
        assert!(
            keys.subsumes(&expected) && expected.subsumes(&keys),
            "released {keys:?}, not {expected:?}"
        );
        let open = Predicate::qualified(point(1), point(2));
        assert!(
            releases.iter().all(|guard| match Projection::of(guard) {
                Ok(Projection::Keys { keys, .. }) => keys.intersect(&open).is_false(),
                _ => false,
            }),
            "a path the input does not call complete stays held by it: {releases:?}"
        );
    }

    #[test]
    fn a_fan_out_slot_answers_a_projection_of_paths() {
        assert_conforms_beneath(|| FanOut::new(spy()).slot());
    }

    /// A cyclic fan-out reads its input whole, so it declares a whole read at any level; any
    /// other passes the level it is pulled at to its input.
    #[test]
    fn a_cyclic_fan_out_declares_a_whole_read_of_its_input() {
        let level = CurryLevel::new(1);
        let declared = |fan: FanOut| {
            let slot = fan.slot();
            let guard = slot.tiling().universal_guard();
            let producer =
                slot.clone()
                    .clone()
                    .subscribe(guard, Box::new(|| {}), &mut Default::default());
            producer.input_level("input", level)
        };
        assert_eq!(declared(FanOut::new_cyclic(spy())), None);
        assert_eq!(declared(FanOut::new(spy())), Some(level));
    }
}

#[cfg(test)]
mod tests {

    use super::*;
    use crate::interpreter::tile_operators::test_helpers::SharedCounter as Cell;
    use std::collections::VecDeque;
    use std::sync::Arc;
    use std::sync::RwLock;

    use bit_set::BitSet;

    use crate::interpreter::tile_operators::test_helpers::QuietSpy;
    use crate::interpreter::tile_operators::{Constant, SubscribeContext};
    use crate::interpreter::{BaseType, ColumnValue, Extent, Value};

    #[rstest_log::rstest]
    #[timeout(std::time::Duration::from_secs(10))]
    fn diagnostic_store_read_does_not_settle_pending_releases() {
        use super::test_helpers::TestTileProducer;

        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let producer = TestTileProducer::new(tiling.empty_tile(), tiling);
        let store = Store::new(Box::new(producer));
        let _pending = store.pending.write().unwrap();
        let options = VizOptions::default();
        let tree = store.inspect_diagnostic(&mut Inspection::diagnostic(&options));
        assert!(crate::pretty_tree::render(&tree).contains("TestTile"));
    }

    #[test]
    fn discarded_arms_leave_one_reader_direct() {
        let input = Arc::new(Constant::new(Value::int(7), Extent::Base(BaseType::Int)));
        let mut readers = InputReaders::new(input.clone());
        let discarded = readers.reader();
        let kept = readers.reader();
        drop(discarded);
        drop(readers.reader());
        readers.finish();
        assert_eq!(kept.operator_id(), input.operator_id());
        assert_eq!(kept.kind(), input.kind());
        let mut cx = SubscribeContext::new();
        let producer = kept.subscribe(input.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        assert_eq!(
            producer.get(input.tiling().universal_guard()).value_at(0),
            Some(Value::int(7))
        );
    }

    #[test]
    fn all_retained_readers_share_one_memo_through_distinct_slots() {
        let input = Arc::new(Constant::new(Value::int(7), Extent::Base(BaseType::Int)));
        let mut readers = InputReaders::new(input);
        let first = readers.reader();
        drop(readers.reader());
        let second = readers.reader();
        let third = readers.reader();
        readers.finish();
        let mut slots = std::collections::HashSet::new();
        let mut memos = std::collections::HashSet::new();
        for edge in [first, second, third] {
            assert_eq!(edge.kind(), "FanOutSlot");
            slots.insert(edge.operator_id().unwrap());
            edge.visit_inputs(&mut |input| {
                assert_eq!(input.target.kind(), "Memo");
                memos.insert(input.target.operator_id().unwrap());
            });
        }
        assert_eq!(slots.len(), 3);
        assert_eq!(memos.len(), 1);
    }

    #[test]
    fn inspection_expands_the_first_slot_reached_from_its_root() {
        let extent = Extent::Base(BaseType::Int);
        let fan = FanOut::new(Arc::new(Constant::new(Value::int(7), extent)));
        let first = fan.slot();
        let second = fan.slot();
        let third = fan.slot();
        let options = VizOptions::default();
        let mut cx = SubscribeContext::new();
        let _first_reader =
            first.subscribe(fan.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        let root = Arc::new(MakeRecord::new_named(vec![
            ("a".into(), second),
            ("b".into(), third),
        ]));
        let producer =
            root.clone()
                .subscribe(root.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        for _ in 0..2 {
            for tree in [root.inspect(&options), producer.inspect(&options)] {
                assert_eq!(tree.children.len(), 2);
                let expanded = &tree.children[0].1;
                let reference = &tree.children[1].1;
                assert_eq!(expanded.children.len(), 1);
                assert_eq!(expanded.children[0].0, "input");
                assert_eq!(reference.label, format!("→ {}", expanded.label));
                assert!(reference.children.is_empty());
            }
        }
    }

    #[test]
    fn reopening_a_fan_out_drops_dead_slots_and_renumbers_the_rest() {
        let extent = Extent::Base(BaseType::Int);
        let fan = FanOut::new(std::sync::Arc::new(Constant::new(
            Value::int(1),
            extent.clone(),
        )));
        let mut cx = SubscribeContext::new();
        let tiling = Tiling::cells(extent);

        let first =
            fan.slot()
                .clone()
                .clone()
                .subscribe(tiling.empty_guard(), Box::new(|| {}), &mut cx);
        let second =
            fan.slot()
                .clone()
                .clone()
                .subscribe(tiling.empty_guard(), Box::new(|| {}), &mut cx);
        assert_eq!(
            fan.shared
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .slots
                .len(),
            2
        );

        // Distinguish the survivor's guard from the empty one the dead slot holds.
        let mine = TileGuard::Scalar(Predicate::True);
        second.release(mine.clone());
        drop(first);

        fan.reopen();

        let shared = fan.shared.read().unwrap_or_else(PoisonError::into_inner);
        assert_eq!(shared.slots.len(), 1, "the dead slot is gone");
        assert!(
            shared.slots[0].history.is_none(),
            "anonymous readers keep no reload history"
        );
        assert_eq!(
            shared.slots[0].release, mine,
            "the survivor's guard moved with it, and it reads its new slot"
        );
    }

    /// The positions of a stream: `UInt` keys over `Int` values.
    fn positions() -> Tiling {
        Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int)))
    }

    fn released_points(points: &[u64]) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::union_all(
            points
                .iter()
                .map(|&p| Predicate::point(Value::UInt(p)))
                .collect(),
        )))
    }

    fn released_through(last: u64) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(Value::UInt(
            last,
        ))))
    }

    /// A fan-out over a stream of positions, whose slots a test keys by reader.
    fn keyed_fan() -> FanOut {
        let (input, _, _) =
            test_helpers::ProjectionSpyOp::new(positions().empty_tile(), positions());
        FanOut::new(Arc::new(input))
    }

    fn a_reader() -> SlotReader {
        SlotReader::new(NodeId::fresh())
    }

    thread_local! {
        /// Names the readers of every test that holds no version of its own; held for the
        /// whole test.
        static HELD: Version = Version::default();
    }

    fn read_by(
        fan: &FanOut,
        reader: SlotReader,
        predecessor: Option<SlotReader>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        HELD.with(|version| read_in(fan, reader, predecessor, version, cx))
    }

    /// [`read_by`] in `version`.
    fn read_in(
        fan: &FanOut,
        reader: SlotReader,
        predecessor: Option<SlotReader>,
        version: &Version,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        fan.slot_read_by(reader, predecessor, version).subscribe(
            positions().empty_guard(),
            Box::new(|| {}),
            cx,
        )
    }

    /// A reader a reload rebuilds starts at the release of the reader it replaces, read off
    /// that reader's slot, and not at the intersection a lagging sibling holds back.
    #[test]
    fn a_rebuilt_reader_starts_at_its_predecessors_release_not_a_lagging_siblings() {
        let fan = keyed_fan();
        let mut sched = SubscribeContext::new();
        let (fast, lagging) = (a_reader(), a_reader());
        let fast_read = read_by(&fan, fast, None, &mut sched);
        let lagging_read = read_by(&fan, lagging, None, &mut sched);
        fast_read.release(released_through(9));
        lagging_read.release(released_through(4));
        drop(fast_read);
        fan.reopen();

        let rebuilt = a_reader();
        let _rebuilt_read = read_by(&fan, rebuilt, Some(fast), &mut sched);
        assert_eq!(fan.released_by(rebuilt), Some(released_through(9)));
        assert_eq!(
            fan.released_position_of(rebuilt),
            Some(Position::new(Value::UInt(9)))
        );
        assert_eq!(
            fan.shared
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released,
            released_through(4),
            "the intersection only reclaims, and the lagging sibling holds it back"
        );
    }

    /// Two readers a reload rebuilds each start at their own predecessor's release: one that
    /// finished through 9 does not restart at 4 because the other stopped there.
    #[test]
    fn two_rebuilt_readers_each_start_at_their_own_predecessors_release() {
        let fan = keyed_fan();
        let mut sched = SubscribeContext::new();
        let (fast, slow) = (a_reader(), a_reader());
        let fast_read = read_by(&fan, fast, None, &mut sched);
        let slow_read = read_by(&fan, slow, None, &mut sched);
        fast_read.release(released_through(9));
        slow_read.release(released_through(4));
        drop((fast_read, slow_read));
        fan.reopen();

        let (fast_again, slow_again) = (a_reader(), a_reader());
        let _fast = read_by(&fan, fast_again, Some(fast), &mut sched);
        let _slow = read_by(&fan, slow_again, Some(slow), &mut sched);
        assert_eq!(fan.released_by(fast_again), Some(released_through(9)));
        assert_eq!(fan.released_by(slow_again), Some(released_through(4)));
    }

    /// A release with holes is carried exactly: positions 0 and 2 released and 1 not, so the
    /// rebuilt reader still reads 1. No prefix is released, so there is no position to resume
    /// past.
    #[test]
    fn a_release_with_holes_is_carried_exactly() {
        let fan = keyed_fan();
        let mut sched = SubscribeContext::new();
        let first = a_reader();
        let read = read_by(&fan, first, None, &mut sched);
        read.release(released_points(&[0, 2]));
        drop(read);
        fan.reopen();

        let rebuilt = a_reader();
        let _read = read_by(&fan, rebuilt, Some(first), &mut sched);
        assert_eq!(fan.released_by(rebuilt), Some(released_points(&[0, 2])));
        assert_eq!(fan.released_position_of(rebuilt), None);
    }

    /// A reader with no predecessor on this fan-out starts at what the fan-out has reclaimed.
    #[test]
    fn a_reader_with_no_predecessor_starts_at_what_the_fan_out_reclaimed() {
        let fan = keyed_fan();
        let mut sched = SubscribeContext::new();
        let read = read_by(&fan, a_reader(), None, &mut sched);
        read.release(released_through(3));
        drop(read);
        fan.reopen();
        fan.settle_handover();

        let new = a_reader();
        let _read = read_by(&fan, new, Some(a_reader()), &mut sched);
        assert_eq!(fan.released_by(new), Some(released_through(3)));
    }

    #[test]
    fn published_output_settles_a_retired_reader_without_another_delivery() {
        let fan = keyed_fan();
        let fan = fan.published_by(&Arc::new(keyed_fan()), false);
        let mut cx = SubscribeContext::new();
        let slow = read_by(&fan, a_reader(), None, &mut cx);
        let fast = read_by(&fan, a_reader(), None, &mut cx);
        fast.release(released_points(&[0, 2]));
        fan.reopen();
        drop(slow);
        assert!(
            fan.shared.read().unwrap().released.is_empty(),
            "a replacement is still entitled to the retired slot's rows"
        );
        fan.settle_handover();
        assert_eq!(
            fan.shared.read().unwrap().released,
            released_points(&[0, 2]),
            "the surviving reader alone constrains reclamation after handover"
        );
    }

    /// The slots a handover retires hold the reclamation intersection back until it settles,
    /// so a live sibling's release in between reclaims nothing the replacement still reads.
    #[test]
    fn retired_slots_hold_reclamation_back_until_the_handover_settles() {
        let fan = keyed_fan();
        let mut sched = SubscribeContext::new();
        let retiring = read_by(&fan, a_reader(), None, &mut sched);
        let live = read_by(&fan, a_reader(), None, &mut sched);
        retiring.release(released_through(4));
        drop(retiring);
        fan.reopen();

        live.release(released_through(9));
        assert_eq!(
            fan.shared
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released,
            released_through(4)
        );
        fan.settle_handover();
        live.release(released_through(10));
        assert_eq!(
            fan.shared
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released,
            released_through(10)
        );
    }

    /// A slot that dies after the handover begins holds the reclamation intersection back until
    /// the handover settles. A slot under an operator the new version declined dies so, when the
    /// offer is released. A replacement that subscribes first releases past it, and a later
    /// replacement still starts at its predecessor's release. Once the handover settles, the dead
    /// slots stop counting.
    #[rstest::rstest]
    #[case::sibling_survives(false)]
    #[case::sibling_rebuilt(true)]
    fn a_slot_that_dies_during_the_handover_holds_reclamation_back_until_it_settles(
        #[case] rebuild_sibling: bool,
    ) {
        let fan = keyed_fan();
        let mut sched = SubscribeContext::new();
        let (ahead, behind) = (a_reader(), a_reader());
        let ahead_read = read_by(&fan, ahead, None, &mut sched);
        let behind_read = read_by(&fan, behind, None, &mut sched);
        ahead_read.release(released_through(9));
        behind_read.release(released_through(4));
        fan.reopen();
        drop(behind_read);
        let ahead_read = if rebuild_sibling {
            drop(ahead_read);
            read_by(&fan, a_reader(), Some(ahead), &mut sched)
        } else {
            ahead_read
        };
        ahead_read.release(released_through(10));
        assert_eq!(
            fan.shared
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released,
            released_through(4)
        );
        let behind_again = a_reader();
        let behind_read_again = read_by(&fan, behind_again, Some(behind), &mut sched);
        assert_eq!(fan.released_by(behind_again), Some(released_through(4)));
        fan.settle_handover();
        behind_read_again.release(released_through(10));
        assert_eq!(
            fan.shared
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released,
            released_through(10)
        );
    }

    #[test]
    fn a_new_plan_replays_unclaimed_inheritance() {
        use crate::interpreter::dispatcher::{Dispatcher, Entry, Landing, PipelineId};
        let fan = keyed_fan();
        let mut cx = SubscribeContext::new();
        let old = a_reader();
        let predecessor = read_by(&fan, old, None, &mut cx);
        let first = released_through(4);
        predecessor.release(first.clone());
        drop(predecessor);
        fan.reopen();

        let (entry, place) = Entry::unplaced(positions());
        let reader = HELD.with(|v| {
            fan.slot_read_by(a_reader(), Some(old), v).subscribe(
                positions().empty_guard(),
                Box::new(entry),
                &mut cx,
            )
        });
        fan.settle_handover();
        let pipeline = PipelineId(0);
        place.set(Some(pipeline));
        let announce = |plan: &Dispatcher| {
            let pending: Vec<_> = reader.inherited_completion().into_iter().collect();
            Landing::inherited_arrivals(plan, &pending)
        };
        {
            let plan = Dispatcher::new(vec![vec![]], 1);
            let arrivals = announce(&plan);
            assert_eq!(arrivals.len(), 1);
            plan.queue_for(pipeline, &arrivals[0].guard);
            assert_eq!(plan.outstanding(pipeline), 1);
            // Pause at a drained boundary with the morsel still unclaimed.
        }

        let plan = Dispatcher::new(vec![vec![]], 1);
        let mut arrivals = announce(&plan);
        assert_eq!(arrivals.len(), 1);
        let guard = arrivals.pop().unwrap().guard;
        assert_eq!(guard, first);
        reader.release(guard);
        assert!(reader.inherited_completion().is_none());
    }

    /// A slot for `reader` replacing `predecessor`, whose deliveries `arrivals` records, and
    /// the consumer the fan-out registered for it.
    fn read_recorded(
        fan: &FanOut,
        tiling: &Tiling,
        reader: SlotReader,
        predecessor: Option<SlotReader>,
        arrivals: &Arrivals,
        cx: &mut SubscribeContext,
    ) -> (Box<dyn TileProducer>, SharedConsumer) {
        let read = HELD.with(|version| {
            fan.slot_read_by(reader, predecessor, version).subscribe(
                tiling.empty_guard(),
                arrivals.consumer(Box::new(|| {})),
                cx,
            )
        });
        let consumer = fan
            .shared
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .slots
            .last()
            .expect("the slot registered a consumer")
            .consumer
            .clone();
        (read, consumer)
    }

    /// Replay a pending statement, then deliver a separate fresh region. The reader should
    /// observe the fresh delivery exactly as given, without inherited keys attached to it.
    fn inherited_at_start(
        reader: &dyn TileProducer,
        consumer: &SharedConsumer,
        arrivals: &Arrivals,
        region: &Projection,
    ) -> Projection {
        if let Some((to, inherited)) = reader.inherited_completion() {
            crate::interpreter::dispatcher::notify_for_test(&*to, &inherited);
        }
        let inherited = arrivals.take();
        crate::interpreter::dispatcher::notify_for_test(&**consumer, region);
        let fresh = arrivals.take();
        assert_eq!(&fresh, region);
        inherited
    }

    fn keys_through(last: u64) -> Projection {
        Projection::admitting(Predicate::at_or_below(Value::UInt(last)))
    }

    fn key(k: u64) -> Projection {
        Projection::admitting(Predicate::point(Value::UInt(k)))
    }

    /// A compaction that drops a dead slot ahead of two announcing slots renumbers them, and
    /// each rebuilt reader still announces its own slot's inherited keys at startup.
    #[test]
    fn an_announcement_follows_its_slot_past_a_compacted_dead_slot() {
        let fan = keyed_fan();
        let mut sched = SubscribeContext::new();
        let (first, second) = (a_reader(), a_reader());
        let first_read = read_by(&fan, first, None, &mut sched);
        let second_read = read_by(&fan, second, None, &mut sched);
        first_read.release(released_through(4));
        second_read.release(released_points(&[9]));
        drop((first_read, second_read));
        fan.reopen();

        let ahead = read_by(&fan, a_reader(), None, &mut sched);
        let (first_arrivals, second_arrivals) = (Arrivals::new(), Arrivals::new());
        let (first_again, first_consumer) = read_recorded(
            &fan,
            &positions(),
            a_reader(),
            Some(first),
            &first_arrivals,
            &mut sched,
        );
        let (second_again, second_consumer) = read_recorded(
            &fan,
            &positions(),
            a_reader(),
            Some(second),
            &second_arrivals,
            &mut sched,
        );
        fan.settle_handover();
        drop(ahead);
        fan.reopen();
        assert_eq!(
            fan.shared
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .slots
                .len(),
            2,
            "the dead slot is gone"
        );

        assert_eq!(
            inherited_at_start(&*first_again, &first_consumer, &first_arrivals, &key(6)),
            keys_through(4)
        );
        assert_eq!(
            inherited_at_start(&*second_again, &second_consumer, &second_arrivals, &key(6)),
            key(9)
        );
    }

    #[test]
    fn a_rebuilt_reader_acknowledges_only_its_inherited_variant_arm_on_startup() {
        let tiling = Tiling::Union(crate::ccl::TagMap::from_positional(vec![
            positions(),
            positions(),
        ]));
        let guard = TileGuard::Union(crate::ccl::TagMap::from_positional(vec![
            released_through(4),
            positions().empty_guard(),
        ]));
        let want = Projection::of(&guard).unwrap();
        let (op, _, _) = test_helpers::ProjectionSpyOp::new(tiling.empty_tile(), tiling.clone());
        let fan = FanOut::new(Arc::new(op));
        let mut cx = SubscribeContext::new();
        let old = a_reader();
        let (first, _) = read_recorded(&fan, &tiling, old, None, &Arrivals::new(), &mut cx);
        first.release(guard.clone());
        fan.reopen();
        drop(first);
        let arrivals = Arrivals::new();
        let (replacement, _) =
            read_recorded(&fan, &tiling, a_reader(), Some(old), &arrivals, &mut cx);
        fan.settle_handover();
        let (consumer, pending) = replacement
            .inherited_completion()
            .expect("startup has work without a new row");
        assert_eq!(pending, want);
        crate::interpreter::dispatcher::notify_for_test(&*consumer, &pending);
        assert_eq!(arrivals.take(), want);
        replacement.release(guard);
        assert!(replacement.inherited_completion().is_none());
    }

    /// A slot that died before the handover retires with what the fan-out reclaimed since, and
    /// its replacement starts there. Its reader never received those rows, so the replacement
    /// announces only what the dead slot released itself.
    #[test]
    fn an_announcement_names_only_what_a_slot_dead_before_the_handover_released() {
        let fan = keyed_fan();
        let mut sched = SubscribeContext::new();
        let dead = a_reader();
        let dead_read = read_by(&fan, dead, None, &mut sched);
        let live = read_by(&fan, a_reader(), None, &mut sched);
        dead_read.release(released_through(4));
        drop(dead_read);
        live.release(released_through(9));
        assert_eq!(
            fan.shared
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released,
            released_through(9)
        );
        fan.reopen();

        let arrivals = Arrivals::new();
        let rebuilt = a_reader();
        let (read, consumer) = read_recorded(
            &fan,
            &positions(),
            rebuilt,
            Some(dead),
            &arrivals,
            &mut sched,
        );
        assert_eq!(fan.released_by(rebuilt), Some(released_through(9)));
        assert_eq!(
            inherited_at_start(&*read, &consumer, &arrivals, &key(12)),
            keys_through(4),
            "positions 5 through 9 are announced by no one"
        );
    }

    /// A predecessor that released one field's cells at a key, besides keys whole, hands its
    /// replacement an announcement of the whole keys alone. A release of cells shrinks no
    /// announced key, and a release of the key ends its announcement.
    #[test]
    fn an_announcement_names_the_keys_a_release_of_cells_leaves_whole() {
        let int = || Tiling::cells(Extent::Base(BaseType::Int));
        let tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::Record(HashMap::from([("_0".into(), int()), ("_1".into(), int())])),
        );
        let (input, _, _) = test_helpers::ProjectionSpyOp::new(tiling.empty_tile(), tiling.clone());
        let fan = FanOut::new(Arc::new(input));
        let mut sched = SubscribeContext::new();
        let cells = |field: &str, at: u64| {
            let other = if field == "_0" { "_1" } else { "_0" };
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                HashMap::from([
                    (
                        field.into(),
                        TileGuard::Scalar(Predicate::qualified(
                            Predicate::point(Value::UInt(at)),
                            Predicate::True,
                        )),
                    ),
                    (other.into(), TileGuard::Scalar(Predicate::False)),
                ]),
            ))))
        };
        let keys = |k| TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(k))));

        let first = a_reader();
        let arrivals = Arrivals::new();
        let (first_read, _) = read_recorded(&fan, &tiling, first, None, &arrivals, &mut sched);
        first_read.release(keys(0).union(&cells("_0", 1)));
        drop(first_read);
        fan.reopen();

        let (read, consumer) = read_recorded(
            &fan,
            &tiling,
            a_reader(),
            Some(first),
            &arrivals,
            &mut sched,
        );
        assert_eq!(
            inherited_at_start(&*read, &consumer, &arrivals, &key(5)),
            key(0),
            "the cells at key 1 are not announced"
        );
        read.release(cells("_1", 0).union(&keys(5)));
        assert_eq!(
            inherited_at_start(&*read, &consumer, &arrivals, &key(6)),
            key(0),
            "a release of cells at key 0 leaves key 0 announced"
        );
        read.release(keys(0));
        assert_eq!(
            inherited_at_start(&*read, &consumer, &arrivals, &key(6)),
            Projection::Nothing
        );
    }

    /// A second reload replaces the replacement of a slot that died before the handover. The
    /// slot the second reload replaces started past the rows the fan-out reclaimed after the
    /// dead slot, and its own record does not name them, so the second replacement announces
    /// what the dead slot released and what the first replacement released, and nothing else.
    #[test]
    fn a_second_reload_announces_only_what_a_slot_dead_before_the_first_released() {
        let fan = keyed_fan();
        let mut sched = SubscribeContext::new();
        let dead = a_reader();
        let dead_read = read_by(&fan, dead, None, &mut sched);
        let live = read_by(&fan, a_reader(), None, &mut sched);
        dead_read.release(released_through(4));
        drop(dead_read);
        live.release(released_through(9));
        fan.reopen();

        let arrivals = Arrivals::new();
        let rebuilt = a_reader();
        let (rebuilt_read, consumer) = read_recorded(
            &fan,
            &positions(),
            rebuilt,
            Some(dead),
            &arrivals,
            &mut sched,
        );
        fan.settle_handover();
        assert_eq!(
            inherited_at_start(&*rebuilt_read, &consumer, &arrivals, &key(12)),
            keys_through(4)
        );
        rebuilt_read.release(released_points(&[12]));

        fan.reopen();
        drop(rebuilt_read);
        let rebuilt_again = a_reader();
        let (read, consumer) = read_recorded(
            &fan,
            &positions(),
            rebuilt_again,
            Some(rebuilt),
            &arrivals,
            &mut sched,
        );
        fan.settle_handover();
        assert_eq!(
            fan.released_by(rebuilt_again),
            Some(released_through(9).union(&released_points(&[12])))
        );
        assert_eq!(
            inherited_at_start(&*read, &consumer, &arrivals, &key(13)),
            keys_through(4).union(&key(12)),
            "positions 5 through 9 are announced by no version"
        );
    }

    /// A replacement's reader whose release, together with the release the slot inherited,
    /// covers a union's every tag makes the slot's obsolete guard universal, and its release
    /// reaches `release_impl` as the universal guard. The slot's own record takes the release as
    /// the reader gave it, so the second replacement announces the tags the readers released and
    /// not the tag the fan-out reclaimed after the dead slot.
    #[test]
    fn a_release_that_completes_an_inherited_one_records_only_the_readers_keys() {
        let tag = |name: &'static str| crate::ccl::FieldKey::Name(crate::ccl::Label::fixed(name));
        let tiling = Tiling::data_function(
            Extent::Union(crate::ccl::TagMap::from_arms(
                ["a", "b", "c"]
                    .map(|name| (tag(name), Extent::Base(BaseType::Unit)))
                    .into(),
            )),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let at = |names: &[&'static str]| {
            Predicate::tagged(
                crate::ccl::TagMap::from_arms(
                    names.iter().map(|&n| (tag(n), Predicate::True)).collect(),
                ),
                false,
            )
        };
        let released =
            |names: &[&'static str]| TileGuard::Function(FunctionGuard::Domain(at(names)));
        let (input, _, _) = test_helpers::ProjectionSpyOp::new(tiling.empty_tile(), tiling.clone());
        let fan = FanOut::new(Arc::new(input));
        let mut sched = SubscribeContext::new();
        let arrivals = Arrivals::new();
        let dead = a_reader();
        let (dead_read, _) = read_recorded(&fan, &tiling, dead, None, &arrivals, &mut sched);
        let (live, _) = read_recorded(&fan, &tiling, a_reader(), None, &arrivals, &mut sched);
        dead_read.release(released(&["a"]));
        drop(dead_read);
        live.release(released(&["a", "b"]));
        fan.reopen();

        let rebuilt = a_reader();
        let (rebuilt_read, _) =
            read_recorded(&fan, &tiling, rebuilt, Some(dead), &arrivals, &mut sched);
        fan.settle_handover();
        rebuilt_read.release(released(&["a", "c"]));
        assert!(
            rebuilt_read.obsolete_guard().is_universal(),
            "the inherited release and the reader's close over the union"
        );

        fan.reopen();
        drop(rebuilt_read);
        let next = a_reader();
        let (read, consumer) =
            read_recorded(&fan, &tiling, next, Some(rebuilt), &arrivals, &mut sched);
        fan.settle_handover();
        assert_eq!(
            inherited_at_start(&*read, &consumer, &arrivals, &Projection::Nothing),
            Projection::admitting(at(&["a", "c"])),
            "tag b is announced by no version"
        );

        // Once this reader explicitly releases b, the lineage covers all three tags.
        // Its own quiet restart still has to announce a and c.
        read.release(released(&["b"]));
        assert_eq!(
            inherited_at_start(&*read, &consumer, &arrivals, &Projection::Nothing),
            Projection::admitting(at(&["a", "c"]))
        );
        fan.reopen();
        drop(read);
        let (last, _) = read_recorded(&fan, &tiling, a_reader(), Some(next), &arrivals, &mut sched);
        fan.settle_handover();
        assert_eq!(
            last.inherited_completion().unwrap().1,
            Projection::Everything
        );
    }

    /// A memo rebuilt over a slot that inherited a release states the inherited keys complete when
    /// a morsel names them and nothing else. Its input has released those keys, but the memo has
    /// read none of them, so it reads the morsel: the slot answers the keys with no rows and
    /// states them complete.
    #[test]
    fn a_rebuilt_memo_states_an_inherited_only_morsel_complete() {
        use crate::interpreter::tile_operators::test_helpers::ConsumeInPipeline as _;
        // The input decided positions 0 through 4, which the first reader then released.
        let decided = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts((0..=4).collect())),
            Box::new(Tile::Scalar(ColumnValue::ints((0..=4).collect()))),
            Predicate::at_or_below(Value::UInt(4)),
            BitSet::new(),
        );
        let (input, _, _) = test_helpers::ProjectionSpyOp::new(decided, positions());
        let fan = FanOut::new(Arc::new(input));
        let mut sched = SubscribeContext::new();
        let first = a_reader();
        let first_read = read_by(&fan, first, None, &mut sched);
        first_read.release(released_through(4));
        drop(first_read);
        fan.reopen();
        let read = read_by(&fan, a_reader(), Some(first), &mut sched);
        fan.settle_handover();
        assert!(
            guard_covers(&read.obsolete_guard(), &keys_through(4).guard(&positions())),
            "the slot starts at its predecessor's release"
        );
        let memo = MemoProducer::over(read, &positions());
        memo.consume_in_pipeline(InputId::ONLY, keys_through(4).guard(&positions()));
        assert!(
            guard_covers(&memo.complete(), &keys_through(4).guard(&positions())),
            "the rebuilt memo states the inherited keys complete: {:?}",
            memo.complete()
        );
    }

    /// A reader that releases the announced keys in increments, as a morsel drive does, ends
    /// their announcement once its releases name every one of them, although the release the slot
    /// inherited covers each increment.
    #[test]
    fn an_announcement_shrinks_with_each_increment_the_reader_releases() {
        let fan = keyed_fan();
        let mut sched = SubscribeContext::new();
        let first = a_reader();
        let first_read = read_by(&fan, first, None, &mut sched);
        first_read.release(released_through(4));
        drop(first_read);
        fan.reopen();

        let arrivals = Arrivals::new();
        let (read, consumer) = read_recorded(
            &fan,
            &positions(),
            a_reader(),
            Some(first),
            &arrivals,
            &mut sched,
        );
        fan.settle_handover();
        read.release(released_through(1));
        assert_eq!(
            inherited_at_start(&*read, &consumer, &arrivals, &key(6)),
            keys_through(4).minus(&keys_through(1))
        );
        read.release(released_points(&[2, 3]));
        assert_eq!(
            inherited_at_start(&*read, &consumer, &arrivals, &key(6)),
            key(4)
        );
        read.release(released_points(&[4]));
        assert_eq!(
            inherited_at_start(&*read, &consumer, &arrivals, &key(6)),
            Projection::Nothing
        );
    }

    /// A slot's position rises on a release that is a prefix, accumulated or as given, and on
    /// no other: a point above the start, a release with a hole above the prefix and the
    /// universal release leave it where it is.
    #[test]
    fn a_slots_position_rises_only_on_a_prefix() {
        let fan = keyed_fan();
        let mut sched = SubscribeContext::new();
        let reader = a_reader();
        let read = read_by(&fan, reader, None, &mut sched);
        let at = |fan: &FanOut| fan.released_position_of(reader).map(|p| p.into_value());
        read.release(released_points(&[5]));
        assert_eq!(at(&fan), None, "a point above an empty start is no prefix");
        read.release(released_through(3));
        assert_eq!(at(&fan), Some(Value::UInt(3)));
        read.release(released_points(&[9]));
        assert_eq!(
            at(&fan),
            Some(Value::UInt(3)),
            "the holes at 4 and 6 to 8 are no prefix"
        );
        read.release(positions().universal_guard());
        assert_eq!(
            at(&fan),
            Some(Value::UInt(3)),
            "the universal release over an unbounded domain names no position, so the last one \
             stands"
        );
    }

    #[test]
    fn a_durable_diff_keeps_a_known_position_when_the_reader_finishes() {
        use crate::interpreter::operator_conversion::MissingRegion;
        let tiling = Tiling::data_function(Extent::UInt, positions());
        let (input, _, _) = test_helpers::ProjectionSpyOp::new(tiling.empty_tile(), tiling.clone());
        let fan = FanOut::new(Arc::new(input));
        let reader = a_reader();
        let version = Version::default();
        version.boundary(&[]).serve();
        let read = fan.slot_read_by(reader, None, &version).subscribe(
            tiling.empty_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );

        read.release(released_through(0));
        let partial = CurryLevel::new(1).wrap_guard(TileGuard::Function(FunctionGuard::Domain(
            Predicate::qualified(
                Predicate::point(Value::UInt(4)),
                Predicate::point(Value::UInt(0)),
            ),
        )));
        read.release(released_through(3).union(&partial));
        read.release(released_through(2));
        read.release(tiling.universal_guard());
        read.release(tiling.universal_guard());
        assert_eq!(
            MissingRegion::of_reader(&fan, reader, true).unwrap(),
            Some(MissingRegion::Elements(4)),
            "the slot retains the prefix it saw before the terminal release"
        );
    }

    #[test]
    fn a_terminal_gap_cannot_reuse_an_old_prefix_as_a_cursor() {
        use crate::interpreter::operator_conversion::MissingRegion;
        let tiling = Tiling::data_function(Extent::UInt, positions());
        let (input, _, _) = test_helpers::ProjectionSpyOp::new(tiling.empty_tile(), tiling.clone());
        let fan = FanOut::new(Arc::new(input));
        let reader = a_reader();
        let version = Version::default();
        version.boundary(&[]).serve();
        let read = fan.slot_read_by(reader, None, &version).subscribe(
            tiling.empty_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        read.release(released_through(1));
        read.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(Value::UInt(3)),
        )));
        read.release(tiling.universal_guard());
        assert!(
            MissingRegion::of_reader(&fan, reader, true).is_err(),
            "a release with a hole at 2 proves no terminal cursor on an open stream"
        );
    }

    /// A slot that releases everything over a finite range of positions, after a partial
    /// release, stands at the range's last position (`ReaderHistory::position`). The release
    /// wrapper hands the slot the universal guard, which names no position, so the slot reads
    /// the position off the range.
    #[rstest::rstest]
    // A transaction drive releases the positions above its extent first; what is left to
    // release is bounded by the extent's last position.
    #[case::above_the_extent_first(Predicate::True.minus(&Predicate::at_or_below(Value::index(2))))]
    // A prefix leaves the rest unbounded above, and the release of everything finishes it.
    #[case::a_prefix(Predicate::at_or_below(Value::index(1)))]
    fn a_release_of_everything_stands_at_the_ranges_last_position(#[case] first: Predicate) {
        let tiling = Tiling::data_function(
            Extent::uint_range(3),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let tile = Tile::data_function(
            Tile::from_indices(vec![0, 1, 2]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 3]))),
            Predicate::True,
            BitSet::new(),
        );
        let fan = FanOut::new(Arc::new(Constant::collection(tile, tiling.clone())));
        let mut cx = SubscribeContext::new();
        let reader = a_reader();
        let slot = HELD.with(|version| {
            fan.slot_read_by(reader, None, version).subscribe(
                tiling.empty_guard(),
                Box::new(|| {}),
                &mut cx,
            )
        });
        slot.release(TileGuard::Function(FunctionGuard::Domain(first)));
        slot.release(tiling.universal_guard());
        assert!(fan.released_in_full());
        assert_eq!(
            fan.released_position_of(reader),
            Some(Position::new(Value::index(2)))
        );
    }

    /// A slot answers to the readers its reader is renamed to, as a version that keeps a
    /// reader inside a kept region names it by its own nodes.
    #[test]
    fn a_slot_answers_to_the_nodes_its_reader_is_renamed_to() {
        let fan = keyed_fan();
        let mut sched = SubscribeContext::new();
        let reader = a_reader();
        let read = read_by(&fan, reader, None, &mut sched);
        read.release(released_through(2));
        let renamed = NodeId::fresh();
        HELD.with(|version| fan.alias_readers(&HashMap::from([(reader.node, renamed)]), version));
        assert_eq!(
            fan.released_by(SlotReader::new(renamed)),
            Some(released_through(2))
        );
        assert_eq!(fan.released_by(reader), Some(released_through(2)));
    }

    /// A slot kept across reloads answers to the names of the versions still held and drops the
    /// rest. Version 1 mints the reader, versions 2 and 3 keep it under their own nodes, and an
    /// older branch holds version 2 while the main branch moves on. Dropping version 1 drops its
    /// name, and the names of versions 2 and 3 still find the slot. Dropping version 2 drops its
    /// name at version 4's alias.
    #[test]
    fn a_kept_slot_answers_only_to_the_names_of_versions_still_held() {
        let fan = keyed_fan();
        let mut sched = SubscribeContext::new();
        let (v1, v2, v3) = (Version::default(), Version::default(), Version::default());
        let first = a_reader();
        let read = read_in(&fan, first, None, &v1, &mut sched);
        read.release(released_through(2));
        let (second, third) = (NodeId::fresh(), NodeId::fresh());
        fan.alias_readers(&HashMap::from([(first.node, second)]), &v2);
        fan.alias_readers(&HashMap::from([(second, third)]), &v3);
        let names = |fan: &FanOut| -> Vec<NodeId> {
            fan.shared
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .slots[0]
                .history
                .as_ref()
                .expect("a named reader")
                .names
                .iter()
                .map(|named| named.reader.node)
                .collect()
        };
        assert_eq!(names(&fan), vec![first.node, second, third]);

        drop(v1);
        fan.reopen();
        fan.settle_handover();
        assert_eq!(names(&fan), vec![second, third]);
        assert_eq!(fan.released_by(first), None, "version 1 is gone");
        for held in [second, third] {
            assert_eq!(
                fan.released_by(SlotReader::new(held)),
                Some(released_through(2))
            );
        }

        drop(v2);
        let (v4, fourth) = (Version::default(), NodeId::fresh());
        fan.alias_readers(&HashMap::from([(third, fourth)]), &v4);
        assert_eq!(names(&fan), vec![third, fourth]);
    }

    /// A slot that died before the handover stopped counting toward the intersection, which a
    /// live sibling moved past it since. It retires covering what the fan-out reclaimed, so the
    /// intersection does not move backwards, and its successor asks for no reclaimed row.
    #[test]
    fn a_slot_that_died_before_the_handover_retires_covering_what_was_reclaimed() {
        let fan = keyed_fan();
        let mut cx = SubscribeContext::new();
        let early = a_reader();
        let early_read = read_by(&fan, early, None, &mut cx);
        let live = read_by(&fan, a_reader(), None, &mut cx);
        early_read.release(released_through(2));
        drop(early_read);
        live.release(released_through(9));
        assert_eq!(
            fan.shared
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released,
            released_through(9)
        );
        fan.reopen();

        live.release(released_through(10));
        assert_eq!(
            fan.shared
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released,
            released_through(9)
        );
        let successor = a_reader();
        let _read = read_by(&fan, successor, Some(early), &mut cx);
        assert_eq!(fan.released_by(successor), Some(released_through(9)));
    }

    /// One live slot of a fan-out serves each reader: a second would leave a successor two
    /// releases to start from.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "one live slot of a fan-out serves each reader")]
    fn a_reader_with_two_live_slots_on_one_fan_out_is_refused() {
        let fan = keyed_fan();
        let mut sched = SubscribeContext::new();
        let reader = a_reader();
        let _first = read_by(&fan, reader, None, &mut sched);
        let _second = read_by(&fan, reader, None, &mut sched);
    }

    /// A subscriber that registers after the fan-out has released starts having
    /// released the same, because that data is gone: the fan-out told its input
    /// it would not be read again.
    ///
    /// Within one version every subscription is made before any data flows, so
    /// this only bites across a version handover — which is exactly when it has
    /// to, since the subscriber registering is the one replacing the subscriber
    /// that released.
    #[test]
    fn a_late_subscriber_starts_at_what_the_fan_out_has_released() {
        let extent = Extent::Base(BaseType::Int);
        let fan = FanOut::new(std::sync::Arc::new(Constant::new(
            Value::int(1),
            extent.clone(),
        )));
        let mut cx = SubscribeContext::new();
        let tiling = Tiling::cells(extent);

        let first =
            fan.slot()
                .clone()
                .clone()
                .subscribe(tiling.empty_guard(), Box::new(|| {}), &mut cx);
        assert!(
            !fan.released_in_full(),
            "nothing has released, so the fan-out still has its value to give"
        );
        first.release(TileGuard::Scalar(Predicate::True));
        drop(first);
        fan.reopen();

        assert!(
            fan.released_in_full(),
            "the one subscriber released everything, so the fan-out can only answer empty"
        );
        let late =
            fan.slot()
                .clone()
                .clone()
                .subscribe(tiling.empty_guard(), Box::new(|| {}), &mut cx);
        assert_eq!(
            fan.shared
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .slots[0]
                .release,
            TileGuard::Scalar(Predicate::True),
            "the late subscriber inherits the release rather than starting at nothing"
        );
        drop(late);
    }

    /// A `TileOperator` whose producer hands over one scripted tile per pull and
    /// empties afterwards. It counts pulls, and keeps the consumer its subscriber
    /// installed so a test can fire a notification the way the scheduler would.
    /// An input that changes only when it notifies, as the notification contract has it:
    /// its first tile stands from the start, each [`notify`] brings the next, and a pull
    /// takes the tile standing, leaving nothing new until the next notification.
    struct Scripted {
        base: OperatorBase,
        tiles: Arc<RwLock<VecDeque<Tile>>>,
        pulls: Arc<Cell<usize>>,
        notifier: Notifier,
    }

    struct ScriptedProducer {
        base: ProducerBase,
        tiles: Arc<RwLock<VecDeque<Tile>>>,
        pulls: Arc<Cell<usize>>,
        standing: Arc<Cell<bool>>,
        /// What the last tile called complete, which a pull with nothing new still states.
        complete: RwLock<Option<Predicate>>,
    }

    impl Scripted {
        /// The operator, the pull counter, and a handle that fires the consumer the
        /// memo installs on it.
        fn new(tiles: Vec<Tile>, tiling: &Tiling) -> (Self, Arc<Cell<usize>>, Notifier) {
            let pulls = Arc::new(Cell::new(0usize));
            let notifier = Notifier {
                consumer: Arc::new(RwLock::new(None)),
                standing: Arc::new(Cell::new(true)),
            };
            (
                Self {
                    base: OperatorBase::new(tiling.clone()),
                    tiles: Arc::new(RwLock::new(tiles.into())),
                    pulls: pulls.clone(),
                    notifier: notifier.clone(),
                },
                pulls,
                notifier,
            )
        }
    }

    /// The consumer a [`Scripted`] input was handed, so a test can notify with it, and
    /// whether a tile stands to be taken.
    #[derive(Clone)]
    struct Notifier {
        consumer: test_helpers::InputConsumer,
        standing: Arc<Cell<bool>>,
    }

    /// Bring the input's next tile, and notify.
    fn notify(notifier: &Notifier) {
        notifier.standing.set(true);
        test_helpers::subscribed(&notifier.consumer).announce(&Projection::Everything);
    }

    impl TileOperator for Scripted {
        impl_operator_base!();

        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}

        fn subscribe(
            self: std::sync::Arc<Self>,
            _intent_guard: TileGuard,
            consumer: Box<dyn Consumer>,
            _cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            *self
                .notifier
                .consumer
                .write()
                .unwrap_or_else(PoisonError::into_inner) = Some(consumer.into());
            Box::new(ScriptedProducer {
                base: ProducerBase::unowned(ScriptedProducer::alloc_id(), self.tiling()),
                tiles: self.tiles.clone(),
                pulls: self.pulls.clone(),
                standing: self.notifier.standing.clone(),
                complete: RwLock::new(None),
            })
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

        fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
            self.pulls.set(self.pulls.get() + 1);
            let next = match self.standing.replace(false) {
                true => self
                    .tiles
                    .write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .pop_front(),
                false => None,
            };
            let mut complete = self
                .complete
                .write()
                .unwrap_or_else(PoisonError::into_inner);
            match (next, &*complete) {
                (Some(tile), _) => {
                    if let Tile::DataFunction {
                        domain_predicate, ..
                    } = &tile
                    {
                        *complete = Some(domain_predicate.clone());
                    }
                    tile
                }
                (None, Some(complete)) => {
                    let Tile::DataFunction {
                        row_starts,
                        domain,
                        codomain,
                        deleted,
                        ..
                    } = self.tiling().empty_tile()
                    else {
                        unreachable!("a tile that stated completeness is a collection")
                    };
                    Tile::grouped(row_starts, *domain, codomain, complete.clone(), deleted)
                }
                (None, None) => self.tiling().empty_tile(),
            }
        }

        fn release_impl(&self, _obsolete_guard: TileGuard) {}
    }

    /// An open tiling whose cached answer remains partial between notifications.
    fn partial_tiling() -> Tiling {
        Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int)))
    }

    /// One row at `key`, under a domain predicate that claims only the prefix up to
    /// it — so the tile is not the whole function and the input is not drained.
    fn one_row(key: u64, value: i64) -> Tile {
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![key])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![value]))),
            Predicate::at_or_below(Value::UInt(key)),
            BitSet::new(),
        )
    }

    /// A fan-out passes its input's notification to its branches once until a branch pulls:
    /// a second one before that says nothing the first did not.
    #[test]
    fn a_fan_out_passes_one_notification_per_pull() {
        let tiling = partial_tiling();
        let (input, _pulls, notifier) = Scripted::new(vec![one_row(0, 7)], &tiling);
        let fan = FanOut::new(std::sync::Arc::new(input));
        let mut cx = SubscribeContext::new();
        let counts: Vec<Arc<Cell<u32>>> = (0..2).map(|_| Arc::new(Cell::new(0))).collect();
        let mut producers: Vec<Box<dyn TileProducer>> = counts
            .iter()
            .map(|count| {
                let count = count.clone();
                fan.slot().clone().subscribe(
                    tiling.universal_guard(),
                    Box::new(move || count.set(count.get() + 1)),
                    &mut cx,
                )
            })
            .collect();
        notify(&notifier);
        notify(&notifier);
        let seen = || counts.iter().map(|c| c.get()).collect::<Vec<_>>();
        assert_eq!(
            seen(),
            [2, 2],
            "each input notification reaches every branch"
        );
        producers[0].read_in_pipeline(tiling.universal_guard());
        notify(&notifier);
        assert_eq!(seen(), [3, 3], "a query does not gate later notifications");
    }

    /// A `Memo` releases its input universally as soon as the input hands over a
    /// complete tile, and from then on the cache is the value: repeated consumes and pulls
    /// answer the same single scalar.
    ///
    /// A consume after the input is released whole reads nothing. Were the memo to read the
    /// input again and the input to answer with the released value, `merge` would append it: a
    /// `Tile::Scalar`'s positions are implicit, so it cannot tell "this position again" from
    /// "one more position", and one value would silently become two, then three.
    #[test]
    fn memo_holds_one_value_across_repeated_pulls() {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let (upstream, _released) =
            QuietSpy::new(Tile::Scalar(ColumnValue::ints(vec![-5])), tiling.clone());
        let memo = MemoProducer::new(
            ProducerBase::unowned(MemoProducer::alloc_id(), &tiling),
            Box::new(upstream),
        );

        for pull in 1..=3 {
            memo.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
            let tile = memo.get(tiling.universal_guard());
            assert_eq!(
                tile,
                Tile::Scalar(ColumnValue::ints(vec![-5])),
                "pull {pull}: the cache holds the one drained value, not one copy per pull"
            );
        }
        assert!(
            memo.input.obsolete_guard().is_universal(),
            "the complete tile should have been released universally on the first pull"
        );
    }
}

#[cfg(test)]
mod projection_tests {
    use super::*;
    use crate::interpreter::dispatcher::{Dispatcher, PipelineId};
    use crate::interpreter::tile_operators::SubscribeContext;
    use crate::interpreter::tile_operators::test_helpers::push_to;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, ProjectionSpyOp, consume_breakers, indices_between, int_entries,
        ints_by_position,
    };
    use crate::interpreter::{BaseType, Extent};

    const ROWS: u64 = 8;

    fn ints() -> Tiling {
        Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Int)),
        )
    }

    #[test]
    fn upstream_get_and_release_leave_slot_bookkeeping_available() {
        struct Input {
            base: ProducerBase,
            fan: Weak<FanOut>,
        }

        impl TileProducer for Input {
            impl_producer_base!();

            fn get_impl(&self, _guard: TileGuard) -> Tile {
                assert!(self.fan.upgrade().unwrap().shared.try_write().is_ok());
                ints_by_position(&[11], true)
            }

            fn release_impl(&self, _guard: TileGuard) {
                assert!(self.fan.upgrade().unwrap().shared.try_write().is_ok());
            }
        }

        let upstream = ProjectionSpyOp::new(ints_by_position(&[11], true), ints()).0;
        let fan = Arc::new(FanOut::new(Arc::new(upstream)));
        let mut slot = fan.slot().subscribe(
            ints().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let input = Input {
            base: ProducerBase::unowned(Input::alloc_id(), &ints()),
            fan: Arc::downgrade(&fan),
        };
        let input: Box<dyn TileProducer> = Box::new(input);
        let input = Arc::new(RwLock::new(input));
        fan.shared.write().unwrap().producer = Some(Inner::Owned(input.clone()));

        let all = ints().universal_guard();
        assert_eq!(int_entries(&slot.read_in_pipeline(all.clone())), [(0, 11)]);
        slot.release(all);
        assert!(input.read().unwrap().obsolete_guard().is_universal());
    }

    /// A fan-out over a stream of `0..ROWS`, with two slots subscribed, and the input's logs.
    fn two_slots() -> (Box<dyn TileProducer>, Box<dyn TileProducer>, GuardLog) {
        let values: Vec<i64> = (0..ROWS as i64).collect();
        let (input, pulled, _) = ProjectionSpyOp::new(ints_by_position(&values, true), ints());
        let fan = FanOut::new(Arc::new(input));
        let mut cx = SubscribeContext::new();
        let first =
            fan.slot()
                .clone()
                .clone()
                .subscribe(ints().empty_guard(), Box::new(|| {}), &mut cx);
        let second =
            fan.slot()
                .clone()
                .clone()
                .subscribe(ints().empty_guard(), Box::new(|| {}), &mut cx);
        (first, second, pulled)
    }

    #[test]
    fn a_slot_withholds_its_release_while_shared_reclamation_is_pending() {
        let (mut first, mut second, _) = two_slots();
        let released = indices_between(1, 2);
        // Pause release after accumulate_release publishes this reader's guard,
        // before release_impl can acquire the shared fan-out and reclaim the rows.
        *first
            .base()
            .release_record()
            .write()
            .unwrap_or_else(PoisonError::into_inner) = released.clone();
        let mut own = first.read_in_pipeline(ints().universal_guard());
        own.compact();
        assert!(
            int_entries(&own)
                .iter()
                .all(|(key, _)| *key != 1 && *key != 2)
        );
        assert_eq!(
            int_entries(&second.read_in_pipeline(released.clone())),
            [(1, 1), (2, 2)]
        );
        first.release_impl(released);
    }

    /// `xs ▷ map(c)` fans a stream into two consumers that each read their own morsels. Each
    /// slot's answer is its own morsel, and the shared input is pulled at the region of the slot
    /// that pulls it: a producer states completeness only for the region it returns, so a pull of
    /// one region withdraws nothing it said of another.
    #[test]
    fn slots_read_their_own_morsels_through_one_input() {
        let (mut first, mut second, pulled) = two_slots();

        let one = first.read_in_pipeline(indices_between(0, 3));
        assert_eq!(int_entries(&one), vec![(0, 0), (1, 1), (2, 2), (3, 3)]);

        let two = second.read_in_pipeline(indices_between(4, 7));
        assert_eq!(int_entries(&two), vec![(4, 4), (5, 5), (6, 6), (7, 7)]);

        let pulled = pulled.read().unwrap_or_else(PoisonError::into_inner);
        assert_eq!(pulled[0], indices_between(0, 3));
        assert_eq!(
            pulled[1],
            indices_between(4, 7),
            "the second pull is the second slot's morsel alone"
        );
    }

    /// A slot pulled at `Nothing` before any other asks pulls nothing upstream, and the input
    /// stays untouched until a slot wants a region.
    #[test]
    fn a_slot_that_asks_for_nothing_pulls_nothing() {
        let (mut first, _second, pulled) = two_slots();
        let tile = first.read_in_pipeline(ints().empty_guard());
        assert!(int_entries(&tile).is_empty());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }

    /// A slot that asks for everything after another took a morsel gets everything, and the
    /// morsel's slot is still answered at its own region afterwards.
    #[test]
    fn a_later_universal_pull_reads_everything_and_the_first_slot_keeps_its_region() {
        let (mut first, mut second, pulled) = two_slots();
        first.read_in_pipeline(indices_between(0, 1));
        let all = second.read_in_pipeline(ints().universal_guard());
        assert_eq!(int_entries(&all).len(), ROWS as usize);
        assert_eq!(
            *pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .last()
                .unwrap(),
            ints().universal_guard()
        );

        let again = first.read_in_pipeline(indices_between(0, 1));
        assert_eq!(int_entries(&again), vec![(0, 0), (1, 1)]);
    }

    /// A `Memo` over a stream, built by hand and pulled by hand.
    fn memo_over_stream() -> (MemoProducer, GuardLog, GuardLog) {
        let values: Vec<i64> = (0..ROWS as i64).collect();
        let (upstream, pulled, released) =
            ProjectionSpy::new(ints_by_position(&values, true), ints());
        let memo = MemoProducer::over(Box::new(upstream), &ints());
        (memo, pulled, released)
    }

    /// A memo consumed at a morsel reads its input over that morsel and releases only that, so the
    /// input keeps the rest for the next morsel. The answer is the morsel, not the cache.
    #[test]
    fn a_memo_reads_and_releases_one_morsel_at_a_time() {
        let (memo, pulled, released) = memo_over_stream();

        memo.consume_in_pipeline(InputId::ONLY, indices_between(0, 3));
        let first = memo.get(indices_between(0, 3));
        assert_eq!(int_entries(&first), vec![(0, 0), (1, 1), (2, 2), (3, 3)]);
        assert_eq!(
            pulled.read().unwrap_or_else(PoisonError::into_inner)[0],
            indices_between(0, 3)
        );
        assert_eq!(
            released.read().unwrap_or_else(PoisonError::into_inner)[0],
            indices_between(0, 3)
        );
        memo.release(indices_between(0, 3));

        memo.consume_in_pipeline(InputId::ONLY, indices_between(4, 7));
        let second = memo.get(indices_between(4, 7));
        assert_eq!(int_entries(&second), vec![(4, 4), (5, 5), (6, 6), (7, 7)]);
        assert_eq!(
            pulled.read().unwrap_or_else(PoisonError::into_inner)[1],
            indices_between(4, 7)
        );
    }

    /// A region the memo has consumed is answered from the cache with no pull. A consume of a
    /// region it has not read pulls the input, and the answer joins the cache.
    #[test]
    fn a_memo_answers_a_read_region_from_its_cache_and_reads_a_new_one() {
        let (memo, pulled, _) = memo_over_stream();
        memo.consume_in_pipeline(InputId::ONLY, indices_between(0, 3));
        memo.release(indices_between(0, 1));

        let kept = memo.get(indices_between(2, 3));
        assert_eq!(int_entries(&kept), vec![(2, 2), (3, 3)]);
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            vec![indices_between(0, 3)],
            "a read region does not reach the input"
        );

        memo.consume_in_pipeline(InputId::ONLY, indices_between(2, 5));
        let wider = memo.get(indices_between(2, 5));
        assert_eq!(
            *pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .last()
                .unwrap(),
            indices_between(2, 5),
            "an unread region reaches the input"
        );
        assert_eq!(wider_keys(&wider), vec![2, 3, 4, 5]);
    }

    /// A memo consumed whole answers every pull from its cache as its input answers it.
    #[test]
    fn a_consuming_memo_answers_as_its_input_does() {
        let values: Vec<i64> = (0..ROWS as i64).collect();
        let (input, _, _) = ProjectionSpy::new(ints_by_position(&values, true), ints());
        let (consuming, _, _) = memo_over_stream();
        consuming.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
        assert_eq!(consuming.final_guard(), ints().universal_guard());

        for guard in [
            ints().universal_guard(),
            indices_between(0, 3),
            indices_between(2, 5),
            ints().empty_guard(),
        ] {
            assert_eq!(
                consuming.get(guard.clone()),
                input.get(guard.clone()),
                "a pull at {guard:?}"
            );
        }
    }

    /// A memo answers from the state `consume_impl` built, inside a run or outside one, so the
    /// `get` wrapper holds every pull of it to pulling nothing.
    #[test]
    fn a_memo_answers_from_state_inside_a_run_and_outside_one() {
        let (memo, _, _) = memo_over_stream();
        assert!(memo.answers_from_state(), "outside a run");
        crate::interpreter::dispatcher::in_a_run(|| {
            assert!(memo.answers_from_state(), "unplaced, in a run");
        });
    }

    /// `consume_impl` pulls the input at its guard and releases it at what the answer stated, and
    /// nothing after it reaches the input.
    #[test]
    fn a_consuming_memo_pulls_the_input_once_and_releases_it_whole() {
        let (memo, pulled, released) = memo_over_stream();
        memo.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            vec![ints().universal_guard()]
        );
        assert_eq!(
            *released.read().unwrap_or_else(PoisonError::into_inner),
            vec![ints().universal_guard()]
        );

        for _ in 0..3 {
            memo.get(indices_between(0, 3));
            memo.get(ints().universal_guard());
        }
        assert_eq!(
            pulled.read().unwrap_or_else(PoisonError::into_inner).len(),
            1,
            "a consuming memo's offer pulls nothing, even in a debug build"
        );
    }

    /// A memo consumed at a region answers that region from its cache and pulls nothing for the
    /// rest: the statement of its cache says which region it answers.
    #[test]
    fn a_memo_consumed_in_part_answers_that_part_and_pulls_no_more() {
        let (memo, pulled, released) = memo_over_stream();
        memo.consume_in_pipeline(InputId::ONLY, indices_between(0, 3));
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            vec![indices_between(0, 3)]
        );
        assert_eq!(
            *released.read().unwrap_or_else(PoisonError::into_inner),
            vec![indices_between(0, 3)]
        );

        let part = memo.get(indices_between(0, 3));
        assert_eq!(int_entries(&part), vec![(0, 0), (1, 1), (2, 2), (3, 3)]);
        let rest = memo.get(indices_between(4, 7));
        assert!(int_entries(&rest).is_empty(), "the rest is not consumed");
        assert_eq!(
            pulled.read().unwrap_or_else(PoisonError::into_inner).len(),
            1,
            "and it is not pulled either"
        );
    }

    /// A placed memo answers a pull before its first consume with nothing and pulls its
    /// input nothing.
    #[test]
    fn a_consuming_memo_pulled_before_its_first_consume_pulls_nothing() {
        let (memo, pulled, _) = memo_over_stream();
        let tile = memo.get(ints().universal_guard());
        assert!(tile.is_empty() && !tile.is_terminal(), "{tile:?}");
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }

    /// A consume of a memo whose input has already drained pulls nothing.
    #[test]
    fn a_memo_whose_input_has_drained_consumes_nothing() {
        let (memo, pulled, _) = memo_over_stream();
        memo.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
        let pulls = pulled.read().unwrap_or_else(PoisonError::into_inner).len();
        memo.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
        assert_eq!(memo.final_guard(), ints().universal_guard());
        assert_eq!(
            pulled.read().unwrap_or_else(PoisonError::into_inner).len(),
            pulls
        );
    }

    /// A morsel of one field of a row the memo's input has released whole reads nothing of the
    /// input, as a morsel of the whole row does: the release already took the row.
    #[test]
    fn a_field_morsel_of_a_released_row_reads_nothing() {
        let int = || Tiling::cells(Extent::Base(BaseType::Int));
        let fields = || HashMap::from([(SmolStr::new("a"), int()), (SmolStr::new("b"), int())]);
        let tiling = Tiling::data_function(Extent::uint_range(ROWS), Tiling::Record(fields()));
        let tile = Tile::data_function(
            Tile::from_indices(vec![0, 1]),
            Box::new(Tile::record(HashMap::from([
                (
                    SmolStr::new("a"),
                    Tile::Scalar(ColumnValue::ints(vec![1, 2])),
                ),
                (
                    SmolStr::new("b"),
                    Tile::Scalar(ColumnValue::ints(vec![3, 4])),
                ),
            ]))),
            Predicate::True,
            bit_set::BitSet::new(),
        );
        let (upstream, pulled, _) = ProjectionSpy::new(tile, tiling.clone());
        let memo = MemoProducer::over(Box::new(upstream), &tiling);
        let row = |k| Predicate::point(Value::index(k));
        memo.consume_in_pipeline(
            InputId::ONLY,
            TileGuard::Function(FunctionGuard::Domain(row(0))),
        );
        memo.release(TileGuard::Function(FunctionGuard::Domain(row(0))));
        let field_a = Projection::within(
            CurryLevel::OUTERMOST,
            row(0),
            Projection::Fields {
                fields: std::collections::BTreeMap::from([(
                    SmolStr::new("a"),
                    Projection::Everything,
                )]),
                rest: Box::new(Projection::Nothing),
            },
        )
        .guard(&tiling);
        assert!(field_a.projection_for(&memo).names_part_of_values());
        let pulls = pulled.read().unwrap_or_else(PoisonError::into_inner).len();
        memo.consume_in_pipeline(InputId::ONLY, field_a);
        assert_eq!(
            pulled.read().unwrap_or_else(PoisonError::into_inner).len(),
            pulls,
            "a field morsel of a released row pulls the input"
        );
    }

    /// `finish` queues no wake. A consume that finds nothing new, on a memo whose input has
    /// drained, queues none either, so the queue is empty throughout.
    #[test]
    fn finish_preserves_the_cached_answer() {
        let (mut memo, _, _) = memo_over_stream();
        memo.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
        memo.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
        push_to(&mut memo, &[1]);
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], usize::MAX).with_source(&memo);
        dispatcher.finish_by_hand(PipelineId(0), |pushes| memo.finish(InputId::ONLY, pushes));
        assert!(
            dispatcher.claim_any_morsel().is_some(),
            "finish pushed a morsel"
        );
    }

    /// The final guard of one memo is the guard the memo that reads it consumes: the whole
    /// tiling less what the first released, which the second pulls and releases at.
    #[test]
    fn a_memo_consumes_the_final_guard_of_the_memo_before_it() {
        let (first, _, _) = memo_over_stream();
        let (second, pulled, released) = memo_over_stream();
        first.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
        first.release(indices_between(0, 3));
        let handed = first.final_guard();
        assert_ne!(
            handed,
            ints().universal_guard(),
            "the released keys are not handed on"
        );
        second.consume_in_pipeline(InputId::ONLY, handed.clone());
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            vec![handed.clone()]
        );
        assert_eq!(
            *released.read().unwrap_or_else(PoisonError::into_inner),
            vec![handed]
        );
        let rest = second.get(ints().universal_guard());
        assert_eq!(int_entries(&rest), vec![(4, 4), (5, 5), (6, 6), (7, 7)]);
    }

    /// A pull at `Nothing` consumes nothing.
    #[test]
    fn consuming_nothing_pulls_nothing() {
        let (memo, pulled, _) = memo_over_stream();
        memo.consume_in_pipeline(InputId::ONLY, ints().empty_guard());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
        assert!(int_entries(&memo.get(ints().universal_guard())).is_empty());
    }

    /// A pull at `Nothing` answers empty and touches neither the cache nor the input.
    #[test]
    fn a_memo_asked_for_nothing_reads_nothing() {
        let (mut memo, pulled, _) = memo_over_stream();
        let tile = memo.read_in_pipeline(ints().empty_guard());
        assert!(int_entries(&tile).is_empty());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }

    fn wider_keys(tile: &Tile) -> Vec<u64> {
        int_entries(tile).into_iter().map(|(k, _)| k).collect()
    }

    /// `xs ▷ map(converse(xs))`: each position of a stream is mapped to the positions that hold
    /// its value, which is a group-by read back at the stream. The stream is memoized and fanned
    /// to both the argument leg and, through `Converse`, the function leg.
    ///
    /// The memo is consumed whole, as the pipeline feeding it consumes it, so both legs read the
    /// whole stream from its cache; the morsel's answer is cut at the map.
    #[test]
    fn a_morsel_of_a_map_over_a_converse_of_the_same_memoized_stream() {
        use crate::interpreter::CurryLevel;
        use crate::interpreter::tile_operators::{Converse, MapResult};

        let values = [0i64, 1, 0, 1, 2, 2, 0, 1];
        let (stream, pulled, _) = ProjectionSpyOp::new(ints_by_position(&values, true), ints());
        let fan = FanOut::new(Arc::new(Memo::new(Arc::new(stream))));
        let by_value = Converse::new(fan.slot());
        let map = Arc::new(MapResult::new_at(
            fan.slot(),
            Arc::new(by_value),
            CurryLevel::new(1),
        ));
        let guard = map.tiling().universal_guard();
        let mut cx = SubscribeContext::new();
        let mut producer = map.clone().subscribe(guard, Box::new(|| {}), &mut cx);
        consume_breakers(&*producer);

        let morsel = producer.read_in_pipeline(indices_between(2, 3));
        let Tile::DataFunction { domain, .. } = &morsel else {
            panic!("a collection, got {morsel:?}")
        };
        assert_eq!(
            (0..domain.len())
                .map(|i| domain.index_at(i))
                .collect::<Vec<_>>(),
            vec![Value::index(2), Value::index(3)]
        );
        // Position 2 holds value 0, shared with positions 0 and 6; position 3 holds 1, shared
        // with 1 and 7.
        let Tile::DataFunction {
            row_starts,
            domain: members,
            ..
        } = domain_codomain(&morsel)
        else {
            panic!("a group per position, got {morsel:?}")
        };
        assert_eq!(*row_starts, vec![0, 3]);
        // The members follow the cache's order of positions.
        assert_eq!(
            *members,
            Box::new(Tile::from_indices(vec![0, 2, 6, 1, 3, 7]))
        );
        // The memo pulls the stream once, whole, and both legs read its cache.
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            vec![ints().universal_guard()]
        );
    }

    fn domain_codomain(tile: &Tile) -> &Tile {
        let Tile::DataFunction { codomain, .. } = tile else {
            panic!("a collection, got {tile:?}")
        };
        codomain
    }
}

/// A consuming memo over an input that grows, is released and is notified: what it holds, what it
/// names as its final guard and what reaches the input, each against a model of the rows written
/// and released.
#[cfg(test)]
mod consuming_tests {
    use super::*;
    use std::collections::BTreeSet;

    use crate::interpreter::dispatcher::{Dispatcher, PipelineId};
    use crate::interpreter::tile_operators::SubscribeContext;
    use crate::interpreter::tile_operators::growing::{
        Input, InputModel, KEYS, Region, Released, Rng, Shared, Step, entries, growing_source,
        ints, keys_of, keys_predicate, predicate, rows_of, same_region, source, value,
    };
    use crate::interpreter::tile_operators::test_helpers::{
        indices_between, keys_between, push_to,
    };
    use crate::interpreter::{Predicate, Value};

    /// A memo over `source`.
    fn memo_over(source: &Shared) -> MemoProducer {
        MemoProducer::over(Box::new(Input::over(source)), &ints())
    }

    fn snapshot(memo: &MemoProducer) -> Snapshot {
        memo.reserve_checkpoint(Reservation::Independent).unwrap()()()
    }

    #[test]
    fn a_detached_memo_keeps_its_rows_across_a_later_range_release() {
        let memo = memo_over(&source(0..8));
        memo.consume_in_pipeline(InputId::ONLY, indices_between(0, 4));
        let before = memo.reserve_checkpoint(Reservation::Independent).unwrap()();
        memo.release(indices_between(1, 3));
        memo.consume_in_pipeline(InputId::ONLY, indices_between(5, 7));
        let saved = before();
        assert_eq!(
            saved.parts.len(),
            5,
            "the first snapshot owns the rows it detached"
        );
        let later = snapshot(&memo);
        let key = |i| checkpoint::parts::path(vec![Value::index(i)]);
        assert_eq!(
            later.ranges,
            vec![key(1)..=key(3)],
            "a closed list index range removes exactly the covered rows"
        );
        assert_eq!(
            later.parts.len(),
            3,
            "only the subsequent append writes row payloads"
        );
        let mut rows: std::collections::BTreeMap<_, _> = saved
            .parts
            .into_iter()
            .map(|(k, v)| (k, v.unwrap()))
            .collect();
        rows.retain(|k, _| !later.ranges[0].contains(k));
        rows.extend(later.parts.into_iter().map(|(k, v)| (k, v.unwrap())));
        let next = memo_over(&source(0..8));
        next.restore_parts(&later.state, rows.into_iter().rev().collect(), &[])
            .unwrap();
        assert_eq!(
            entries(&next.cached_tile.read().unwrap().tile.clone().in_key_order()),
            rows_of([0, 4, 5, 6, 7])
        );
        assert!(
            snapshot(&next).parts.is_empty(),
            "a restored cache has no new row changes"
        );
    }

    #[test]
    fn a_memo_finish_without_another_release_changes_only_completion() {
        let mut memo = memo_over(&source(0..8));
        memo.consume_in_pipeline(InputId::ONLY, indices_between(1, 2));
        let before = snapshot(&memo);
        push_to(&mut memo, &[1]);
        let d = Dispatcher::new(vec![vec![], vec![0]], usize::MAX).with_source(&memo);
        d.finish_by_hand(PipelineId(0), |pushes| memo.finish(InputId::ONLY, pushes));
        let after = snapshot(&memo);
        assert!(after.parts.is_empty() && after.ranges.is_empty());
        assert_eq!(
            before.guards, after.guards,
            "finish leaves the consumed region unchanged"
        );
        assert_ne!(
            before.state, after.state,
            "completion advances without new rows"
        );
        let header: Tile = checkpoint::decode("memo", &after.state);
        assert!(header.level_statement().is_true());
    }

    #[test]
    fn complementary_releases_replace_then_delete_only_the_affected_memo_row() {
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;
        use crate::interpreter::{BaseType, Extent};
        use smol_str::SmolStr;
        use std::collections::HashMap;
        /// Keys 0 and 1 of a collection, each with a pair of fields `a` and `b`, stated complete.
        fn pairs() -> (Tile, Tiling) {
            let tile = Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
                Box::new(Tile::record(HashMap::from([
                    (
                        SmolStr::new("a"),
                        Tile::Scalar(ColumnValue::ints(vec![1, 2])),
                    ),
                    (
                        SmolStr::new("b"),
                        Tile::Scalar(ColumnValue::ints(vec![3, 4])),
                    ),
                ]))),
                Predicate::True,
                bit_set::BitSet::new(),
            );
            let tiling = Tiling::data_function(
                Extent::UInt,
                Tiling::Record(HashMap::from([
                    (
                        SmolStr::new("a"),
                        Tiling::cells(Extent::Base(BaseType::Int)),
                    ),
                    (
                        SmolStr::new("b"),
                        Tiling::cells(Extent::Base(BaseType::Int)),
                    ),
                ])),
            );
            (tile, tiling)
        }

        /// Field `name`'s cell under key 0 of the pairs, and no cell of the other field.
        fn cell_of_key_zero(name: &str) -> TileGuard {
            let at_zero = Predicate::qualified(Predicate::point(Value::UInt(0)), Predicate::True);
            let field = |field: &str| {
                let cells = match field == name {
                    true => at_zero.clone(),
                    false => Predicate::False,
                };
                (SmolStr::new(field), TileGuard::Scalar(cells))
            };
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                HashMap::from([field("a"), field("b")]),
            ))))
        }

        let (tile, tiling) = pairs();
        let (input, _) = ScriptedProducer::new(tile, tiling.clone());
        let memo = MemoProducer::over(Box::new(input), &tiling);
        memo.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        assert_eq!(snapshot(&memo).parts.len(), 2);
        memo.release(cell_of_key_zero("a"));
        let partial = snapshot(&memo);
        let key = checkpoint::parts::path(vec![Value::UInt(0)]);
        assert_eq!(partial.parts.len(), 1);
        assert_eq!(partial.parts[0].0, key);
        assert!(partial.parts[0].1.is_some(), "a partial row remains live");
        memo.release(cell_of_key_zero("b"));
        let removed = snapshot(&memo);
        assert!(
            removed.parts == vec![(key.clone(), None)] || removed.ranges == vec![key.clone()..=key],
            "complementary releases remove only row zero"
        );
    }
    #[test]
    fn a_release_waiting_for_a_whole_read_allows_an_independent_memo_copy() {
        use std::time::{Duration, Instant};
        let memo = memo_over(&source(0..8));
        std::thread::scope(|scope| {
            // Stop a whole consume just before it takes its cache lock.
            let reading = memo.reading_input.read().unwrap();
            let (send, recv) = std::sync::mpsc::channel();
            scope.spawn(|| memo.release(indices_between(1, 2)));
            let deadline = Instant::now() + Duration::from_secs(5);
            while memo.obsolete_guard().is_empty() {
                assert!(
                    Instant::now() < deadline,
                    "the reader announces its release before forwarding"
                );
                std::thread::sleep(Duration::from_millis(1));
            }
            let m = &memo;
            scope.spawn(move || {
                let copy = m.reserve_checkpoint(Reservation::Independent).unwrap()();
                send.send(copy).unwrap();
            });
            let copy = recv.recv_timeout(Duration::from_secs(5));
            drop(reading);
            let guards = copy
                .expect("a waiting release cannot hold the lock needed by an independent snapshot")(
            )
            .guards;
            let guards: Vec<TileGuard> = checkpoint::decode("memo", &guards);
            assert!(
                guards[0].is_empty(),
                "the cache has not forwarded a release while a whole consume is reading"
            );
        });
        assert!(memo.input.obsolete_guard().subsumes(&indices_between(1, 2)));
    }

    /// What the memo's cached tile states complete.
    fn statement(memo: &MemoProducer) -> Predicate {
        let Tile::DataFunction {
            domain_predicate, ..
        } = &memo.cached_tile.read().unwrap().tile
        else {
            panic!("the test memo caches a collection")
        };
        domain_predicate.clone()
    }

    // ------------------------------------------------------------------------------------
    // The memo consumes a region
    // ------------------------------------------------------------------------------------

    #[test]
    fn memo_get_states_a_row_completed_by_separate_field_reads_before_release() {
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;
        use crate::interpreter::{BaseType, Extent};
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let keyed = |v| Tiling::data_function(Extent::UInt, v);
        let ty = keyed(Tiling::Record(
            [("k".into(), int.clone()), ("items".into(), keyed(int))].into(),
        ));
        let items = Tile::grouped(
            vec![0],
            Tile::from_uints(vec![5]),
            Box::new(Tile::from_ints(vec![7])),
            Predicate::True,
            Default::default(),
        );
        let row = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::record(
                [
                    ("k".into(), Tile::from_ints(vec![42])),
                    ("items".into(), items),
                ]
                .into(),
            )),
            Predicate::False,
            Default::default(),
        );
        let (input, _) = ScriptedProducer::new(row, ty.clone());
        let memo = MemoProducer::over(Box::new(input), &ty);
        let key = Value::UInt(0);
        let field = |name| {
            Projection::within(
                CurryLevel::OUTERMOST,
                Predicate::point(key.clone()),
                Projection::of_field(name, Projection::Everything),
            )
            .guard(&ty)
        };
        memo.consume_in_pipeline(InputId::ONLY, field("k"));
        assert!(
            !memo
                .get(ty.universal_guard())
                .level_statement()
                .contains(&key)
        );
        memo.consume_in_pipeline(InputId::ONLY, field("items"));
        let answer = memo.get(ty.universal_guard());
        assert!(answer.complete_keys().contains(&key));
        assert!(answer.completion_at(CurryLevel::OUTERMOST).contains(&key));
        memo.release(field("k"));
        assert!(
            memo.get(ty.universal_guard())
                .level_statement()
                .contains(&key)
        );
    }

    /// A consume at some keys merges what the input answered for them, states
    /// complete those keys and no others, and releases the input at them once.
    #[test]
    fn a_region_of_keys_is_what_the_memo_consumes() {
        let source = source(0..10);
        let memo = memo_over(&source);
        let region = Keys(2, 5);

        memo.consume_in_pipeline(InputId::ONLY, region.guard());

        assert_eq!(
            entries(&memo.cached_tile.read().unwrap().tile),
            rows_of(2..=5)
        );
        let stated = statement(&memo);
        assert!(same_region(&stated, &keys_predicate(2, 5)), "{stated:?}");
        for outside in [0, 1, 6, 9] {
            assert!(!stated.contains(&Value::index(outside)), "key {outside}");
        }
        assert_eq!(
            source.read().unwrap_or_else(PoisonError::into_inner).pulled,
            vec![region.guard()]
        );
        assert_eq!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released,
            vec![region.guard()]
        );
    }

    /// A second region disjoint from the first joins the cache, which then states both.
    #[test]
    fn a_second_disjoint_region_joins_the_cache() {
        let source = source(0..10);
        let memo = memo_over(&source);
        for region in [Keys(1, 2), Keys(7, 9)] {
            memo.consume_in_pipeline(InputId::ONLY, region.guard());
        }
        assert_eq!(
            entries(&memo.cached_tile.read().unwrap().tile),
            rows_of([1, 2, 7, 8, 9])
        );
        let stated = statement(&memo);
        let both = keys_predicate(1, 2).union(&keys_predicate(7, 9));
        assert!(same_region(&stated, &both), "{stated:?}");
        assert!(
            !stated.contains(&Value::index(5)),
            "a key between is not stated"
        );
        assert_eq!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released,
            vec![indices_between(1, 2), indices_between(7, 9)]
        );
    }

    /// A region that overlaps the first is answered for the keys the input still holds, and the
    /// cache states the union.
    #[test]
    fn an_overlapping_region_adds_only_the_keys_the_input_still_holds() {
        let source = source(0..10);
        let memo = memo_over(&source);
        for region in [Keys(2, 5), Keys(4, 8)] {
            memo.consume_in_pipeline(InputId::ONLY, region.guard());
        }
        assert_eq!(
            entries(&memo.cached_tile.read().unwrap().tile),
            rows_of(2..=8)
        );
        let stated = statement(&memo);
        assert!(same_region(&stated, &keys_predicate(2, 8)), "{stated:?}");
        assert_eq!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released,
            vec![indices_between(2, 5), indices_between(4, 8)],
            "the input is released at each guard consumed"
        );
    }

    /// `Everything` notified and consumed drains the input: the cache states the universe, and
    /// `final_guard` names all of it.
    #[test]
    fn everything_notified_and_consumed_has_the_universe_as_final_guard() {
        let source = source(0..10);
        let memo = memo_over(&source);
        memo.consume_in_pipeline(InputId::ONLY, All.guard());
        assert_eq!(
            entries(&memo.cached_tile.read().unwrap().tile),
            rows_of(0..10)
        );
        assert!(same_region(&statement(&memo), &Predicate::True));
        assert_eq!(memo.final_guard(), ints().universal_guard());
    }

    /// Consuming nothing reads nothing.
    #[test]
    fn consuming_nothing_reads_nothing() {
        let source = source(0..10);
        let memo = memo_over(&source);
        memo.consume_in_pipeline(InputId::ONLY, ints().empty_guard());
        assert!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .pulled
                .is_empty()
        );
        assert!(entries(&memo.cached_tile.read().unwrap().tile).is_empty());
    }

    /// A growing input states complete only the keys it holds, so the release leaves a key it
    /// has not answered, and a row that arrives there later is merged and released.
    #[test]
    fn a_key_the_input_withheld_is_merged_by_a_later_consume() {
        let source = growing_source([0, 1, 2, 4, 5]);
        let memo = memo_over(&source);
        memo.consume_in_pipeline(InputId::ONLY, Keys(0, 5).guard());
        let first = predicate(
            &source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released[0],
        );
        assert!(first.contains(&Value::index(2)));
        assert!(
            !first.contains(&Value::index(3)),
            "the input did not answer key 3"
        );

        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .rows
            .insert(3, value(3));
        memo.consume_in_pipeline(InputId::ONLY, Keys(0, 5).guard());
        assert_eq!(
            entries(&memo.cached_tile.read().unwrap().tile),
            rows_of(0..=5)
        );
        let second = predicate(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released
                .last()
                .unwrap(),
        );
        assert!(second.contains(&Value::index(3)));
    }

    /// An offer at a region nothing consumed states nothing complete there.
    #[test]
    fn an_offer_at_a_region_never_consumed_states_nothing() {
        let memo = memo_over(&source(0..10));
        memo.consume_in_pipeline(InputId::ONLY, Keys(0, 3).guard());
        let Tile::DataFunction {
            domain_predicate, ..
        } = memo.get(Keys(6, 8).guard())
        else {
            panic!("a collection")
        };
        assert!(domain_predicate.intersect(&keys_predicate(6, 8)).is_false());
    }

    /// A consume after the output was released at a region merges nothing there: the input does
    /// not answer the region again.
    #[test]
    fn a_consume_after_a_release_merges_nothing_released() {
        let source = source(0..10);
        let memo = memo_over(&source);
        memo.consume_in_pipeline(InputId::ONLY, Keys(0, 3).guard());
        memo.release(Keys(0, 3).guard());
        memo.consume_in_pipeline(InputId::ONLY, Keys(0, 3).guard());
        assert!(entries(&memo.cached_tile.read().unwrap().tile).is_empty());
        assert!(entries(&memo.get(Keys(0, 3).guard())).is_empty());
    }

    /// A release of the whole output leaves nothing held, and a release of every key of the
    /// universe leaves exactly the keys beyond it.
    #[test]
    fn final_guard_after_releasing_everything_or_every_key_is_exact() {
        let memo = memo_over(&source(0..10));
        memo.consume_in_pipeline(InputId::ONLY, All.guard());
        memo.release(All.guard());
        assert_eq!(memo.final_guard(), ints().empty_guard());

        let memo = memo_over(&source(0..10));
        memo.consume_in_pipeline(InputId::ONLY, All.guard());
        memo.release(Keys(0, KEYS - 1).guard());
        assert!(same_region(
            &predicate(&memo.final_guard()),
            &Predicate::True.minus(&keys_predicate(0, KEYS - 1))
        ));
    }

    /// A release of nothing changes neither the cache nor what `final_guard` returns.
    #[test]
    fn a_release_of_nothing_changes_nothing() {
        let memo = memo_over(&source(0..10));
        memo.consume_in_pipeline(InputId::ONLY, All.guard());
        let before = (
            entries(&memo.cached_tile.read().unwrap().tile),
            memo.final_guard(),
        );
        memo.release(ints().empty_guard());
        assert_eq!(
            (
                entries(&memo.cached_tile.read().unwrap().tile),
                memo.final_guard()
            ),
            before
        );
    }

    // ------------------------------------------------------------------------------------
    // What final_guard returns
    // ------------------------------------------------------------------------------------

    /// The final guard of a drained memo is the whole of what it consumed.
    #[test]
    fn final_guard_names_everything_consumed() {
        let source = source(0..10);
        let memo = memo_over(&source);
        memo.consume_in_pipeline(InputId::ONLY, All.guard());
        assert_eq!(memo.final_guard(), ints().universal_guard());
    }

    /// A release of a sub-region leaves the rest: the guard excludes exactly the keys released.
    #[test]
    fn final_guard_excludes_what_was_released() {
        let source = source(0..10);
        let memo = memo_over(&source);
        memo.consume_in_pipeline(InputId::ONLY, All.guard());
        memo.release(indices_between(2, 3));
        let guard = memo.final_guard();
        assert!(same_region(
            &predicate(&guard),
            &Predicate::True.minus(&keys_predicate(2, 3))
        ));
        assert_eq!(
            entries(&memo.cached_tile.read().unwrap().tile),
            rows_of([0, 1, 4, 5, 6, 7, 8, 9])
        );
    }

    /// Rows added after a first consume, and consumed, are in the guard; the released keys are
    /// still out of it.
    #[test]
    fn final_guard_includes_rows_added_and_consumed_later_and_still_excludes_released_ones() {
        let source = source(0..6);
        let memo = memo_over(&source);
        memo.consume_in_pipeline(InputId::ONLY, indices_between(0, 5));
        memo.release(indices_between(2, 3));

        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .rows
            .insert(9, value(9));
        memo.consume_in_pipeline(InputId::ONLY, All.guard());

        let guard = keys_of(&memo.final_guard());
        assert_eq!(guard, (0..KEYS).filter(|k| ![2, 3].contains(k)).collect());
        assert!(guard.contains(&9), "the row added later");
        assert_eq!(
            entries(&memo.cached_tile.read().unwrap().tile),
            rows_of([0, 1, 4, 5, 9])
        );
    }

    /// An input that has stated everything complete and holds no row leaves a cache that states
    /// the universe and holds nothing: its guard is the universe.
    #[test]
    fn final_guard_of_a_memo_over_an_empty_input_is_the_universe() {
        let source = source([]);
        let memo = memo_over(&source);
        memo.consume_in_pipeline(InputId::ONLY, All.guard());
        assert!(entries(&memo.cached_tile.read().unwrap().tile).is_empty());
        assert_eq!(memo.final_guard(), ints().universal_guard());
    }

    /// A cache of outermost keys has no exact difference with a release of a scalar, so
    /// `final_guard` names the gap rather than answering another region.
    #[test]
    #[should_panic(expected = "the guard algebra has no difference")]
    fn guard_minus_of_a_shape_without_a_spelling_panics() {
        let scalar = TileGuard::Scalar(Predicate::qualified(
            Predicate::point(Value::index(1)),
            Predicate::True,
        ));
        guard_minus(&ints().universal_guard(), &scalar);
    }

    /// A memo of groups released beneath its keys holds every path of its groups but the ones
    /// released.
    #[test]
    fn a_release_beneath_the_groups_of_a_memo_leaves_the_paths_unreleased() {
        use crate::interpreter::tile_operators::growing::{NestedInput, nested_tiling};
        let memo = MemoProducer::over(Box::new(NestedInput::over(&source(0..4))), &nested_tiling());
        memo.consume_in_pipeline(InputId::ONLY, nested_tiling().universal_guard());
        // The members at positions 0 and 1 of every group.
        let released = TileGuard::Function(FunctionGuard::Codomain(Box::new(keys_between(0, 1))));
        memo.release(released.clone());
        let before = Projection::of(&memo.complete()).expect("a region of keys");
        let held = Projection::of(&memo.final_guard()).expect("a region of paths");
        let released = Projection::of(&released).expect("a region of paths");
        assert_eq!(held.level(), Some(CurryLevel::new(1)));
        assert_eq!(held.intersect(&released), Projection::Nothing);
        let rejoined = held.union(&released);
        assert_eq!(
            (rejoined.minus(&before), before.minus(&rejoined)),
            (Projection::Nothing, Projection::Nothing),
            "the paths held and the paths released are what was held"
        );
    }

    /// A memo released beneath its keys, over an open range of positions, holds paths beneath its
    /// outermost keys, and its push of them lands in its reader as a region at their level.
    #[test]
    fn a_push_beneath_the_outermost_keys_lands_at_their_level() {
        use crate::interpreter::tile_operators::growing::{NestedInput, nested_tiling};
        let mut memo =
            MemoProducer::over(Box::new(NestedInput::over(&source(0..4))), &nested_tiling());
        push_to(&mut memo, &[1]);
        memo.consume_in_pipeline(InputId::ONLY, nested_tiling().universal_guard());
        memo.release(TileGuard::Function(FunctionGuard::Codomain(Box::new(
            keys_between(0, 1),
        ))));
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], usize::MAX).with_source(&memo);
        dispatcher.finish_by_hand(PipelineId(0), |pushes| pushes.push_final(&memo));
        let crate::interpreter::dispatcher::Next::Morsel(morsel) =
            dispatcher.try_claim(Some(PipelineId(1)))
        else {
            panic!("the reader is queued the push")
        };
        let level = Projection::of(&morsel.guard)
            .expect("a push names a projection")
            .level();
        assert_eq!(level, Some(CurryLevel::new(1)), "{:?}", morsel.guard);
    }

    /// A memo released position by position through the last position of a row, over a finite
    /// range of positions, holds none of the row's positions, and its final guard names the row's
    /// remainder past them, which states the row's end (`BreakingProducer::final_guard`).
    #[test]
    fn a_row_released_through_its_last_position_keeps_only_its_end() {
        use crate::interpreter::tile_operators::test_helpers::TestTileProducer;
        use crate::interpreter::{BaseType, ColumnValue, Extent};
        use bit_set::BitSet;
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::data_function(
                Extent::uint_range(2),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        // 0 ↦ {0 ↦ 1, 1 ↦ 2}, 1 ↦ {0 ↦ 3, 1 ↦ 4}, every level stated complete.
        let tile = Tile::data_function(
            Tile::from_indices(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::from_indices(vec![0, 1, 0, 1]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 3, 4]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let memo = MemoProducer::over(
            Box::new(TestTileProducer::new(tile, tiling.clone())),
            &tiling,
        );
        memo.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        for last in 0..2 {
            memo.release(TileGuard::Function(FunctionGuard::Codomain(Box::new(
                TileGuard::Function(FunctionGuard::Domain(Predicate::qualified(
                    Predicate::point(Value::index(0)),
                    Predicate::at_or_below(Value::index(last)),
                ))),
            ))));
        }
        let row_0 = |here: Predicate| {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                FunctionGuard::Domain(Predicate::qualified(
                    Predicate::point(Value::index(0)),
                    here,
                )),
            ))))
        };
        let held = memo.final_guard();
        let positions = row_0(Predicate::at_or_below(Value::index(1)));
        assert!(
            held.intersect(&positions).is_empty(),
            "row 0 is released through its last position: {held:?}"
        );
        let end = guard_minus(&row_0(Predicate::True), &positions);
        assert!(
            guard_minus(&end, &held).is_empty(),
            "the final guard names row 0's remainder, its end: {held:?}"
        );
    }

    /// A memo of records released at a key whole and at one field's cells under every key holds
    /// the other keys: the field it still holds there names them (`BreakingProducer::final_guard`).
    #[test]
    fn a_release_of_a_fields_cells_leaves_the_keys_held() {
        use crate::interpreter::tile_operators::test_helpers::TestTileProducer;
        use crate::interpreter::{BaseType, ColumnValue, Extent};
        use bit_set::BitSet;
        let int = || Tiling::cells(Extent::Base(BaseType::Int));
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::Record(HashMap::from([("_0".into(), int()), ("_1".into(), int())])),
        );
        // 0 ↦ (_0: 1, _1: 3), 1 ↦ (_0: 2, _1: 4).
        let tile = Tile::data_function(
            Tile::from_indices(vec![0, 1]),
            Box::new(Tile::Record {
                fields: HashMap::from([
                    ("_0".into(), Tile::Scalar(ColumnValue::ints(vec![1, 2]))),
                    ("_1".into(), Tile::Scalar(ColumnValue::ints(vec![3, 4]))),
                ]),
                absent: Default::default(),
            }),
            Predicate::True,
            BitSet::new(),
        );
        let memo = MemoProducer::over(
            Box::new(TestTileProducer::new(tile, tiling.clone())),
            &tiling,
        );
        memo.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        let first_field = TileGuard::Function(FunctionGuard::Codomain(Box::new(
            TileGuard::Record(HashMap::from([
                ("_0".into(), TileGuard::Scalar(Predicate::True)),
                ("_1".into(), TileGuard::Scalar(Predicate::False)),
            ])),
        )));
        memo.release(TileGuard::Or(vec![
            TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::index(0)))),
            first_field,
        ]));
        let held = Projection::of(&memo.final_guard()).expect("a region of keys");
        let key = |k| Projection::admitting(Predicate::point(Value::index(k)));
        assert_eq!(
            held.intersect(&key(0)),
            Projection::Nothing,
            "key 0 is released whole"
        );
        assert_ne!(
            held.intersect(&key(1)),
            Projection::Nothing,
            "key 1 holds field `_1`"
        );
    }

    // ------------------------------------------------------------------------------------
    // Wakes
    // ------------------------------------------------------------------------------------

    /// Notifications reach the consumer once; consuming and finishing publish morsels without
    /// sending another notification.
    #[test]
    fn notification_is_delivered_once_and_consumption_publishes_morsels() {
        use crate::interpreter::notifications::forwarding_consumer_keeping_keys;

        let woken = Arc::new(Cell::new(0));
        let counted = woken.clone();
        let consumer = shared_consumer(Box::new(move || counted.set(counted.get() + 1)));
        let _cx = SubscribeContext::new();
        let notifier = forwarding_consumer_keeping_keys(&consumer);
        let mut memo = memo_over(&source(0..4));
        memo.base = ProducerBase::unowned(MemoProducer::alloc_id(), &ints());

        notifier.announce(&All.projection());

        assert_eq!(
            woken.get(),
            1,
            "the input's notification reaches the consumer"
        );

        memo.consume_in_pipeline(InputId::ONLY, All.guard());

        assert_eq!(
            woken.get(),
            1,
            "consumption sends no additional notification"
        );
        memo.get(All.guard());
        push_to(&mut memo, &[1]);
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], usize::MAX).with_source(&memo);
        dispatcher.finish_by_hand(PipelineId(0), |pushes| memo.finish(InputId::ONLY, pushes));
        assert!(
            dispatcher.claim_any_morsel().is_some(),
            "finish pushed a morsel"
        );
    }

    /// A consumer woken by the input's notification pulls a consuming memo before the driver
    /// consumes the keys notified: it is answered from the rows consumed so far, and the consume
    /// that merges the new rows wakes it no more. The morsel `finish` pushes announces them.
    #[test]
    fn a_consume_wakes_no_consumer_that_pulled_since_the_notification() {
        use crate::interpreter::notifications::forwarding_consumer_keeping_keys;

        let woken = Arc::new(Cell::new(0));
        let counted = woken.clone();
        let consumer = shared_consumer(Box::new(move || counted.set(counted.get() + 1)));
        let _cx = SubscribeContext::new();
        let notifier = forwarding_consumer_keeping_keys(&consumer);
        let mut memo = memo_over(&source(0..4));
        memo.base = ProducerBase::unowned(MemoProducer::alloc_id(), &ints());

        memo.consume_in_pipeline(InputId::ONLY, Keys(0, 1).guard());
        notifier.announce(&Keys(2, 3).projection());

        assert_eq!(woken.get(), 1, "the notification wakes the consumer");

        let pulled = memo.get(All.guard());
        assert_eq!(
            entries(&pulled),
            rows_of([0, 1]),
            "the rows consumed so far"
        );

        memo.consume_in_pipeline(InputId::ONLY, Keys(2, 3).guard());

        assert_eq!(woken.get(), 1, "a consuming memo wakes no consumer");
        assert_eq!(
            entries(&memo.get(All.guard())),
            rows_of(0..4),
            "the rows are merged"
        );
    }

    // ------------------------------------------------------------------------------------
    // Interleavings of consumes, releases and new rows
    // ------------------------------------------------------------------------------------

    /// A consuming memo over a growing input, and the model it is held to.
    struct Run {
        consuming: MemoProducer,
        consuming_source: Shared,
        input: InputModel,
        /// What the memo's output was released at.
        memo_released: Released,
        memo_released_predicate: Predicate,
        /// What the answers the memo merged state complete, together.
        stated: Predicate,
        /// The keys the cache holds.
        cache: BTreeSet<u64>,
        /// Whether an answer stated everything complete, after which the memo reads no more.
        drained: bool,
        /// The seed, the iteration, the initial rows and the steps so far, for a failure.
        trace: String,
    }

    impl Run {
        fn new(initial: &[u64], trace: String) -> Self {
            let consuming_source = growing_source(initial.iter().copied());
            let consuming = memo_over(&consuming_source);
            Self {
                consuming,
                consuming_source,
                input: InputModel::new(initial),
                memo_released: Released::default(),
                memo_released_predicate: Predicate::False,
                stated: Predicate::False,
                cache: BTreeSet::new(),
                drained: false,
                trace,
            }
        }

        fn apply(&mut self, step: Step) {
            self.trace.push_str(&format!(" {step:?}"));
            match step {
                Add(key) => {
                    if self.input.add(key) {
                        self.consuming_source
                            .write()
                            .unwrap_or_else(PoisonError::into_inner)
                            .rows
                            .insert(key, value(key));
                    }
                }
                Close => {
                    self.input.closed = true;
                    self.consuming_source
                        .write()
                        .unwrap_or_else(PoisonError::into_inner)
                        .closed = true;
                }
                Consume(region) => {
                    self.consuming
                        .consume_in_pipeline(InputId::ONLY, region.guard());
                    if !self.drained && !self.input.released.covers(region) {
                        let (answered, stated) = self.input.pull(region);
                        self.cache.extend(answered);
                        self.stated = self.stated.union(&stated);
                        self.drained = self.input.closed && matches!(region, All);
                        // A consume at keys also releases the consumed keys its cache states
                        // complete, in the one release of what the answer stated.
                        if let Keys(..) = region {
                            let complete = self.stated.intersect(&predicate(&region.guard()));
                            self.input.widen_last_release(&complete);
                        }
                    }
                }
                Release(region) => {
                    self.consuming.release(region.guard());
                    if !self.memo_released.covers(region) {
                        let keys = region.keys();
                        self.cache.retain(|key| !keys.contains(key));
                        self.memo_released.add(region);
                        self.memo_released_predicate = self
                            .memo_released_predicate
                            .union(&predicate(&region.guard()));
                    }
                    // The memo passes every release to its input, a repeat included.
                    self.input.release(region);
                }
            }
        }

        /// The consuming memo and the input against the model.
        fn check(&mut self) {
            let trace = &self.trace;
            assert_eq!(
                entries(&self.consuming.cached_tile.read().unwrap().tile),
                rows_of(self.cache.iter().copied()),
                "{trace}: the cache"
            );
            self.input.check(&self.consuming_source, trace);
            if self.input.drained() {
                let guard = predicate(&self.consuming.final_guard());
                let expected = self.stated.minus(&self.memo_released_predicate);
                assert!(
                    same_region(&guard, &expected),
                    "{trace}: the final guard is {guard:?}, not what was stated less what was \
                     released {expected:?}"
                );
            }
        }

        /// Close the input, consume everything, and compare what the consuming memo offers at
        /// each region with the modelled cache cut to it.
        fn finish(&mut self) {
            if !self.input.closed {
                self.apply(Close);
            }
            self.apply(Consume(All));
            self.check();
            for region in [All, Keys(0, 3), Keys(4, 7), Keys(2, 9)] {
                let keys = region.keys();
                assert_eq!(
                    entries(&self.consuming.get(region.guard())),
                    rows_of(self.cache.iter().copied().filter(|key| keys.contains(key))),
                    "{}: offer at {region:?}",
                    self.trace
                );
            }
        }

        fn run(steps: &[Step], initial: &[u64]) {
            let mut run = Run::new(initial, format!("initial {initial:?} steps"));
            for step in steps {
                run.apply(*step);
                run.check();
            }
            run.finish();
        }
    }

    use Region::{All, Keys};
    use Step::{Add, Close, Consume, Release};

    /// Sequences that interleave a consume of part of the input, a release of part of the output
    /// and of what the input holds, rows added before and after a release, at keys the input has
    /// not answered, inside a released region and after the input closes.
    #[test]
    fn enumerated_interleavings_keep_the_model() {
        let sequences: &[&[Step]] = &[
            &[
                Consume(Keys(0, 3)),
                Add(3),
                Consume(Keys(0, 3)),
                Add(8),
                Consume(Keys(4, 11)),
            ],
            &[
                Consume(Keys(0, 3)),
                Release(Keys(1, 2)),
                Add(9),
                Consume(Keys(4, 11)),
                Close,
                Consume(All),
            ],
            &[Add(2), Consume(Keys(0, 3)), Add(3), Consume(Keys(0, 3))],
            &[
                Release(Keys(5, 6)),
                Add(5),
                Add(6),
                Add(7),
                Consume(Keys(4, 8)),
            ],
            &[
                Consume(Keys(0, 5)),
                Consume(Keys(3, 8)),
                Release(Keys(4, 6)),
                Close,
                Consume(All),
            ],
            &[Release(Keys(0, 11)), Add(3), Close, Consume(All)],
            &[
                Close,
                Consume(All),
                Add(4),
                Release(Keys(0, 1)),
                Consume(Keys(0, 6)),
            ],
            &[
                Consume(Keys(2, 5)),
                Release(Keys(2, 5)),
                Add(3),
                Consume(Keys(2, 5)),
            ],
            &[
                Consume(Keys(6, 8)),
                Add(7),
                Add(10),
                Release(Keys(7, 10)),
                Consume(Keys(6, 11)),
            ],
            &[Close, Consume(Keys(0, 3)), Release(All), Consume(All)],
        ];
        for steps in sequences {
            Run::run(steps, &[0, 1, 2, 4, 5, 6]);
        }
    }

    /// Three hundred sequences of fourteen steps each, from a seed of the memo's own. A release
    /// names keys the cache holds half the time.
    #[test]
    fn random_interleavings_keep_the_model() {
        const SEED: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut rng = Rng(SEED);
        for iteration in 0..300 {
            let initial: Vec<u64> = (0..KEYS).filter(|_| rng.below(2) == 0).collect();
            let trace = format!("seed {SEED:#x} iteration {iteration} initial {initial:?} steps");
            let mut run = Run::new(&initial, trace);
            for _ in 0..14 {
                let step = rng.step_among(&run.cache);
                run.apply(step);
                run.check();
            }
            run.finish();
        }
    }
}

/// A cyclic fan-out's store held in a cell of its own: a pull that re-enters it, and a push
/// through the fan-out.
#[cfg(test)]
mod cycle_tests {
    use super::*;
    use crate::interpreter::dispatcher::{Entry, Landing, PipelineId};
    use crate::interpreter::notifications::SharedConsumer;
    use crate::interpreter::tile_operators::SubscribeContext;
    use crate::interpreter::{BaseType, ColumnValue, Extent};

    fn ints() -> Tiling {
        Tiling::cells(Extent::Base(BaseType::Int))
    }

    fn int(value: i64) -> Tile {
        Tile::Scalar(ColumnValue::ints(vec![value]))
    }

    /// What a test shares with a [`StoreDouble`]: the recurrence slot it reads, the consumer
    /// that recurrence slot's subscription notifies, the cycle its fan-out hands it, the
    /// consumer it was subscribed with, and what each of its pulls read of its recurrence.
    #[derive(Default)]
    struct Wiring {
        recurrence: Option<Arc<dyn TileOperator>>,
        inside: Option<Box<dyn Consumer>>,
        cycle: Option<Cycle>,
        own: Option<SharedConsumer>,
        read: Vec<Tile>,
        release_recurrence: bool,
    }

    // shared-state-ok: a test's handle on the double's wiring; no tile passes between
    // operators through it.
    type Wired = Arc<RwLock<Wiring>>;

    /// A store that reads its own fan-out through a recurrence slot on every pull, as a store's
    /// body reads its prior value, and answers `answer`.
    struct StoreDouble {
        base: OperatorBase,
        wiring: Wired,
        answer: Tile,
    }

    impl TileOperator for StoreDouble {
        impl_operator_base!();

        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}

        fn subscribe(
            self: Arc<Self>,
            intent_guard: TileGuard,
            consumer: Box<dyn Consumer>,
            cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            let own: SharedConsumer = Arc::from(consumer);
            let (recurrence, inside) = {
                let mut wiring = self.wiring.write().unwrap_or_else(PoisonError::into_inner);
                wiring.own = Some(own);
                (
                    wiring
                        .recurrence
                        .take()
                        .expect("a test wires the recurrence slot"),
                    wiring
                        .inside
                        .take()
                        .expect("a test wires the cycle's consumer"),
                )
            };
            let recurrence = recurrence.clone().subscribe(intent_guard, inside, cx);
            Box::new(StoreDoubleProducer {
                base: ProducerBase::new(
                    StoreDoubleProducer::alloc_id(),
                    self.tiling(),
                    self.clone(),
                    cx,
                ),
                wiring: self.wiring.clone(),
                recurrence,
                answer: self.answer.clone(),
            })
        }
    }

    struct StoreDoubleProducer {
        base: ProducerBase,
        wiring: Wired,
        recurrence: Box<dyn TileProducer>,
        answer: Tile,
    }

    impl TileProducer for StoreDoubleProducer {
        impl_producer_base!();

        fn get_impl(&self, _guard: TileGuard) -> Tile {
            let read = self
                .recurrence
                .get(self.recurrence.tiling().universal_guard());
            self.wiring
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .read
                .push(read);
            self.answer.clone()
        }

        fn release_impl(&self, _guard: TileGuard) {
            if self
                .wiring
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .release_recurrence
            {
                self.recurrence
                    .release(self.recurrence.tiling().universal_guard());
            }
        }

        fn enter_cycle(&mut self, cycle: Cycle) {
            self.wiring
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .cycle = Some(cycle);
        }
    }

    /// A cyclic fan-out over a [`StoreDouble`] answering `answer`, whose recurrence slot's
    /// subscription notifies the consumer `inside` builds from the wiring.
    fn cyclic(answer: Tile, inside: impl FnOnce(&Wired) -> Box<dyn Consumer>) -> (FanOut, Wired) {
        let wiring = Wired::default();
        let fan = FanOut::new_cyclic(Arc::new(StoreDouble {
            base: OperatorBase::new(ints()),
            wiring: wiring.clone(),
            answer,
        }));
        let consumer = inside(&wiring);
        {
            let mut wired = wiring.write().unwrap_or_else(PoisonError::into_inner);
            wired.recurrence = Some(fan.recurrence_slot());
            wired.inside = Some(consumer);
        }
        (fan, wiring)
    }

    fn cycle_of(wiring: &Wired) -> Cycle {
        let cycle = wiring
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .cycle
            .take();
        cycle.expect("the fan-out hands its store a cycle when the store is subscribed")
    }

    #[rstest::rstest]
    fn a_final_release_reaches_the_store_even_when_the_last_slot_is_reentrant(
        #[values(false, true)] reentrant_last: bool,
    ) {
        let (fan, wiring) = cyclic(int(2), |_| Box::new(|| {}));
        let mut cx = SubscribeContext::new();
        let whole = ints().universal_guard();
        let reader = fan
            .slot()
            .clone()
            .clone()
            .subscribe(whole.clone(), Box::new(|| {}), &mut cx);
        cycle_of(&wiring).publish(&int(1));
        if reentrant_last {
            reader.release(whole.clone());
        }
        wiring
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .release_recurrence = true;
        let store = fan.store().unwrap();
        // A release of the store, even of nothing, releases its recurrence slot under the
        // store's borrow.
        store.write().release(ints().empty_guard());
        // Repeating a release after the borrow ends cannot repair a lost forward.
        reader.release(whole);
        assert!(
            fan.shared
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released
                .is_universal()
        );
        assert!(
            store.read().obsolete_guard().is_universal(),
            "all slots released everything, but the store never received the release"
        );
    }

    #[test]
    fn a_store_borrow_retains_the_reentrant_release() {
        let (fan, wiring) = cyclic(int(2), |_| Box::new(|| {}));
        let mut cx = SubscribeContext::new();
        let whole = ints().universal_guard();
        let reader = fan
            .slot()
            .clone()
            .clone()
            .subscribe(whole.clone(), Box::new(|| {}), &mut cx);
        reader.release(whole.clone());
        wiring
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .release_recurrence = true;
        let store = fan.store().unwrap();
        let borrow = store.write();
        // A release of the store, even of nothing, releases its recurrence slot under the
        // store's borrow.
        borrow.release(ints().empty_guard());
        assert!(!borrow.obsolete_guard().is_universal());
        drop(borrow);
        assert!(store.read().obsolete_guard().is_universal());
    }

    #[test]
    fn the_last_read_borrow_settles_the_exact_union_of_pending_releases() {
        use super::growing::{Input, keys_of, source};
        use super::test_helpers::indices_between;

        let source = source(0..10);
        let store = Store::new(Box::new(Input::over(&source)));
        let first = store.read();
        let last = store.read();
        store.release(indices_between(1, 2));
        store.release(indices_between(5, 6));
        assert!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released
                .is_empty()
        );
        drop(first);
        assert!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released
                .is_empty()
        );
        drop(last);
        let released = source.read().unwrap_or_else(PoisonError::into_inner);
        assert_eq!(released.released.len(), 1);
        assert_eq!(
            keys_of(&released.released[0]),
            [1, 2, 5, 6].into_iter().collect()
        );
    }

    /// A pull of the store reads its recurrence slot, which finds the store's cell borrowed and
    /// is answered the snapshot the store published; the completed pull then replaces it.
    #[test]
    fn a_pull_that_re_enters_the_store_reads_the_published_snapshot() {
        let (fan, wiring) = cyclic(int(2), |_| Box::new(|| {}));
        let mut cx = SubscribeContext::new();
        let mut reader =
            fan.slot()
                .clone()
                .subscribe(ints().universal_guard(), Box::new(|| {}), &mut cx);
        cycle_of(&wiring).publish(&int(1));
        assert_eq!(reader.read_in_pipeline(ints().universal_guard()), int(2));
        assert_eq!(
            wiring.read().unwrap_or_else(PoisonError::into_inner).read,
            vec![int(1)]
        );
        assert_eq!(fan.cached_tile(), Some(int(2)));
    }

    /// A route probe can reach the filter before the store has published a row.
    /// Both the mask and the recurrence wake the reader independently.
    #[test]
    fn a_filter_forwards_both_the_mask_and_the_first_recurrence_delivery() {
        use crate::interpreter::dispatcher::notify_for_test;
        use crate::interpreter::tile_operators::combinators::Filter;
        use crate::interpreter::tile_operators::test_helpers::{
            NotifyingOp, RegionLog, int_column, notify_input,
        };
        use crate::interpreter::{CurryLevel, Predicate, Value};

        let domain = Extent::uint_range(2);
        let tiling = Tiling::data_function(domain.clone(), ints());
        let wiring = Wired::default();
        let fan = FanOut::new_cyclic(Arc::new(StoreDouble {
            base: OperatorBase::new(tiling.clone()),
            wiring: wiring.clone(),
            answer: int_column(vec![0, 1], Predicate::True),
        }));
        let (mask, input) = NotifyingOp::new(
            Tile::data_function(
                Tile::from_uints(vec![0, 1]),
                Box::new(Tile::Scalar(ColumnValue::Bools(vec![true, true]))),
                Predicate::True,
                bit_set::BitSet::new(),
            ),
            Tiling::data_function(domain, Tiling::cells(Extent::Base(BaseType::Bool))),
        );
        let (log, seen) = RegionLog::new();
        {
            let mut wired = wiring.write().unwrap();
            wired.recurrence = Some(Arc::new(Filter::new_at(
                fan.recurrence_slot(),
                Arc::new(mask),
                CurryLevel::OUTERMOST,
            )));
            wired.inside = Some(Box::new(log));
        }
        let _reader = fan.slot().subscribe(
            tiling.universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let store = wiring.read().unwrap().own.clone().unwrap();
        assert!(seen.read().unwrap().is_empty());
        let row = |key| Projection::admitting(Predicate::point(Value::UInt(key)));
        let mut probe = Landing::probe(PipelineId(0));
        crate::interpreter::notifications::notify_shared(&store, &row(0), &mut probe);
        assert_eq!(*seen.read().unwrap(), [row(0)]);
        seen.write().unwrap().clear();

        notify_input(&input, &row(0));
        assert_eq!(*seen.read().unwrap(), [row(0)]);
        notify_for_test(&*store, &row(0));
        assert_eq!(*seen.read().unwrap(), [row(0), row(0)]);

        notify_for_test(&*store, &row(1));
        notify_input(&input, &row(1));
        assert_eq!(*seen.read().unwrap(), [row(0), row(0), row(1), row(1)]);
    }

    /// A push through a cyclic fan-out reaches its readers and its recurrence slots.
    #[test]
    fn a_push_through_a_cyclic_fan_out_reaches_its_recurrence_slots() {
        let (fan, wiring) = cyclic(int(2), |_| Box::new(Entry::new(PipelineId(2), ints())));
        let mut cx = SubscribeContext::new();
        let _reader = fan.slot().clone().subscribe(
            ints().universal_guard(),
            Box::new(Entry::new(PipelineId(1), ints())),
            &mut cx,
        );
        let own = wiring
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .own
            .clone()
            .expect("the store was subscribed");
        let mut landing = Landing::probe(PipelineId(0));
        crate::interpreter::notifications::notify_shared(
            &own,
            &Projection::Everything,
            &mut landing,
        );
        let mut reached: Vec<_> = landing
            .arrivals()
            .into_iter()
            .map(|arrival| arrival.pipeline)
            .collect();
        reached.sort_by_key(|id| id.0);
        assert_eq!(reached, [PipelineId(1), PipelineId(2)]);
    }
}
