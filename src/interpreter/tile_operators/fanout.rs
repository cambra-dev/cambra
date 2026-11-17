use log::trace;
use std::{
    cell::{Cell, RefCell},
    rc::{Rc, Weak},
};

use super::*;
use crate::ccl::provenance::NodeId;
use crate::interpreter::Prefix;
use crate::interpreter::operator_graph::{share, value};
use crate::{
    interpreter::{
        Consumer, Position, Projection, Scheduler,
        scheduler::{
            GatedConsumer, WakeupQueue, forwarding_consumer_keeping_keys, shared_consumer,
        },
    },
    pretty_graph::VizOptions,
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
    /// Cache of the most-recently-returned tile from the inner producer,
    /// used to serve re-entrant `FanOutProducer::get_impl` calls.
    ///
    /// **Replace, not merge**: typical inner producers ([`Memo`] in
    /// particular) already return cumulative tiles, so each non-reentrant
    /// pull supplants the previous cache rather than appending to it.
    cached_tile: Tile,
    /// Re-entrancy guard for the inner subscribe path.  `FanOutSlot::subscribe`
    /// of one slot can transitively trigger `subscribe` on a sibling
    /// (e.g. an induction loop's drive subscribes to its store slot while
    /// the store is subscribing the body that reads the drive).
    /// The re-entrant call sees this set, skips the inner subscribe (the
    /// outer call is doing it), and just returns a `FanOutProducer`.
    subscribing_inner: bool,
}

impl FanOutReentrancy {
    fn publish(&mut self, tile: &Tile) {
        #[cfg(debug_assertions)]
        if let (
            Tile::Store {
                writer_takes: old, ..
            },
            Tile::Store {
                writer_takes: new, ..
            },
        ) = (&self.cached_tile, tile)
        {
            assert!(
                crate::interpreter::WriterTakes::valid_successor(old, new),
                "a publication preserves every writer's settled region and retries only unsettled items"
            );
        }
        self.cached_tile = tile.clone();
    }
}

/// Mutable state shared across all slots from the same [`FanOut`] and all
/// [`FanOutProducer`]s it creates.  Wrapping this in `Rc<RefCell<...>>` and
/// creating it eagerly in [`FanOut::new`] ensures that every slot produced by
/// [`FanOut::slot`] shares the same object from the start — even before any
/// [`TileOperator::subscribe`] call has initialised the inner producer.
struct FanOutShared {
    /// Instance ID shared by all [`FanOutProducer`]s from the same fan-out group.
    id: usize,
    /// Inner producer, set on the first [`FanOutSlot::subscribe`] call.
    producer: Option<Inner>,
    /// Every consumer registered via [`FanOutSlot::subscribe`], in order.
    ///
    /// Stored as `Rc<RefCell<...>>` so that the notification closure can clone the
    /// handles, release the `shared` borrow, and then call each consumer without
    /// holding `shared` across the notification.  This prevents a re-entrant panic
    /// when a consumer (e.g. `SinkConsumer`) calls back into `FanOutProducer::get_impl`,
    /// which itself needs `shared.borrow_mut()`.
    consumers: Vec<Rc<RefCell<Box<dyn Consumer>>>>,
    /// Per-subscriber release guards; intersected before passing upstream.
    release_guards: Vec<TileGuard>,
    /// Whether each subscriber reads through a [`recurrence_slot`](FanOut::recurrence_slot),
    /// parallel to [`consumers`](Self::consumers): an operator inside the store's cycle, which a
    /// push skips.
    recurrence: Vec<bool>,
    current_values: Vec<bool>,
    /// What every slot [`counted_indices`](Self::counted_indices) names, and every retired slot,
    /// had agreed to release the last time one released, and so what this fan-out has already
    /// passed upstream.
    ///
    /// It decides what the input may reclaim and nothing else. A subscriber starts at the
    /// release of the reader it replaces ([`retired`](Self::retired)), and at this region only
    /// where it replaces none: the region is gone, so a subscriber claiming to want it would
    /// hold the intersection back at a frontier no one is waiting on. Within one version every
    /// subscription is made before any data flows, so this is the empty guard then.
    released: TileGuard,
    /// The reader each slot serves, parallel to [`release_guards`](Self::release_guards): the
    /// nodes of the terms whose conversion minted it, across the versions that kept the reader
    /// and were held at the fan-out's last alias or compaction ([`FanOut::alias_readers`]).
    /// Empty for a slot no version replaces a reader through, and for one whose versions are
    /// all gone, which no compilation can name as a predecessor.
    readers: Vec<Vec<Named>>,
    /// The last position each slot's releases have named as a prefix, parallel to
    /// [`release_guards`](Self::release_guards), for an output whose domain is ordered.
    ///
    /// Kept beside the guard rather than read off it, because a drive that finishes releases
    /// the whole domain, and a universal release names no position. It rises only on a release
    /// that is itself a prefix ([`Predicate::as_prefix_in`]), so a release of keys absent above
    /// the drive's cursor does not move it.
    positions: Vec<Option<Position>>,
    /// The slots a version handover found dead, with the readers they served, so that a
    /// subscriber replacing one starts at that reader's release
    /// ([`FanOutSlot::subscribe`]). They hold the reclamation intersection back until the
    /// handover settles ([`FanOut::settle_handover`]), so nothing a replacement still reads is
    /// reclaimed in between.
    retired: Vec<RetiredSlot>,
    /// Whether a version handover is open: from [`FanOut::reopen`] until
    /// [`FanOut::settle_handover`]. While it is, a slot that dies keeps its guard in the
    /// reclamation intersection where it served a reader
    /// ([`counted_indices`](Self::counted_indices)). A replacement for that reader may subscribe
    /// later in the same handover and start at that guard.
    handing_over: bool,
    /// Each subscriber's slot number, parallel to [`release_guards`] and
    /// [`consumers`].
    ///
    /// The [`FanOutProducer`] a subscription handed out owns the strong side, so
    /// a dead entry means that subscriber's producer has been dropped. Its slot
    /// is then skipped: it is not notified, and it holds the release intersection
    /// back only while a handover is open and it served a reader
    /// ([`counted_indices`](Self::counted_indices)).
    ///
    /// A `Cell<usize>` rather than a bare token because the slot number *is* the
    /// subscription's identity, and [`compact`](Self::compact) renumbers. A
    /// producer reads its index out of the cell it shares with this entry, so
    /// dropping dead slots stays compatible with addressing a guard by index:
    /// the survivors are told their new numbers. Without that the list would
    /// grow by one dead slot per replaced subscriber on every reload, forever,
    /// and both the notify walk and the release intersection scan it.
    ///
    /// [`release_guards`]: FanOutShared::release_guards
    /// [`consumers`]: FanOutShared::consumers
    subscribers: Vec<Weak<Cell<usize>>>,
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
    /// The gate the input's notifications pass to the branches through, which a branch's pull
    /// reopens. A second notification before that, naming no key the ones passed since did not,
    /// says nothing they did not, so it stops here, as it does at an operator's shared consumer
    /// (`crate::interpreter::GatedConsumer`).
    admission: crate::interpreter::scheduler::Admission,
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
pub struct Version(Rc<()>);

/// A name that a version gives the reader of a slot ([`FanOutShared::readers`]).
struct Named {
    reader: SlotReader,
    version: Weak<()>,
}

impl Named {
    fn new(reader: SlotReader, version: &Version) -> Self {
        Self {
            reader,
            version: Rc::downgrade(&version.0),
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

/// A slot a version handover found dead ([`FanOutShared::retired`]).
struct RetiredSlot {
    readers: Vec<Named>,
    guard: TileGuard,
    position: Option<Position>,
}

impl FanOutShared {
    /// The release and the last prefix position of the slot that served `reader`, live, dead
    /// or retired.
    fn release_of(&self, reader: SlotReader) -> Option<(&TileGuard, &Option<Position>)> {
        let in_slots = (0..self.readers.len())
            .find(|&i| serves(&self.readers[i], reader))
            .map(|i| (&self.release_guards[i], &self.positions[i]));
        in_slots.or_else(|| {
            self.retired
                .iter()
                .find(|r| serves(&r.readers, reader))
                .map(|r| (&r.guard, &r.position))
        })
    }

    /// Drop every name whose version is no longer held, from every slot and every retired slot.
    fn drop_dead_names(&mut self) {
        for names in self
            .readers
            .iter_mut()
            .chain(self.retired.iter_mut().map(|r| &mut r.readers))
        {
            drop_dead_names(names);
        }
    }

    /// The slots whose subscriber still exists, in subscription order.
    fn live_indices(&self) -> impl Iterator<Item = usize> + '_ {
        self.subscribers
            .iter()
            .enumerate()
            .filter(|(_, s)| s.strong_count() > 0)
            .map(|(i, _)| i)
    }

    /// The slots whose guards constrain what the input may reclaim: every live slot, and while a
    /// handover is open every dead slot that served a reader. A slot under an operator the new
    /// version declined dies when the offer is released
    /// ([`OpConversionContext::release_offer`]), and a replacement for its reader may subscribe
    /// after that.
    ///
    /// [`OpConversionContext::release_offer`]: crate::interpreter::operator_conversion::OpConversionContext::release_offer
    fn counted_indices(&self) -> impl Iterator<Item = usize> + '_ {
        self.subscribers
            .iter()
            .enumerate()
            .filter(|&(i, s)| {
                s.strong_count() > 0 || (self.handing_over && !self.readers[i].is_empty())
            })
            .map(|(i, _)| i)
    }

    /// Drop every slot whose subscriber is gone, renumbering the survivors.
    ///
    /// Each surviving producer learns its new index through the `Cell` it shares
    /// with its entry in [`subscribers`](Self::subscribers), so the three
    /// parallel vectors stay bounded by the number of live subscriptions rather
    /// than by the number ever made.
    ///
    /// Safe only when no producer is mid-pull, since a renumber between a
    /// producer reading its index and using it would address another
    /// subscriber's guard. [`FanOut::reopen`] and [`FanOut::settle_handover`] are the
    /// callers, and they run at a version handover with the graph already torn down.
    ///
    /// It also drops the reader names of every version no operator map holds any more.
    fn compact(&mut self) {
        self.drop_dead_names();
        // Upgrade once: `keep` and the renumbering must agree on which slots are
        // live, and reading liveness twice would let them disagree.
        let live: Vec<_> = self.subscribers.iter().map(Weak::upgrade).collect();
        if live.iter().all(Option::is_some) {
            return;
        }
        for (next, cell) in live.iter().flatten().enumerate() {
            cell.set(next);
        }
        let keep: Vec<bool> = live.iter().map(Option::is_some).collect();
        // A dead slot that served a reader is what that reader's replacement starts at.
        for (at, kept) in keep.iter().enumerate() {
            if !kept && !self.readers[at].is_empty() {
                // A slot that died before the handover stopped counting toward the
                // intersection, which may have moved past it since, and those rows are gone.
                self.retired.push(RetiredSlot {
                    readers: std::mem::take(&mut self.readers[at]),
                    guard: self.release_guards[at].union(&self.released),
                    position: self.positions[at].clone(),
                });
            }
        }
        retain_flagged(&mut self.subscribers, &keep);
        retain_flagged(&mut self.consumers, &keep);
        retain_flagged(&mut self.release_guards, &keep);
        retain_flagged(&mut self.recurrence, &keep);
        retain_flagged(&mut self.readers, &keep);
        retain_flagged(&mut self.positions, &keep);
        retain_flagged(&mut self.current_values, &keep);
        debug_assert_eq!(
            self.consumers.len(),
            self.subscribers.len(),
            "consumers stay parallel to subscribers"
        );
        debug_assert_eq!(
            self.release_guards.len(),
            self.subscribers.len(),
            "release guards stay parallel to subscribers"
        );
    }
}

/// A fan-out's input producer, as [`FanOutShared::producer`] holds it.
enum Inner {
    /// An ordinary fan-out's input, which a slot pulls under the fan-out's shared state.
    Owned(Box<dyn TileProducer>),
    /// A cyclic fan-out's input, a store, in a cell of its own. A slot pulls it under that
    /// cell's borrow alone, with the fan-out's shared state free, so a pull that re-enters
    /// through the store's recurrence finds the cell borrowed and is answered from the snapshot,
    /// and the store can publish its snapshot through the shared state while it steps itself
    /// ([`Cycle`]).
    // shared-state-ok: a cyclic fan-out's input producer, held apart from the fan-out's state
    // so the two borrow separately; what crosses it is the producer, never a tile passed
    // between operators.
    Store(StoreCell),
}

/// The cell a cyclic fan-out holds its store in ([`Inner::Store`]), which a planner reaches.
// shared-state-ok: the name of the cell `Inner::Store` holds, which a planner reaches to drive
// the store as a pipeline breaker; what crosses it is the producer, never a tile.
pub(crate) type StoreCell = Rc<Store>;

/// A cyclic store and releases waiting for its current mutable operation to end.
pub(crate) struct Store {
    // shared-state-ok: the store producer owned by its cyclic fan-out, never a tile channel.
    producer: RefCell<Box<dyn TileProducer>>,
    // shared-state-ok: the accumulated release region, never tiles.
    pending_release: RefCell<Option<TileGuard>>,
}

impl Store {
    fn new(producer: Box<dyn TileProducer>) -> Self {
        Self {
            producer: RefCell::new(producer),
            pending_release: RefCell::new(None),
        }
    }

    pub(crate) fn borrow(&self) -> StoreRef<'_> {
        self.try_borrow()
            .expect("a store is not mutably borrowed while read")
    }

    pub(crate) fn try_borrow(&self) -> Result<StoreRef<'_>, std::cell::BorrowError> {
        Ok(StoreRef {
            producer: Some(self.producer.try_borrow()?),
            store: self,
        })
    }

    pub(crate) fn borrow_mut(&self) -> StoreBorrow<'_, dyn TileProducer> {
        self.try_borrow_mut()
            .expect("a store has one mutable operation at a time")
    }

    pub(crate) fn try_borrow_mut(
        &self,
    ) -> Result<StoreBorrow<'_, dyn TileProducer>, std::cell::BorrowMutError> {
        Ok(StoreBorrow {
            producer: Some(std::cell::RefMut::map(
                self.producer.try_borrow_mut()?,
                |producer| producer.as_mut(),
            )),
            pending_release: &self.pending_release,
        })
    }

    fn release(&self, guard: TileGuard) {
        let mut pending = self.pending_release.borrow_mut();
        *pending = Some(match pending.take() {
            Some(before) => before.union(&guard),
            None => guard,
        });
        drop(pending);
        // An available store settles now; a borrowed store settles when its operation ends.
        drop(self.try_borrow_mut());
    }
}

/// A read borrow settles releases after the last read borrow ends.
pub(crate) struct StoreRef<'a> {
    producer: Option<std::cell::Ref<'a, Box<dyn TileProducer>>>,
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
            drop(self.store.try_borrow_mut());
        }
    }
}

/// A mutable store operation settles deferred releases before relinquishing its borrow.
pub(crate) struct StoreBorrow<'a, T: TileProducer + ?Sized> {
    producer: Option<std::cell::RefMut<'a, T>>,
    pending_release: &'a RefCell<Option<TileGuard>>,
}

impl<'a, T: TileProducer + ?Sized> StoreBorrow<'a, T> {
    /// View the same store through its concrete producer type, retaining release settlement.
    pub(crate) fn map<U: TileProducer + ?Sized>(
        mut self,
        map: impl FnOnce(&mut T) -> &mut U,
    ) -> StoreBorrow<'a, U> {
        StoreBorrow {
            producer: Some(std::cell::RefMut::map(
                self.producer.take().expect("the store is borrowed"),
                map,
            )),
            pending_release: self.pending_release,
        }
    }
}

impl<T: TileProducer + ?Sized> std::ops::Deref for StoreBorrow<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        self.producer.as_deref().expect("the store is borrowed")
    }
}

impl<T: TileProducer + ?Sized> std::ops::DerefMut for StoreBorrow<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        self.producer.as_deref_mut().expect("the store is borrowed")
    }
}

impl<T: TileProducer + ?Sized> Drop for StoreBorrow<'_, T> {
    fn drop(&mut self) {
        let Some(producer) = self.producer.as_deref_mut() else {
            return;
        };
        // A failed operation leaves the pending release for a subsequent successful borrow.
        if std::thread::panicking() {
            return;
        }
        loop {
            let pending = self.pending_release.borrow_mut().take();
            let Some(guard) = pending else {
                break;
            };
            producer.release(guard);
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
    shared: Weak<RefCell<FanOutShared>>,
    domain: Option<Extent>,
}

impl Cycle {
    /// The id of the fan-out, which its recurrence slots answer ([`TileProducer::recurrence_of`]).
    pub(crate) fn fan(&self) -> usize {
        self.shared.upgrade().expect(DEAD_RECURRENCE).borrow().id
    }

    /// Make `tile` the snapshot a re-entrant pull of the fan-out is answered from, as a
    /// completed pull of the store does.
    pub(crate) fn publish(&self, tile: &Tile) {
        let shared = self.shared.upgrade().expect(DEAD_RECURRENCE);
        {
            let mut state = shared.borrow_mut();
            state
                .reentrancy
                .as_mut()
                .expect("a store's fan-out is cyclic")
                .publish(tile);
            if state.live_indices().any(|i| state.current_values[i])
                && let Some(frontier) = crate::interpreter::commit_operator::store_frontier(tile)
            {
                let prefix = crate::interpreter::tiling::domain_prefix_over(
                    vec![frontier.into_value()],
                    std::slice::from_ref(self.domain.as_ref().expect("a flat store has a domain")),
                );
                let current: Vec<usize> = state
                    .live_indices()
                    .filter(|&i| state.current_values[i])
                    .collect();
                for i in current {
                    state.release_guards[i] = state.release_guards[i].union(&prefix);
                }
            }
        }
        release_shared(&shared);
    }
}

/// Keep the elements of `v` whose flag in `keep` is set, in order.
fn retain_flagged<T>(v: &mut Vec<T>, keep: &[bool]) {
    debug_assert_eq!(v.len(), keep.len(), "one flag per element");
    let mut flags = keep.iter();
    v.retain(|_| *flags.next().unwrap_or(&false));
}

/// The consumer a fan-out installs on its input: it forwards the input's region to every live
/// slot's consumer, through the fan-out's gate ([`FanOutShared::admission`]): between pulls a
/// notification passes only where it names a key none passed since the last pull named.
struct FanOutInput {
    shared: Weak<RefCell<FanOutShared>>,
}

impl Consumer for FanOutInput {
    fn notify(&mut self, arrived: &Projection) {
        crate::interpreter::dispatcher::debug_assert_outside_a_run();
        // Clone the consumer handles while holding a short borrow, then release the borrow before
        // calling notify(). This prevents a re-entrant panic when a consumer (e.g. SinkConsumer)
        // calls FanOutProducer::get_impl(), which needs shared.borrow_mut() for the same Rc.
        let Some(shared_rc) = self.shared.upgrade() else {
            return;
        };
        let consumers = {
            let shared = shared_rc.borrow();
            if !shared.admission.admits(arrived) {
                return;
            }
            shared
                .live_indices()
                .map(|i| shared.consumers[i].clone())
                .collect::<Vec<_>>()
        };
        for c in &consumers {
            c.borrow_mut().notify(arrived);
        }
    }

    /// A push reaches every live reader slot's consumer, past the gate that holds back a second
    /// notification, since every pushed region is a work package of a pipeline that reads a slot.
    /// It skips a recurrence slot: the operators inside a store's cycle read the store in pull
    /// mode, within its own pipeline.
    fn push(
        &mut self,
        region: &Projection,
        landing: &mut crate::interpreter::dispatcher::Landing<'_>,
    ) {
        for c in &self.reader_consumers() {
            match c.try_borrow_mut() {
                Ok(mut consumer) => consumer.push(region, landing),
                Err(_) => landing.reentered(),
            }
        }
    }

    /// A route reaches every consumer a push does.
    fn route(&mut self, routes: &mut crate::interpreter::dispatcher::Routes) {
        for c in &self.reader_consumers() {
            match c.try_borrow_mut() {
                Ok(mut consumer) => consumer.route(routes),
                Err(_) => routes.reentered(),
            }
        }
    }
}

impl FanOutInput {
    /// The consumers of the live reader slots, which a push reaches, and none of a recurrence
    /// slot. A clone of each handle, so no borrow of the fan-out is held while a push climbs past.
    fn reader_consumers(&self) -> Vec<Rc<RefCell<Box<dyn Consumer>>>> {
        let Some(shared_rc) = self.shared.upgrade() else {
            return Vec::new();
        };
        let shared = shared_rc.borrow();
        shared
            .live_indices()
            .filter(|&i| !shared.recurrence[i])
            .map(|i| shared.consumers[i].clone())
            .collect()
    }
}

/// RAII guard for the cyclic `FanOut` `subscribing_inner` flag.  Created
/// when we set the flag `true` to drive the inner `subscribe`; its `Drop`
/// resets the flag to `false`.  This makes the path panic-safe — if
/// `input.subscribe(...)` unwinds, the flag is still reset so a later
/// (re-)subscribe attempt doesn't get silently skipped.
struct SubscribingInnerGuard<'a> {
    shared: &'a Rc<RefCell<FanOutShared>>,
}

impl<'a> Drop for SubscribingInnerGuard<'a> {
    fn drop(&mut self) {
        if let Some(re) = self.shared.borrow_mut().reentrancy.as_mut() {
            re.subscribing_inner = false;
        }
    }
}

/// Allows for creating multiple TileOperators that all point to the same
/// underlying operator.  Call [`FanOut::slot`] to get additional handles;
/// subscribing to any handle will reuse the same inner producer.
pub struct FanOut {
    // shared-state-ok: the fan-out's own input operator, shared with the slots
    // that are views of this one operator. It holds an *operator*, not values
    // passed between operators — the same reason `CycleSlot` is legitimate.
    input: Rc<RefCell<Box<dyn TileOperator>>>,
    tiling: Tiling,
    /// All mutable shared state.  Created eagerly so that slots produced by
    /// [`FanOut::slot`] always share the same object.
    shared: Rc<RefCell<FanOutShared>>,
    /// Whether any slots have been created yet.
    // shared-state-ok: construction-time bookkeeping of the `FanOut` itself, not a
    // channel between operators — it records that `slot` has been called, and no
    // value ever passes through it.
    used: RefCell<bool>,
}

impl FanOut {
    /// Construct a new `FanOut` wrapping `input`.  Use this for ordinary
    /// (non-cyclic) op graphs; the resulting fan-out doesn't pay any
    /// cyclic-mode overhead.  If a slot of this fan-out ends up
    /// feeding back into its own input (e.g. a store recurrence closing
    /// through the fan-out), use [`FanOut::new_cyclic`] instead.
    pub fn new(input: Box<dyn TileOperator>) -> Self {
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
    pub fn new_cyclic(input: Box<dyn TileOperator>) -> Self {
        let cached_tile = input.tiling().empty_tile();
        Self::new_with_reentrancy(
            input,
            Some(FanOutReentrancy {
                cached_tile,
                subscribing_inner: false,
            }),
        )
    }

    fn new_with_reentrancy(
        input: Box<dyn TileOperator>,
        reentrancy: Option<FanOutReentrancy>,
    ) -> Self {
        let tiling = input.tiling().clone();
        let shared = Rc::new(RefCell::new(FanOutShared {
            id: FanOutProducer::alloc_id(),
            producer: None,
            consumers: Vec::new(),
            release_guards: Vec::new(),
            recurrence: Vec::new(),
            current_values: Vec::new(),
            released: tiling.empty_guard(),
            readers: Vec::new(),
            positions: Vec::new(),
            retired: Vec::new(),
            handing_over: false,
            subscribers: Vec::new(),
            reentrancy,
            admission: crate::interpreter::scheduler::Admission::new(Notified::clear()),
            source_producers: Vec::new(),
        }));
        Self {
            input: Rc::new(RefCell::new(input)),
            tiling,
            shared,
            used: RefCell::new(false),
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
    pub fn slot(&self) -> Box<dyn TileOperator> {
        self.slot_holding(
            FanHold::Reader {
                shared: self.shared.clone(), // shares the Rc — always connected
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
    ) -> Box<dyn TileOperator> {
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
    pub fn recurrence_slot(&self) -> Box<dyn TileOperator> {
        self.slot_holding(
            FanHold::Recurrence {
                shared: Rc::downgrade(&self.shared),
                input: Rc::downgrade(&self.input),
            },
            false,
            None,
        )
    }

    /// A flat store read that retains each key's current value without retaining its history.
    pub(crate) fn current_slot(&self) -> Box<dyn TileOperator> {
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
    ) -> Box<dyn TileOperator> {
        let result = FanOutSlot {
            hold,
            current_values,
            base: OperatorBase::new(self.tiling.clone()),
            primary: !*self.used.borrow(),
            reader,
        };
        *self.used.borrow_mut() = true;
        Box::new(result)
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
        f(&**self.input.borrow())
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
            .borrow()
            .reentrancy
            .as_ref()
            .map(|r| r.cached_tile.clone())
    }

    /// The id every slot's producer of this fan-out names.
    #[cfg(test)]
    pub(crate) fn id(&self) -> usize {
        self.shared.borrow().id
    }

    /// A cyclic fan-out's store, which a test drives as a pipeline breaker. `None` for an
    /// ordinary fan-out, and before the store is subscribed.
    #[cfg(test)]
    pub(crate) fn store(&self) -> Option<StoreCell> {
        match &self.shared.borrow().producer {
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
        self.shared.borrow().released.is_universal()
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
    /// ([`FanOutShared::positions`]).
    pub fn released_position_of(&self, reader: SlotReader) -> Option<Position> {
        let shared = self.shared.borrow();
        shared.release_of(reader).and_then(|(_, at)| at.clone())
    }

    /// The most names one slot of this fan-out answers to, over its live, dead and retired
    /// slots.
    #[cfg(test)]
    pub(crate) fn most_names_of_a_slot(&self) -> usize {
        let shared = self.shared.borrow();
        shared
            .readers
            .iter()
            .chain(shared.retired.iter().map(|r| &r.readers))
            .map(Vec::len)
            .max()
            .unwrap_or(0)
    }

    /// What the slot that served `reader` released, live, dead or retired; `None` where no
    /// slot served it.
    pub fn released_by(&self, reader: SlotReader) -> Option<TileGuard> {
        let shared = self.shared.borrow();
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
        let mut shared = self.shared.borrow_mut();
        let shared = &mut *shared;
        shared.drop_dead_names();
        let lists = shared
            .readers
            .iter_mut()
            .chain(shared.retired.iter_mut().map(|r| &mut r.readers));
        for readers in lists {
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
        let mut shared = self.shared.borrow_mut();
        shared.compact();
        shared.retired.clear();
        shared.handing_over = false;
    }

    /// The name of every producer registered with a data source from inside
    /// this fan-out's input chain, nested fan-outs included, when the chain was
    /// subscribed. Empty before the first subscription.
    pub fn source_producers(&self) -> Vec<String> {
        self.shared.borrow().source_producers.clone()
    }

    /// Reopen this fan-out for a fresh set of slots, keeping the inner
    /// producer and everything it has accumulated.
    ///
    /// For carrying one operator across a program reload. The
    /// [`inspect`](TileOperator::inspect) bookkeeping resets: which slot renders the input subtree
    /// and which renders a back-reference. The dead slots retire, and the handover stays open until
    /// [`settle_handover`](Self::settle_handover): until then every slot that served a reader holds
    /// the reclamation intersection back, dead or alive, so a replacement starts at a guard nothing
    /// has reclaimed past. A subscriber the reload carried forward keeps its guard.
    pub fn reopen(&self) {
        *self.used.borrow_mut() = false;
        let mut shared = self.shared.borrow_mut();
        shared.compact();
        shared.handing_over = true;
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
        shared: Rc<RefCell<FanOutShared>>,
        // shared-state-ok: the fan-out's own input operator, the same handle as
        // [`FanOut::input`] — a slot is a view of one fan-out, not a second
        // one. It holds an *operator*, not values passed between operators.
        input: Rc<RefCell<Box<dyn TileOperator>>>,
    },
    /// A recurrence's handle on a fan-out whose input chain contains it.
    Recurrence {
        shared: Weak<RefCell<FanOutShared>>,
        input: Weak<RefCell<Box<dyn TileOperator>>>,
    },
}

/// Why a recurrence's `Weak` is always upgradable where it is read.
const DEAD_RECURRENCE: &str = "a recurrence reads the fan-out whose input chain it sits in, and \
     that read happens only while the fan-out's store is pulled or steps itself";

impl FanHold {
    fn shared(&self) -> Rc<RefCell<FanOutShared>> {
        match self {
            FanHold::Reader { shared, .. } => shared.clone(),
            FanHold::Recurrence { shared, .. } => shared.upgrade().expect(DEAD_RECURRENCE),
        }
    }

    /// Read the fan-out's input operator. The cell never leaves `FanHold`, so
    /// the one place an operator handle is shared is the `Reader` field.
    fn with_input<R>(&self, f: impl FnOnce(&dyn TileOperator) -> R) -> R {
        match self {
            FanHold::Reader { input, .. } => f(&**input.borrow()),
            FanHold::Recurrence { input, .. } => {
                f(&**input.upgrade().expect(DEAD_RECURRENCE).borrow())
            }
        }
    }

    /// Subscribe to the fan-out's input operator, the one use that needs it
    /// mutably.
    fn subscribe_input(
        &self,
        intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        scheduler: &mut Scheduler,
    ) -> Box<dyn TileProducer> {
        match self {
            FanHold::Reader { input, .. } => {
                input
                    .borrow_mut()
                    .subscribe(intent_guard, consumer, scheduler)
            }
            FanHold::Recurrence { input, .. } => input
                .upgrade()
                .expect(DEAD_RECURRENCE)
                .borrow_mut()
                .subscribe(intent_guard, consumer, scheduler),
        }
    }
}

struct FanOutSlot {
    // shared-state-ok: the same operator handle as [`FanOut::input`] and the same
    // mutable state as [`FanOut::shared`] — a slot is a view of one fan-out,
    // not a second one. Operators and their bookkeeping, not values.
    hold: FanHold,
    /// The tiling is the fan-out's, forwarded to every slot of it.
    base: OperatorBase,
    /// True for the first handle returned by [`FanOut::slot`], false for subsequent ones.
    /// The primary renders its input subtree in inspect; copies emit a back-reference.
    primary: bool,
    /// The reader this slot serves, named by the version that minted it, and the one it
    /// replaces ([`FanOut::slot_read_by`]).
    reader: Option<(Named, Option<SlotReader>)>,
    current_values: bool,
}

impl FanOutSlot {
    fn shared(&self) -> Rc<RefCell<FanOutShared>> {
        self.hold.shared()
    }
}

impl TileOperator for FanOutSlot {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        self.hold.with_input(|op| visit(share(op)));
    }

    fn inspect(&self, opts: &VizOptions) -> InspectNode {
        let id = self.shared().borrow().id;
        if self.primary {
            InspectNode::new(format!("FanOut#{id}"))
                .with_tiling(self.tiling().to_string())
                .child("input", self.hold.with_input(|op| op.inspect(opts)))
        } else {
            InspectNode::leaf(format!("→ FanOut#{id}"))
        }
    }

    fn subscribe(
        &mut self,
        intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        scheduler: &mut Scheduler,
    ) -> Box<dyn TileProducer> {
        // Register the consumer and reserve its release-guard slot. The slot
        // number lives in the cell the producer holds, so `compact` can renumber.
        let slot = Rc::new(Cell::new(0usize));
        let shared_rc = self.shared();
        let (seed, inherited) = {
            let mut shared = shared_rc.borrow_mut();
            slot.set(shared.consumers.len());
            shared.consumers.push(Rc::new(RefCell::new(consumer)));
            // A slot subscribes once, so its name moves into the fan-out's record.
            let (reader, predecessor) = self.reader.take().unzip();
            // A reader that replaces one starts where that one released, and every other
            // starts at what the fan-out has reclaimed.
            let carried = predecessor
                .flatten()
                .and_then(|p| shared.release_of(p))
                .map(|(guard, at)| (guard.clone(), at.clone()));
            let inherited = carried.as_ref().map(|(guard, _)| guard.clone());
            let (seed, position) = match carried {
                Some((guard, at)) => {
                    // The intersection ran over the predecessor's slot, so what it reclaimed
                    // the predecessor had released. Otherwise the replacement would ask for
                    // rows that are gone.
                    debug_assert!(
                        guard.subsumes(&shared.released),
                        "a replaced reader's release covers what the fan-out reclaimed: \
                         {guard:?} vs {:?}",
                        shared.released
                    );
                    (guard, at)
                }
                None => (shared.released.clone(), None),
            };
            debug_assert!(
                reader.as_ref().is_none_or(|named| shared
                    .live_indices()
                    .all(|i| !serves(&shared.readers[i], named.reader))),
                "one live slot of a fan-out serves each reader: {:?}",
                reader.as_ref().map(|named| named.reader)
            );
            shared.release_guards.push(seed.clone());
            shared.readers.push(reader.into_iter().collect());
            shared.positions.push(position);
            shared.current_values.push(self.current_values);
            shared
                .recurrence
                .push(matches!(self.hold, FanHold::Recurrence { .. }));
            shared.subscribers.push(Rc::downgrade(&slot));
            (seed, inherited)
        }; // borrow released here before we might call input.subscribe

        // Decide whether *this* call should drive the inner subscribe.
        // `producer.is_none()` is the standard "first subscription" check;
        // in cyclic mode, `!reentrancy.subscribing_inner` makes the path
        // re-entrancy-safe: a sibling-slot subscribe triggered from
        // inside the inner subscribe call sees the flag set and just
        // returns a producer (the outer call will populate `producer`
        // before anyone pulls).
        let should_subscribe = {
            let mut shared = shared_rc.borrow_mut();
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
        // We must not hold a borrow of `shared` during `input.subscribe`
        // because that call may synchronously fire the notification closure,
        // which itself borrows `shared`.
        if should_subscribe {
            // RAII: any path out of this block (success or panic) resets
            // `subscribing_inner` to `false`.  Without the guard, a panic
            // from `input.subscribe(...)` would leave the flag set
            // forever and silently skip every future subscribe attempt
            // on this fan-out.
            let _guard = SubscribingInnerGuard { shared: &shared_rc };
            let shared_weak = Rc::downgrade(&shared_rc);
            scheduler.begin_source_producers();
            let inner = self.hold.subscribe_input(
                intent_guard,
                Box::new(FanOutInput {
                    shared: shared_weak,
                }),
                scheduler,
            );
            let producers = scheduler.end_source_producers();
            let mut shared = shared_rc.borrow_mut();
            let (held, cell) = match shared.reentrancy.is_some() {
                true => {
                    let cell = Rc::new(Store::new(inner));
                    (Inner::Store(cell.clone()), Some(cell))
                }
                false => (Inner::Owned(inner), None),
            };
            shared.producer = Some(held);
            shared.source_producers = producers;
            drop(shared);
            if let Some(cell) = cell {
                cell.borrow_mut().enter_cycle(Cycle {
                    shared: Rc::downgrade(&shared_rc),
                    domain: match self.tiling() {
                        Tiling::Store { domain, .. } => Some(domain.clone()),
                        _ => None,
                    },
                });
            }
            // `_guard` drops here, resetting `subscribing_inner`.
        }

        let mut base =
            ProducerBase::new(shared_rc.borrow().id, self.tiling(), &self.base, scheduler);
        base.obsolete_guard = seed;
        Box::new(FanOutProducer {
            base,
            // The fan-out's own id rather than a fresh one, so every slot's
            // producer reads as the same `FanOut#n`. `ProbeTable` keys on
            // `(node_id, producer_id)`, and that stays unique here because each
            // slot is its own operator with its own `NodeId` — the first
            // component separates them, not the second. Subscribing one slot
            // twice would land both producers in one slot; nothing does, and
            // `FanOut::slot` mints a fresh slot per call.
            // The producer a subscription hands out holds the fan-out the same
            // way this slot does: a recurrence's producer must not own it
            // either.
            hold: self.hold.clone(),
            slot,
            inherited,
        })
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        self.hold.with_input(|op| op.result_correlation())
    }
}

struct FanOutProducer {
    base: ProducerBase,
    /// Shared state (consumers + release guards), held the same way the slot
    /// this producer came from holds it — see [`FanHold`].
    hold: FanHold,
    /// This producer's index into `shared.consumers` and `shared.release_guards`,
    /// and the token that keeps its slot counted for as long as the producer
    /// exists — one object, since the index *is* the subscription's identity.
    /// Written by [`FanOutShared::compact`]. See [`FanOutShared::subscribers`].
    // shared-state-ok: which slot this subscription owns — bookkeeping between a
    // producer and the fan-out it subscribed to, not a back channel for data. No
    // tile, tile guard, or program value passes through it; a producer only reads
    // it to index its own release guard, which it would have done with a plain
    // `usize` if dead slots never had to be reclaimed.
    slot: Rc<Cell<usize>>,
    /// The release this subscription started at because its slot replaces a reader across a
    /// reload: that reader's release, read off its slot. `None` for a slot that replaces no
    /// reader of this fan-out, which starts at [`FanOutShared::released`] instead.
    inherited: Option<TileGuard>,
}

impl FanOutProducer {
    /// This producer's current slot number.
    fn index(&self) -> usize {
        self.slot.get()
    }

    fn shared(&self) -> Rc<RefCell<FanOutShared>> {
        self.hold.shared()
    }
}

impl TileProducer for FanOutProducer {
    impl_producer_base!();

    fn inherited_release(&self) -> Option<&TileGuard> {
        self.inherited.as_ref()
    }

    /// The fan-out's input, which every slot pulls through the shared state. Nothing is
    /// visited while a pull holds that state, or after a recurrence's fan-out has gone.
    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        let shared = match &self.hold {
            FanHold::Reader { shared, .. } => Some(shared.clone()),
            FanHold::Recurrence { shared, .. } => shared.upgrade(),
        };
        let Some(shared) = shared else {
            return;
        };
        let Ok(shared) = shared.try_borrow() else {
            return;
        };
        match &shared.producer {
            Some(Inner::Owned(input)) => visit("input", &**input),
            Some(Inner::Store(cell)) => {
                if let Ok(input) = cell.try_borrow() {
                    visit("input", &**input);
                }
            }
            None => {}
        }
    }

    /// A reader slot visits its fan-out's input. A recurrence slot visits nothing: it sits in a
    /// store's cycle, and the walk reaches the store through a reader slot
    /// (`TileProducer::store_read`).
    fn visit_input_producers_mut(&mut self, visit: &mut dyn FnMut(&str, &mut dyn TileProducer)) {
        let FanHold::Reader { shared, .. } = &self.hold else {
            return;
        };
        let cell = match &mut shared.borrow_mut().producer {
            Some(Inner::Owned(input)) => {
                visit("input", &mut **input);
                return;
            }
            Some(Inner::Store(cell)) => cell.clone(),
            None => return,
        };
        if let Ok(mut input) = cell.try_borrow_mut() {
            visit("input", &mut *input);
        }
    }

    fn store_read(&self) -> Option<StoreRead> {
        let FanHold::Reader { shared, .. } = &self.hold else {
            return None;
        };
        let shared = shared.borrow();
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
        match &self.hold {
            FanHold::Recurrence { shared, .. } => shared.upgrade().map(|shared| shared.borrow().id),
            FanHold::Reader { .. } => None,
        }
    }

    /// No children: a fan-out's input is one producer however many slots read it, so a
    /// slot does not list it.
    fn add_inspect_children(&self, node: InspectNode, _opts: &VizOptions) -> InspectNode {
        node
    }

    /// A cyclic fan-out's cached snapshot, shared by every slot, so counted at the first.
    fn state_info(&self) -> ProducerStateInfo {
        if self.index() != 0 {
            return ProducerStateInfo::default();
        }
        let shared = self.shared();
        let shared = shared.borrow();
        ProducerStateInfo::holding(
            shared
                .reentrancy
                .as_ref()
                .map_or(0, |re| re.cached_tile.cell_count()),
        )
    }

    fn inspect(&self, opts: &VizOptions) -> InspectNode {
        if self.index() == 0 {
            let node = InspectNode::new(self.name()).with_tiling(self.tiling().to_string());
            let node = match self.state_info().values {
                0 => node,
                held => node.with_held_values(held),
            };
            let shared = self.shared();
            let shared = shared.borrow();
            let input = match shared
                .producer
                .as_ref()
                .expect("an inspected slot is subscribed")
            {
                Inner::Owned(input) => input.inspect(opts),
                // A store stepping itself has its cell borrowed, and is drawn as a leaf then.
                Inner::Store(cell) => match cell.try_borrow() {
                    Ok(store) => store.inspect(opts),
                    Err(_) => InspectNode::leaf("store, stepping".to_string()),
                },
            };
            node.child("input", input)
        } else {
            InspectNode::leaf(format!("→ {}", self.name()))
        }
    }

    fn restates(&self) -> Restates {
        Restates::Every
    }

    /// A cyclic fan-out reads its input whole ([`get_impl`](Self::get_impl)); any other pulls
    /// it at the level it is pulled at.
    fn input_level(&self, _role: &str, level: CurryLevel) -> Option<CurryLevel> {
        let cyclic = self.shared().borrow().reentrancy.is_some();
        (!cyclic).then_some(level)
    }

    fn get_impl(&mut self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        let shared_rc = self.shared();
        // Reopened before the pull, as an operator's gate is (`TileProducer::get`), and so by
        // a pull that reads nothing.
        shared_rc.borrow().admission.reopen();
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let cyclic = shared_rc.borrow().reentrancy.is_some();
        // A sibling that re-enters mid-pull is answered from the cache of the last completed
        // pull, which has to cover whatever region that sibling asks for: a cyclic fan-out reads
        // its input whole.
        let projection_guard = match cyclic {
            true => self.tiling().universal_guard(),
            false => projection.guard(self.tiling()),
        };
        // A cyclic fan-out's store is pulled under its own cell's borrow, with the shared state
        // free. A sibling slot that re-enters mid-pull finds the cell borrowed and is served the
        // latest snapshot instead of re-entering the store, which would alias `&mut`; so is a
        // pull while the store steps itself as a pipeline breaker.
        let store = match &shared_rc.borrow().producer {
            Some(Inner::Store(cell)) => Some(cell.clone()),
            _ => None,
        };
        let mut result = match store {
            Some(cell) => match cell.try_borrow_mut() {
                Ok(mut producer) => {
                    let tile = producer.get(projection_guard);
                    trace!("{} received {tile:?}", self.name());
                    // Replace, not merge: inner producers like `Memo` already return cumulative
                    // tiles, so each pull supplants the previous snapshot.
                    shared_rc
                        .borrow_mut()
                        .reentrancy
                        .as_mut()
                        .expect("a fan-out holding a store is cyclic")
                        .publish(&tile);
                    tile
                }
                Err(_) => {
                    let cached = shared_rc
                        .borrow()
                        .reentrancy
                        .as_ref()
                        .expect("a fan-out holding a store is cyclic")
                        .cached_tile
                        .clone();
                    trace!("{} serving cached (re-entrant): {cached:?}", self.name());
                    cached
                }
            },
            None => match shared_rc
                .borrow_mut()
                .producer
                .as_mut()
                .expect("a pulled slot is subscribed")
            {
                Inner::Owned(producer) => producer.get(projection_guard),
                Inner::Store(_) => unreachable!("matched above"),
            },
        };

        // Filter by the stored obsolete guard. Because upstream retains data according to the
        // intersection of all obsolete guards, it may have more data than this specific consumer
        // is interested in.
        let guard = shared_rc.borrow().release_guards[self.index()].clone();
        trace!("{} removing {guard:?} from {result:?}", self.name());
        result.remove_guarded(guard);
        result.restrict_to(&projection, self.tiling());
        result
    }

    fn release_impl(&mut self, obsolete_guard: TileGuard) {
        let shared_rc = self.shared();
        let mut shared = shared_rc.borrow_mut();
        // Union with the existing stored guard so that the accumulated set of
        // delivered data grows monotonically.  Replacing (instead of union-ing)
        // would forget previously-released ranges, causing FanOutSlot to
        // re-deliver data that a consumer has already released.
        let index = self.index();
        let accumulated = shared.release_guards[index].union(&obsolete_guard);
        trace!(
            "{} slot {index} accumulate {:?} + {obsolete_guard:?} = {accumulated:?}",
            self.name(),
            shared.release_guards[index]
        );
        // The slot's position rises to the last position of whichever of its accumulated
        // release and this increment is a prefix: a drive that releases position by position
        // releases no prefix each time but accumulates one, and a release of keys absent above
        // the drive's cursor leaves the accumulated release no prefix while the drive's own
        // increments still are.
        let domain = self.tiling().domain_extent();
        let through = |guard: &TileGuard| match guard {
            TileGuard::Function(FunctionGuard::Domain(pred)) => {
                match pred.as_prefix_in(domain.as_ref()) {
                    Some(Prefix::Through(position)) => Some(position),
                    _ => None,
                }
            }
            _ => None,
        };
        let position = through(&accumulated).max(through(&obsolete_guard));
        shared.positions[index] = shared.positions[index].clone().max(position);
        shared.release_guards[index] = accumulated;
        drop(shared);
        release_shared(&shared_rc);
    }
}

/// Release upstream what every live slot, and every slot an open handover holds, has released
/// ([`FanOutShared::released`]).
fn release_shared(shared_rc: &Rc<RefCell<FanOutShared>>) {
    let mut shared = shared_rc.borrow_mut();
    // Live subscribers and the slots an open handover holds constrain the release: the ones it
    // retired and the ones that died since. Outside a handover a subscriber whose producer has
    // been dropped never releases again, so counting its guard would hold the intersection
    // wherever that subscriber left it and the input would retain everything from there on.
    let mut guards = shared
        .counted_indices()
        .map(|i| &shared.release_guards[i])
        .chain(shared.retired.iter().map(|r| &r.guard));
    let Some(first) = guards.next() else {
        return;
    };
    let intersection = guards.fold(first.clone(), |guard, other| guard.intersect(other));
    if intersection == shared.released {
        return;
    }
    shared.released = intersection.clone();
    let Some(inner) = shared.producer.as_mut() else {
        return;
    };
    let cell = match inner {
        Inner::Owned(producer) => {
            producer.release(intersection);
            return;
        }
        Inner::Store(cell) => cell.clone(),
    };
    drop(shared);
    cell.release(intersection);
}

/// Regions a memo must read: initially everything, then unread or notified regions.
/// The input consumer and memo share this projection so notifications update it directly.
#[derive(Clone)]
struct DirtyRegion(
    // shared-state-ok: cache invalidation regions shared with the input consumer; no tiles.
    Rc<RefCell<Projection>>,
);

impl DirtyRegion {
    fn new() -> Self {
        Self(Rc::new(RefCell::new(Projection::Everything)))
    }

    fn record(&self, region: &Projection) {
        let mut dirty = self.0.borrow_mut();
        *dirty = dirty.union(region);
    }

    fn remove(&self, region: &Projection) {
        let mut dirty = self.0.borrow_mut();
        *dirty = dirty.minus(region);
    }

    fn intersects(&self, region: &Projection) -> bool {
        self.0.borrow().intersect(region) != Projection::Nothing
    }

    /// The region itself.
    fn region(&self) -> Projection {
        self.0.borrow().clone()
    }

    fn consumer(&self, downstream: Box<dyn Consumer>) -> Box<dyn Consumer> {
        Box::new(DirtyConsumer {
            dirty: self.clone(),
            downstream,
        })
    }
}

struct DirtyConsumer {
    dirty: DirtyRegion,
    downstream: Box<dyn Consumer>,
}

impl Consumer for DirtyConsumer {
    fn notify(&mut self, region: &Projection) {
        crate::interpreter::dispatcher::debug_assert_outside_a_run();
        self.dirty.record(region);
        self.downstream.notify(region);
    }

    fn push(
        &mut self,
        region: &Projection,
        landing: &mut crate::interpreter::dispatcher::Landing<'_>,
    ) {
        self.downstream.push(region, landing);
    }

    fn route(&mut self, routes: &mut crate::interpreter::dispatcher::Routes) {
        self.downstream.route(routes);
    }
}

/// An operator that logically forwards data from its input to its
/// consumer, but caches it so that the data doesn't have to be recomputed.
/// This involves storing the current Tile, merging new Tiles in as they arrive,
/// and immediately releasing upstream according to the received Tiles.
pub struct Memo {
    pub input: Box<dyn TileOperator>,
    /// The tiling is `input`'s, forwarded unchanged.
    base: OperatorBase,
}

impl Memo {
    pub fn new(input: Box<dyn TileOperator>) -> Self {
        let tiling = input.tiling().clone();
        Self {
            base: OperatorBase::new(tiling),
            input,
        }
    }
}

impl TileOperator for Memo {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
    }

    fn subscribe(
        &mut self,
        intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        scheduler: &mut Scheduler,
    ) -> Box<dyn TileProducer> {
        let dirty = DirtyRegion::new();
        let (consumer, gate) = shared_consumer(consumer);
        let (entry, placement) = crate::interpreter::dispatcher::Entry::unplaced(
            self.input.tiling().clone(),
            dirty.consumer(forwarding_consumer_keeping_keys(
                &consumer,
                &scheduler.wakeup_queue(),
            )),
        );
        share_breaker(MemoProducer::new(
            ProducerBase::new(
                MemoProducer::alloc_id(),
                self.tiling(),
                &self.base,
                scheduler,
            )
            .sharing(gate)
            .breaking(consumer.shared().clone(), placement),
            self.input
                .subscribe(intent_guard, Box::new(entry), scheduler),
            dirty,
            consumer,
            scheduler.wakeup_queue(),
        ))
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        self.input.result_correlation()
    }
}

pub(crate) struct MemoProducer {
    base: ProducerBase,
    input: Box<dyn TileProducer>,
    cached_tile: Tile,
    /// The region of the input the cache may not hold the answer for: what the memo has not
    /// read, and what its input has notified since it was read.
    ///
    /// A pull answers from the cache over a region outside this one, and reads the input over a
    /// region inside it. A pull at part of it reads that part: the rest stays until a pull reads
    /// it. The input's silence says nothing about a region never pulled, so it starts as
    /// [`Everything`](Projection::Everything).
    dirty: DirtyRegion,
    /// Set once this producer has released its input **universally**, which it
    /// does as soon as the input hands over a complete tile.
    ///
    /// Until the input notifies again, pulling it is pointless work: a conforming input
    /// answers empty for a region it has released, which merges to nothing. So skipping the
    /// pull is an optimization: a release build takes it, and a debug build once it has
    /// probed the drained input. A drained input inside a loop's cycle delivers again where a
    /// round has it read again (`read_again`), and every build reads the region it notified
    /// — see [`Self::get_impl`].
    upstream_drained: bool,
    /// Whether a pull nothing notified has re-read the input since the last read, which only
    /// a debug build does. The probe asks whether the input changed without notifying; until
    /// the memo reads again, a second probe asks what the first answered.
    gate_probed: bool,
    /// Whether the drained input has been pulled since it last notified, which only a debug
    /// build reads. A probe asks whether the input still answers empty for what it released;
    /// until the input notifies, the answer cannot have changed.
    drain_probed: bool,
    /// Whether the memo is in consuming mode for the run ([`Breaker::enter_consuming_mode`]): it
    /// then answers from its cache and never pulls its input.
    consuming: bool,
    /// This memo's consumer, woken through [`wakeups`](Self::wakeups) when a pull nothing
    /// notified finds data the cache did not hold.
    ///
    /// A memo answers from its cache until its input notifies, so every consumer downstream
    /// counts on its output changing only after a notification. A pull taken without one, a
    /// drained input a debug build still probes, can still find new data, and then the
    /// change reaches no one: a sibling memo over the same input has already answered from
    /// its own cache and will keep doing so.
    consumer: GatedConsumer,
    wakeups: WakeupQueue,
}

impl MemoProducer {
    /// A memo over `input` with an empty cache that has read nothing: every region starts dirty.
    /// `dirty` records what the input notifies, and `wakeups` carries the consumer's wakes.
    fn new(
        base: ProducerBase,
        input: Box<dyn TileProducer>,
        dirty: DirtyRegion,
        consumer: GatedConsumer,
        wakeups: WakeupQueue,
    ) -> Self {
        let cached_tile = base.tiling.empty_tile();
        Self {
            base,
            input,
            cached_tile,
            dirty,
            upstream_drained: false,
            gate_probed: false,
            drain_probed: false,
            consuming: false,
            consumer,
            wakeups,
        }
    }

    /// A memo over `input` that nothing subscribed, for a test that builds a chain by hand.
    #[cfg(test)]
    pub(crate) fn over(input: Box<dyn TileProducer>, tiling: &Tiling) -> Self {
        Self::new(
            ProducerBase::unowned(Self::alloc_id(), tiling),
            input,
            DirtyRegion::new(),
            shared_consumer(Box::new(|| {})).0,
            WakeupQueue::default(),
        )
    }

    /// The cache cut to `projection`: it holds whatever was read, which can be more than the
    /// pull asks for.
    fn answer(&self, projection: &Projection) -> Tile {
        let mut tile = self.cached_tile.clone();
        tile.restrict_to(projection, self.tiling());
        tile
    }
}

impl MemoProducer {
    /// Pull the input at `projection_guard`, merge the answer into the cache, and release the
    /// input at what the answer states. With `wake_on_new_data`, data the cache lacked wakes the
    /// memo's consumer: a pull passes it for a clean region, where no notification announced the
    /// data, and a consume never does.
    fn read_input(
        &mut self,
        projection_guard: TileGuard,
        projection: &Projection,
        wake_on_new_data: bool,
    ) {
        self.gate_probed = false;
        self.dirty.remove(projection);
        let mut input = self.input.get(projection_guard);
        trace!("{} received {input:?}", self.name());
        let upstream_obsolete = input.to_guard();
        input.compact();
        // The release must cover the plain values merged into the cache; see
        // `src/interpreter/design-operators.md`, "The release contract".
        // Open-group keys and join-shaped values may remain; the check excludes plain values.
        #[cfg(debug_assertions)]
        {
            let mut unreleased = input.clone();
            unreleased.remove_guarded(upstream_obsolete.clone());
            unreleased.compact();
            debug_assert!(
                !unreleased.holds_a_plain_value(),
                "{} merged values it cannot release: {unreleased:?} is left after releasing \
                 {upstream_obsolete:?} from {input:?}",
                self.name(),
            );
        }
        trace!("{} releasing {upstream_obsolete:?}", self.name());
        // A pull of an input already drained is the probe.
        self.drain_probed = self.upstream_drained;
        // Latch: once the input has handed over everything, a later pull answering
        // empty (as a conforming input does for a region it released) must not
        // read as "not drained after all".
        self.upstream_drained |= upstream_obsolete.is_universal();
        self.input.release(upstream_obsolete);
        trace!(
            "{} merging {input:?} into {:?}",
            self.name(),
            self.cached_tile
        );
        let before = wake_on_new_data.then(|| self.cached_tile.clone());
        self.cached_tile.merge(input);
        close_over_positions(&mut self.cached_tile, &self.base.tiling);
        if before.is_some_and(|before| self.cached_tile != before) {
            self.wakeups.request(self.consumer.shared().clone());
        }
    }
}

/// State `tile` complete where it states every key of its outermost collection, a finite range
/// of positions (`Extent::UIntRange`), without stating `True`.
///
/// A pull at some keys states completeness of those keys alone, so a cache merging the answers
/// to pulls at every key states each of them and not the whole. A reader holding the collection
/// beneath a level of its own states that level complete only where the collection states
/// `True`, so the cache states it once it can.
fn close_over_positions(tile: &mut Tile, tiling: &Tiling) {
    if let (
        Some(Extent::UIntRange(positions)),
        Tile::DataFunction {
            domain_predicate, ..
        },
    ) = (tiling.domain_extent(), tile)
        && !domain_predicate.is_true()
        && domain_predicate.covers_positions(&positions)
    {
        *domain_predicate = Predicate::True;
    }
}

impl Breaker for MemoProducer {
    fn enter_consuming_mode(&mut self) {
        self.consuming = true;
    }

    /// Reads the input at `guard` whether or not the cache holds the region, since the caller asks
    /// for the pipeline to run. It wakes no consumer: a consuming memo's only reader is the
    /// pipeline the dispatcher pushes to, and what the consume merged reaches it through the
    /// packages pushed after the consume.
    fn consume_impl(&mut self, _: InputId, guard: TileGuard) {
        debug_assert!(
            guard.check_from(self.input.tiling()),
            "{} consumes a guard of its input's tiling: {guard:?}",
            self.name()
        );
        debug_assert!(
            self.consuming,
            "{} consumes once a dispatched run has put it in consuming mode",
            self.name()
        );
        let projection = guard.projection_for(self);
        if projection == Projection::Nothing || self.upstream_drained {
            return;
        }

        self.read_input(guard, &projection, false);
        // What the input states complete of the consumed region holds nothing the cache did not
        // take, so the memo releases all of it, keys it holds none of included. Its release of
        // what it merged names only the keys held beneath an open row, so a complete key it
        // holds none of is released here or not at all.
        if let Projection::Keys { level, keys } = &projection {
            let complete = self.cached_tile.completion_at(*level).intersect(keys);
            if !complete.is_false() {
                let read = Projection::keys_at(*level, complete).guard(self.input.tiling());
                self.input.release(read);
            }
        }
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
    /// keys released whole are added (`keys_released_whole`). `final_guard` takes the released
    /// region out again.
    fn complete(&self) -> TileGuard {
        let stated = self.cached_tile.to_guard();
        let released = self.obsolete_guard();
        if released.is_empty() {
            return stated;
        }
        let released = match names_collection_keys(released) {
            true => match keys_released_whole(released) {
                Some(keys) => keys,
                None => return stated,
            },
            false => released.clone(),
        };
        stated.union(&released)
    }

    /// Cut at the cached keys.
    fn morsels(&self, guard: &TileGuard, rows: usize) -> Vec<TileGuard> {
        let keys = self.cached_tile.live_keys().into_iter().flatten();
        cut_at_keys(guard, keys.map(|(_, key)| key), rows, self.tiling())
    }

    fn offer_impl(&mut self, guard: TileGuard) -> Tile {
        let projection = guard.projection_for(self);

        self.answer(&projection)
    }
}

impl TileProducer for MemoProducer {
    fn state_info(&self) -> ProducerStateInfo {
        ProducerStateInfo::holding(self.cached_tile.cell_count())
    }

    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    fn visit_input_producers_mut(&mut self, visit: &mut dyn FnMut(&str, &mut dyn TileProducer)) {
        visit("input", &mut *self.input);
    }

    /// The memo reads every region of its input again, as after its input notifies `Everything`.
    fn read_again(&mut self, _input: &str) {
        self.dirty.record(&Projection::Everything);
    }

    fn as_breaking_mut(&mut self) -> Option<&mut dyn BreakingProducer> {
        Some(self)
    }

    fn restates(&self) -> Restates {
        Restates::Every
    }

    fn answers_from_state(&self) -> bool {
        self.consuming
    }

    fn get_impl(&mut self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        if self.consuming {
            return self.offer_impl(projection_guard);
        }
        // A drained input has released everything, so until it notifies, a pull of it can only
        // return what was released, which a conforming input answers empty, merging to nothing.
        // A drained input notifies again where a loop's round has it read again (`read_again`),
        // and then the region it notified is read in every build. Otherwise a release build
        // answers from the cache.
        //
        // A debug build probes instead, once after the input drains. A `Memo` sits above most
        // scalar producers, so never pulling a drained input would shield every one of them
        // from the release-contract assertion in `TileProducer::get`; the probe makes an input
        // that answers with released data trip that assertion at the input, where the defect
        // is, instead of corrupting the cache here. Probing on every pull adds nothing, since
        // until the input notifies a second probe asks what the first answered, and it re-reads
        // a subgraph once per path to it, which grows with the nesting of the fan-outs over it.
        //
        // `cfg!` rather than `#[cfg]` so both configurations stay compiled.

        // The cache may not hold this region: it was never read, or the input has notified
        // since.
        let must_read = self.dirty.intersects(&projection);
        if self.upstream_drained && !must_read && (!cfg!(debug_assertions) || self.drain_probed) {
            return self.answer(&projection);
        }
        // The cache is cumulative, so over a region outside `dirty` it is already the answer,
        // empty or not, and pulling walks the subtree below to merge nothing. `dirty` starts as
        // everything, so the first pull of a region reads: a demand read taken outside the
        // delivery loop, a store's init op reading a seed or a completion read, arrives before
        // anything has notified. Every later change to the input notifies (the notification
        // contract), so an empty cache over a region the input has not notified since is the
        // input's answer. Under a fan-out the cache is what keeps each branch's pull from
        // re-reading the shared input, which on a first lap is mostly empty. A drained input is
        // left to the rule above rather than gated here, which is what keeps that rule's debug
        // probe: gating a drained input would shield it in every build.
        if !must_read && !self.upstream_drained {
            // The gate trusts the notification contract, so a debug build checks it, once
            // per read: an input that changed without notifying answers something new.
            if cfg!(debug_assertions) && !self.gate_probed && self.wakeups.is_empty() {
                self.gate_probed = true;
                let mut probe = self.input.get(projection_guard);
                probe.compact();
                let mut merged = self.cached_tile.clone();
                merged.merge(probe.clone());
                // A notification that landed during the probe, from another thread writing rows
                // before notifying, announces the change in its region: the memo has not read it
                // yet, so rows there are not news the contract missed. Outside that region the
                // probe answers what the cache holds.
                let unannounced = Projection::Everything.minus(&self.dirty.region());
                let mut cached = self.cached_tile.clone();
                cached.restrict_to(&unannounced, self.tiling());
                merged.restrict_to(&unannounced, self.tiling());
                debug_assert!(
                    holds_the_same(&merged, &cached),
                    "{}'s input {} changed without notifying: {probe:?} is new to {:?} outside \
                     the dirty {:?}",
                    self.name(),
                    self.input.name(),
                    self.cached_tile,
                    self.dirty.region(),
                );
            }
            return self.answer(&projection);
        }
        self.read_input(projection_guard, &projection, !must_read);
        self.answer(&projection)
    }

    fn release_impl(&mut self, obsolete_guard: TileGuard) {
        // Remove any released data from the cached tile since the consumer
        // is no longer interested.
        self.cached_tile.remove_guarded(obsolete_guard.clone());
        // Compact so that logically-deleted entries are physically gone.
        self.cached_tile.compact();
        // Also release upstream to handle the case where the consumer releases
        // data that was never produced.
        self.input.release(obsolete_guard.clone());
        trace!("{} now has cached {:?}", self.name(), self.cached_tile);
    }
}

/// Whether `a` and `b` hold the same cells and state the same completeness at every level,
/// whatever each statement is spelled as.
fn holds_the_same(a: &Tile, b: &Tile) -> bool {
    let statements = |tile: &Tile| {
        let mut levels = Vec::new();
        tile.clone().map_level_predicates(&mut |_, pred| {
            levels.push(pred.clone());
            pred.clone()
        });
        levels
    };
    let (ours, theirs) = (statements(a), statements(b));
    a.cell_count() == b.cell_count()
        && ours.len() == theirs.len()
        && ours
            .iter()
            .zip(&theirs)
            .all(|(x, y)| x.subsumes(y) && y.subsumes(x))
}

#[cfg(test)]
mod nested_projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        ProjectionSpy, ProjectionSpyOp, assert_conforms_beneath, paths_guard, two_levels_of_ints,
    };
    use crate::interpreter::{Predicate, Value};

    fn spy() -> Box<dyn TileOperator> {
        let (tile, tiling) = two_levels_of_ints();
        Box::new(ProjectionSpyOp::new(tile, tiling).0)
    }

    #[test]
    fn a_memo_answers_a_projection_of_paths() {
        assert_conforms_beneath(|| Box::new(Memo::new(spy())));
    }

    fn path(k: u64, j: u64) -> TileGuard {
        paths_guard(Predicate::qualified(
            Predicate::point(Value::UInt(k)),
            Predicate::point(Value::UInt(j)),
        ))
    }

    /// A memo pulled at one path reads its input there, answers a second path from a second
    /// read, and a pull of everything after them is the input's whole answer: what it read at
    /// the paths merges into the cache with what it reads after.
    #[test]
    fn a_memo_reads_each_path_it_is_pulled_at_and_caches_them() {
        let (tile, tiling) = two_levels_of_ints();
        let (input, pulled, _) = ProjectionSpyOp::new(tile.clone(), tiling.clone());
        let mut memo = Memo::new(Box::new(input));
        let mut producer = memo.subscribe(
            tiling.universal_guard(),
            Box::new(|| {}),
            &mut Scheduler::new(),
        );
        for (k, j) in [(0, 1), (1, 0)] {
            let mut expected = tile.clone();
            expected.restrict_to(&Projection::of(&path(k, j)).unwrap(), &tiling);
            assert_eq!(producer.get(path(k, j)), expected);
        }
        assert_eq!(pulled.borrow()[..2], [path(0, 1), path(1, 0)]);
        let cells = |tile: &Tile| {
            let mut live = tile.clone();
            live.compact();
            let paths = live.paths_at(CurryLevel::new(1));
            let Tile::Scalar(ColumnValue::Ints(values)) = live.values_at(CurryLevel::new(2)) else {
                panic!("ints beneath two levels: {live:?}")
            };
            let mut cells: Vec<(Vec<Value>, i64)> =
                paths.into_iter().zip(values.iter().copied()).collect();
            cells.sort_by(|a, b| a.0.partial_cmp(&b.0).expect("positions are ordered"));
            cells
        };
        let whole = producer.get(tiling.universal_guard());
        assert_eq!(
            cells(&whole),
            cells(&tile),
            "a merge appends the paths it adds"
        );
        assert!(whole.is_terminal());
    }

    /// A memo consumed at the paths of two rows releases what its input states complete of
    /// them, a path it holds none of included: all of a row the input calls complete, and of a
    /// row complete in part only the paths the input calls complete.
    #[test]
    fn a_memo_consumed_at_paths_releases_what_its_input_states_complete() {
        use crate::interpreter::{BaseType, Extent};
        use bit_set::BitSet;
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::data_function(
                Extent::uint_range(3),
                Tiling::Scalar(Extent::Base(BaseType::Int)),
            ),
        );
        // Each row holds its positions 0 and 1. Row 0 is complete, its position 2 included,
        // and of row 1 the positions 0 and 1 are.
        let tile = Tile::data_function(
            ColumnValue::UInts(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 2],
                ColumnValue::UInts(vec![0, 1, 0, 1]),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![0, 1, 10, 11]))),
                Predicate::qualified(point(1), point(0).union(&point(1))),
                BitSet::new(),
            )),
            point(0),
            BitSet::new(),
        );
        let (input, _, released) = ProjectionSpy::new(tile, tiling.clone());
        let mut memo = MemoProducer::over(Box::new(input), &tiling);

        let every = point(0).union(&point(1)).union(&point(2));
        memo.enter_consuming_mode();
        memo.consume_impl(
            InputId::ONLY,
            paths_guard(Predicate::qualified(
                point(0).union(&point(1)),
                every.clone(),
            )),
        );
        let expected = Predicate::qualified(point(0), every)
            .union(&Predicate::qualified(point(1), point(0).union(&point(1))));
        let releases = released.borrow();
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
            let mut slot = fan.slot();
            let guard = slot.tiling().universal_guard();
            let producer = slot.subscribe(guard, Box::new(|| {}), &mut Default::default());
            producer.input_level("input", level)
        };
        assert_eq!(declared(FanOut::new_cyclic(spy())), None);
        assert_eq!(declared(FanOut::new(spy())), Some(level));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::{Cell, RefCell};
    use std::collections::VecDeque;
    use std::rc::Rc;

    use bit_set::BitSet;

    use crate::interpreter::tile_operators::test_helpers::QuietSpy;
    use crate::interpreter::tile_operators::{Constant, Scheduler};
    use crate::interpreter::{BaseType, ColumnValue, Extent, Value};

    /// Reopening a fan-out drops the slots whose subscribers are gone and tells
    /// each survivor its new number, so the parallel slot vectors are bounded by
    /// the live subscriptions rather than by every subscription ever made.
    ///
    /// The renumbering is the whole point: a producer addresses its release guard
    /// by index, so a compaction that moved guards without telling the producers
    /// would hand one subscriber another's guard. This drops the *first* of two
    /// subscribers for that reason — the survivor has to move from slot 1 to slot
    /// 0 and keep the guard it released.
    #[test]
    fn reopening_a_fan_out_drops_dead_slots_and_renumbers_the_rest() {
        let extent = Extent::Base(BaseType::Int);
        let fan = FanOut::new(Box::new(Constant::new(Value::Int(1), extent.clone())));
        let mut sched = Scheduler::new();
        let tiling = Tiling::Scalar(extent);

        let first = fan
            .slot()
            .subscribe(tiling.empty_guard(), Box::new(|| {}), &mut sched);
        let mut second = fan
            .slot()
            .subscribe(tiling.empty_guard(), Box::new(|| {}), &mut sched);
        assert_eq!(fan.shared.borrow().subscribers.len(), 2);

        // Distinguish the survivor's guard from the empty one the dead slot holds.
        let mine = TileGuard::Scalar(Predicate::True);
        second.release(mine.clone());
        drop(first);

        fan.reopen();

        let shared = fan.shared.borrow();
        assert_eq!(shared.subscribers.len(), 1, "the dead slot is gone");
        assert_eq!(shared.consumers.len(), 1, "consumers stay parallel");
        assert_eq!(shared.release_guards.len(), 1, "guards stay parallel");
        drop(shared);
        assert_eq!(
            fan.shared.borrow().release_guards[0],
            mine,
            "the survivor's guard moved with it, and it reads its new slot"
        );
    }

    /// The positions of a stream: `UInt` keys over `Int` values.
    fn positions() -> Tiling {
        Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        )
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
        FanOut::new(Box::new(input))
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
        sched: &mut Scheduler,
    ) -> Box<dyn TileProducer> {
        HELD.with(|version| read_in(fan, reader, predecessor, version, sched))
    }

    /// [`read_by`] in `version`.
    fn read_in(
        fan: &FanOut,
        reader: SlotReader,
        predecessor: Option<SlotReader>,
        version: &Version,
        sched: &mut Scheduler,
    ) -> Box<dyn TileProducer> {
        fan.slot_read_by(reader, predecessor, version).subscribe(
            positions().empty_guard(),
            Box::new(|| {}),
            sched,
        )
    }

    /// A reader a reload rebuilds starts at the release of the reader it replaces, read off
    /// that reader's slot, and not at the intersection a lagging sibling holds back.
    #[test]
    fn a_rebuilt_reader_starts_at_its_predecessors_release_not_a_lagging_siblings() {
        let fan = keyed_fan();
        let mut sched = Scheduler::new();
        let (fast, lagging) = (a_reader(), a_reader());
        let mut fast_read = read_by(&fan, fast, None, &mut sched);
        let mut lagging_read = read_by(&fan, lagging, None, &mut sched);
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
            fan.shared.borrow().released,
            released_through(4),
            "the intersection only reclaims, and the lagging sibling holds it back"
        );
    }

    /// Two readers a reload rebuilds each start at their own predecessor's release: one that
    /// finished through 9 does not restart at 4 because the other stopped there.
    #[test]
    fn two_rebuilt_readers_each_start_at_their_own_predecessors_release() {
        let fan = keyed_fan();
        let mut sched = Scheduler::new();
        let (fast, slow) = (a_reader(), a_reader());
        let mut fast_read = read_by(&fan, fast, None, &mut sched);
        let mut slow_read = read_by(&fan, slow, None, &mut sched);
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
        let mut sched = Scheduler::new();
        let first = a_reader();
        let mut read = read_by(&fan, first, None, &mut sched);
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
        let mut sched = Scheduler::new();
        let mut read = read_by(&fan, a_reader(), None, &mut sched);
        read.release(released_through(3));
        drop(read);
        fan.reopen();
        fan.settle_handover();

        let new = a_reader();
        let _read = read_by(&fan, new, Some(a_reader()), &mut sched);
        assert_eq!(fan.released_by(new), Some(released_through(3)));
    }

    /// The slots a handover retires hold the reclamation intersection back until it settles,
    /// so a live sibling's release in between reclaims nothing the replacement still reads.
    #[test]
    fn retired_slots_hold_reclamation_back_until_the_handover_settles() {
        let fan = keyed_fan();
        let mut sched = Scheduler::new();
        let mut retiring = read_by(&fan, a_reader(), None, &mut sched);
        let mut live = read_by(&fan, a_reader(), None, &mut sched);
        retiring.release(released_through(4));
        drop(retiring);
        fan.reopen();

        live.release(released_through(9));
        assert_eq!(fan.shared.borrow().released, released_through(4));
        fan.settle_handover();
        live.release(released_through(10));
        assert_eq!(fan.shared.borrow().released, released_through(10));
    }

    /// A slot that dies after the handover begins holds the reclamation intersection back until
    /// the handover settles. A slot under an operator the new version declined dies so, when the
    /// offer is released. A replacement that subscribes first releases past it, and a later
    /// replacement still starts at its predecessor's release. Once the handover settles, the dead
    /// slots stop counting.
    #[test]
    fn a_slot_that_dies_during_the_handover_holds_reclamation_back_until_it_settles() {
        let fan = keyed_fan();
        let mut sched = Scheduler::new();
        let (ahead, behind) = (a_reader(), a_reader());
        let mut ahead_read = read_by(&fan, ahead, None, &mut sched);
        let mut behind_read = read_by(&fan, behind, None, &mut sched);
        ahead_read.release(released_through(9));
        behind_read.release(released_through(4));
        fan.reopen();
        drop(ahead_read);
        drop(behind_read);

        let mut ahead_again = read_by(&fan, a_reader(), Some(ahead), &mut sched);
        ahead_again.release(released_through(10));
        assert_eq!(fan.shared.borrow().released, released_through(4));
        let behind_again = a_reader();
        let mut behind_read_again = read_by(&fan, behind_again, Some(behind), &mut sched);
        assert_eq!(fan.released_by(behind_again), Some(released_through(4)));
        fan.settle_handover();
        behind_read_again.release(released_through(10));
        assert_eq!(fan.shared.borrow().released, released_through(10));
    }

    /// A slot's position rises on a release that is a prefix, accumulated or as given, and on
    /// no other: a point above the start, a release with a hole above the prefix and the
    /// universal release leave it where it is.
    #[test]
    fn a_slots_position_rises_only_on_a_prefix() {
        let fan = keyed_fan();
        let mut sched = Scheduler::new();
        let reader = a_reader();
        let mut read = read_by(&fan, reader, None, &mut sched);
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
            "the universal release names no position, so the last one stands"
        );
    }

    /// A slot answers to the readers its reader is renamed to, as a version that keeps a
    /// reader inside a kept region names it by its own nodes.
    #[test]
    fn a_slot_answers_to_the_nodes_its_reader_is_renamed_to() {
        let fan = keyed_fan();
        let mut sched = Scheduler::new();
        let reader = a_reader();
        let mut read = read_by(&fan, reader, None, &mut sched);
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
        let mut sched = Scheduler::new();
        let (v1, v2, v3) = (Version::default(), Version::default(), Version::default());
        let first = a_reader();
        let mut read = read_in(&fan, first, None, &v1, &mut sched);
        read.release(released_through(2));
        let (second, third) = (NodeId::fresh(), NodeId::fresh());
        fan.alias_readers(&HashMap::from([(first.node, second)]), &v2);
        fan.alias_readers(&HashMap::from([(second, third)]), &v3);
        let names = |fan: &FanOut| -> Vec<NodeId> {
            fan.shared.borrow().readers[0]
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
        let mut sched = Scheduler::new();
        let early = a_reader();
        let mut early_read = read_by(&fan, early, None, &mut sched);
        let mut live = read_by(&fan, a_reader(), None, &mut sched);
        early_read.release(released_through(2));
        drop(early_read);
        live.release(released_through(9));
        assert_eq!(fan.shared.borrow().released, released_through(9));
        fan.reopen();

        live.release(released_through(10));
        assert_eq!(fan.shared.borrow().released, released_through(9));
        let successor = a_reader();
        let _read = read_by(&fan, successor, Some(early), &mut sched);
        assert_eq!(fan.released_by(successor), Some(released_through(9)));
    }

    /// One live slot of a fan-out serves each reader: a second would leave a successor two
    /// releases to start from.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "one live slot of a fan-out serves each reader")]
    fn a_reader_with_two_live_slots_on_one_fan_out_is_refused() {
        let fan = keyed_fan();
        let mut sched = Scheduler::new();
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
        let fan = FanOut::new(Box::new(Constant::new(Value::Int(1), extent.clone())));
        let mut sched = Scheduler::new();
        let tiling = Tiling::Scalar(extent);

        let mut first = fan
            .slot()
            .subscribe(tiling.empty_guard(), Box::new(|| {}), &mut sched);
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
        let late = fan
            .slot()
            .subscribe(tiling.empty_guard(), Box::new(|| {}), &mut sched);
        assert_eq!(
            fan.shared.borrow().release_guards[0],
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
        tiles: Rc<RefCell<VecDeque<Tile>>>,
        pulls: Rc<Cell<usize>>,
        notifier: Notifier,
    }

    struct ScriptedProducer {
        base: ProducerBase,
        tiles: Rc<RefCell<VecDeque<Tile>>>,
        pulls: Rc<Cell<usize>>,
        standing: Rc<Cell<bool>>,
        /// What the last tile called complete, which a pull with nothing new still states.
        complete: Option<Predicate>,
    }

    impl Scripted {
        /// The operator, the pull counter, and a handle that fires the consumer the
        /// memo installs on it.
        fn new(tiles: Vec<Tile>, tiling: &Tiling) -> (Self, Rc<Cell<usize>>, Notifier) {
            let pulls = Rc::new(Cell::new(0usize));
            let notifier = Notifier {
                consumer: Rc::new(RefCell::new(None)),
                standing: Rc::new(Cell::new(true)),
            };
            (
                Self {
                    base: OperatorBase::new(tiling.clone()),
                    tiles: Rc::new(RefCell::new(tiles.into())),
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
        consumer: Rc<RefCell<Option<Box<dyn Consumer>>>>,
        standing: Rc<Cell<bool>>,
    }

    /// Bring the input's next tile, and notify.
    fn notify(notifier: &Notifier) {
        notifier.standing.set(true);
        notifier
            .consumer
            .borrow_mut()
            .as_mut()
            .expect("the memo installed a consumer on its input")
            .notify(&Projection::Everything);
    }

    impl TileOperator for Scripted {
        impl_operator_base!();

        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}

        fn subscribe(
            &mut self,
            _intent_guard: TileGuard,
            consumer: Box<dyn Consumer>,
            _scheduler: &mut Scheduler,
        ) -> Box<dyn TileProducer> {
            *self.notifier.consumer.borrow_mut() = Some(consumer);
            Box::new(ScriptedProducer {
                base: ProducerBase::unowned(ScriptedProducer::alloc_id(), self.tiling()),
                tiles: self.tiles.clone(),
                pulls: self.pulls.clone(),
                standing: self.notifier.standing.clone(),
                complete: None,
            })
        }
    }

    impl TileProducer for ScriptedProducer {
        impl_producer_base!();

        fn add_inspect_children(&self, node: InspectNode, _opts: &VizOptions) -> InspectNode {
            node
        }

        fn get_impl(&mut self, _projection_guard: TileGuard) -> Tile {
            self.pulls.set(self.pulls.get() + 1);
            let next = match self.standing.replace(false) {
                true => self.tiles.borrow_mut().pop_front(),
                false => None,
            };
            match (next, &self.complete) {
                (Some(tile), _) => {
                    if let Tile::DataFunction {
                        domain_predicate, ..
                    } = &tile
                    {
                        self.complete = Some(domain_predicate.clone());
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
                    Tile::grouped(row_starts, domain, codomain, complete.clone(), deleted)
                }
                (None, None) => self.tiling().empty_tile(),
            }
        }

        fn release_impl(&mut self, _obsolete_guard: TileGuard) {}
    }

    /// The pulls a debug build adds to a gated memo's first gated pull, to check its input
    /// changed only by notifying.
    fn probe() -> usize {
        usize::from(cfg!(debug_assertions))
    }

    /// A tiling whose tiles can be **incomplete**, so a memo over one never reaches
    /// `upstream_drained` and the gate is what the test observes.
    fn partial_tiling() -> Tiling {
        Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        )
    }

    /// One row at `key`, under a domain predicate that claims only the prefix up to
    /// it — so the tile is not the whole function and the input is not drained.
    fn one_row(key: u64, value: i64) -> Tile {
        Tile::data_function(
            ColumnValue::UInts(vec![key]),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![value]))),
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
        let fan = FanOut::new(Box::new(input));
        let mut sched = Scheduler::new();
        let counts: Vec<Rc<Cell<u32>>> = (0..2).map(|_| Rc::new(Cell::new(0))).collect();
        let mut producers: Vec<Box<dyn TileProducer>> = counts
            .iter()
            .map(|count| {
                let count = count.clone();
                fan.slot().subscribe(
                    tiling.universal_guard(),
                    Box::new(move || count.set(count.get() + 1)),
                    &mut sched,
                )
            })
            .collect();
        notify(&notifier);
        notify(&notifier);
        let seen = || counts.iter().map(|c| c.get()).collect::<Vec<_>>();
        assert_eq!(
            seen(),
            [1, 1],
            "the second notification reached the branches unpulled"
        );
        producers[0].get(tiling.universal_guard());
        notify(&notifier);
        assert_eq!(
            seen(),
            [2, 2],
            "a branch's pull did not let the next notification through"
        );
    }

    /// A sink under a diamond, one memoized input fanned out to both fields of a record, is
    /// pulled once per scheduler call: the change reaches the record along both branches, and the
    /// record's gate passes one notification, which schedules the sink's one pull.
    #[test]
    fn a_sink_under_a_diamond_is_pulled_once_per_scheduler_call() {
        use crate::interpreter::DataSink;
        use crate::interpreter::sinks::{DoneNotifier, SinkConsumer};
        use crate::interpreter::tile_operators::MakeRecord;
        use std::sync::{Arc, Mutex};

        /// How many tiles the sink was handed.
        #[derive(Default)]
        struct Counting(Mutex<usize>);
        impl DataSink for Counting {
            fn process(&self, _tile: &Tile) {
                *self.0.lock().unwrap() += 1;
            }
        }

        let tiling = partial_tiling();
        let (input, _pulls, notifier) = Scripted::new(vec![one_row(0, 7), one_row(1, 8)], &tiling);
        let fan = FanOut::new(Box::new(Memo::new(Box::new(input))));
        let mut record = MakeRecord::new(vec![fan.slot(), fan.slot()]);
        let mut sched = Scheduler::new();
        let sink = Arc::new(Counting::default());
        let (done, _finished) = DoneNotifier::create(1);
        let (consumer, slot) = SinkConsumer::new(
            sink.clone(),
            done.into_iter().next().expect("one notifier"),
            sched.sink_pull_queue(),
        );
        let universal = record.tiling().universal_guard();
        let producer = record.subscribe(universal, Box::new(consumer), &mut sched);
        *slot.borrow_mut() = Some(producer);
        let processed = || *sink.0.lock().unwrap();

        for call in 1..=2 {
            notify(&notifier);
            sched.check_for_notifications();
            assert_eq!(
                processed(),
                call,
                "the sink was pulled {} times",
                processed()
            );
        }
    }

    /// A memo shared by two branches of a fan-out reads its input once per notification: the
    /// second branch's pull, and every pull after until the input notifies, is answered
    /// from the cache, empty or not.
    #[test]
    fn a_memo_under_a_fan_out_reads_its_input_once_per_notification() {
        let tiling = partial_tiling();
        let (input, pulls, notifier) =
            Scripted::new(vec![tiling.empty_tile(), one_row(0, 7)], &tiling);
        let fan = FanOut::new(Box::new(Memo::new(Box::new(input))));
        let mut sched = Scheduler::new();
        let mut branches: Vec<Box<dyn TileProducer>> = (0..2)
            .map(|_| {
                fan.slot()
                    .subscribe(tiling.universal_guard(), Box::new(|| {}), &mut sched)
            })
            .collect();
        let pull_both = |branches: &mut Vec<Box<dyn TileProducer>>| {
            for branch in branches.iter_mut() {
                branch.get(tiling.universal_guard());
            }
        };

        pull_both(&mut branches);
        pull_both(&mut branches);
        assert_eq!(
            pulls.get(),
            1 + probe(),
            "the empty cache answers both branches, twice over, from one read"
        );
        notify(&notifier);
        pull_both(&mut branches);
        assert_eq!(
            pulls.get(),
            2 + 2 * probe(),
            "a notification allows one more read, and a debug build one more probe"
        );
    }

    /// A memo whose input has said nothing since its last pull answers from the
    /// cache without reading the input; a notification re-enables the read.
    ///
    /// This is the gate `MemoProducer::get_impl` applies, and it is what makes a
    /// pull cost the graph's traffic rather than its size.
    #[test]
    fn a_memo_reads_its_input_only_after_its_input_notifies() {
        let tiling = partial_tiling();
        let (input, pulls, notifier) = Scripted::new(vec![one_row(0, 7)], &tiling);
        let mut memo = Memo::new(Box::new(input));
        let mut sched = Scheduler::new();
        let mut producer = memo.subscribe(tiling.universal_guard(), Box::new(|| {}), &mut sched);

        let first = producer.get(tiling.universal_guard());
        assert_eq!(pulls.get(), 1, "the first pull reads its input");
        assert!(!first.is_empty(), "the first pull fills the cache");

        let gated = producer.get(tiling.universal_guard());
        assert_eq!(
            gated, first,
            "a gated pull answers the tile it just answered"
        );
        assert_eq!(
            pulls.get(),
            1 + probe(),
            "nothing notified, so the input is not read, but by a debug build's probe"
        );

        notify(&notifier);
        let after = producer.get(tiling.universal_guard());
        assert_eq!(after, first, "the input had nothing new to add");
        assert_eq!(
            pulls.get(),
            2 + probe(),
            "a notification re-enables the read"
        );
    }

    /// A debug build probes a drained input once, then answers from the cache until the input
    /// notifies. A notification has either build read the input again: a drained input inside a
    /// loop's cycle notifies where a round has it read again, which delivers that round's data.
    #[test]
    fn a_drained_memo_reads_its_input_again_after_a_notification() {
        let tiling = Tiling::Scalar(Extent::Base(BaseType::Int));
        let complete = Tile::Scalar(ColumnValue::Ints(vec![7]));
        let (input, pulls, notifier) = Scripted::new(vec![complete.clone()], &tiling);
        let mut memo = Memo::new(Box::new(input));
        let mut sched = Scheduler::new();
        let mut producer = memo.subscribe(tiling.universal_guard(), Box::new(|| {}), &mut sched);
        let probe = usize::from(cfg!(debug_assertions));

        assert_eq!(producer.get(tiling.universal_guard()), complete);
        assert_eq!(
            pulls.get(),
            1,
            "the first pull reads the input, which drains"
        );
        assert_eq!(producer.get(tiling.universal_guard()), complete);
        assert_eq!(
            pulls.get(),
            1 + probe,
            "a debug build probes the drained input once"
        );
        assert_eq!(producer.get(tiling.universal_guard()), complete);
        assert_eq!(
            pulls.get(),
            1 + probe,
            "nothing notified, so the probe is not repeated"
        );
        notify(&notifier);
        assert_eq!(producer.get(tiling.universal_guard()), complete);
        assert_eq!(
            pulls.get(),
            2 + probe,
            "a notification has either build read the input again"
        );
    }

    /// An **empty** cache is gated like any other once the input has been read: the first
    /// pull reads, because the flag starts set, and from then on the input's next change
    /// notifies. The input here yields nothing on the first pull and the row on the second.
    #[test]
    fn a_memo_with_an_empty_cache_reads_its_input_after_a_notification() {
        let tiling = partial_tiling();
        let (input, pulls, notifier) =
            Scripted::new(vec![tiling.empty_tile(), one_row(0, 7)], &tiling);
        let mut memo = Memo::new(Box::new(input));
        let mut sched = Scheduler::new();
        let mut producer = memo.subscribe(tiling.universal_guard(), Box::new(|| {}), &mut sched);

        assert!(
            producer.get(tiling.universal_guard()).is_empty(),
            "the input had nothing yet"
        );
        assert_eq!(pulls.get(), 1, "the first pull reads its input");

        assert!(
            producer.get(tiling.universal_guard()).is_empty(),
            "nothing notified, so the empty cache is the answer"
        );
        assert_eq!(
            pulls.get(),
            1 + probe(),
            "nothing notified, so the input is not read, but by a debug build's probe"
        );

        notify(&notifier);
        assert!(
            !producer.get(tiling.universal_guard()).is_empty(),
            "the notification re-enables the read, which finds the row"
        );
        assert_eq!(pulls.get(), 2 + probe());
    }

    /// A `Memo` releases its input universally as soon as the input hands over a
    /// complete tile, and from then on the cache is the value: repeated pulls
    /// answer the same single scalar.
    ///
    /// This has to hold in both build configurations, because a debug build probes the
    /// drained input (see [`MemoProducer::get_impl`]); this memo listens to no notification,
    /// so it probes on every pull. The input — honoring the release it was just handed —
    /// answers empty, which merges to nothing. Were the input to answer with the released
    /// value again, `merge` would append it: a `Tile::Scalar`'s positions are
    /// implicit, so it cannot tell "this position again" from "one more position",
    /// and one value would silently become two, then three.
    #[test]
    fn memo_holds_one_value_across_repeated_pulls() {
        let tiling = Tiling::Scalar(Extent::Base(BaseType::Int));
        let (upstream, _released) =
            QuietSpy::new(Tile::Scalar(ColumnValue::Ints(vec![-5])), tiling.clone());
        let mut memo = MemoProducer::new(
            ProducerBase::unowned(MemoProducer::alloc_id(), &tiling),
            Box::new(upstream),
            DirtyRegion::new(),
            shared_consumer(Box::new(|| {})).0,
            WakeupQueue::default(),
        );

        for pull in 1..=3 {
            let tile = memo.get(tiling.universal_guard());
            assert_eq!(
                tile,
                Tile::Scalar(ColumnValue::Ints(vec![-5])),
                "pull {pull}: the cache holds the one drained value, not one copy per pull"
            );
        }
        assert!(
            memo.upstream_drained,
            "the complete tile should have been released universally on the first pull"
        );
    }
}

#[cfg(test)]
mod projection_tests {
    #[test]
    fn a_notification_during_a_memo_read_survives_that_read() {
        struct NotifyingInput {
            base: ProducerBase,
            consumer: Box<dyn Consumer>,
            reads: Rc<Cell<usize>>,
        }

        impl TileProducer for NotifyingInput {
            impl_producer_base!();

            fn get_impl(&mut self, _: TileGuard) -> Tile {
                let reads = self.reads.get() + 1;
                self.reads.set(reads);
                if reads == 1 {
                    self.consumer.notify(&Projection::Everything);
                }
                self.tiling().empty_tile()
            }

            fn release_impl(&mut self, _: TileGuard) {}
        }

        let dirty = DirtyRegion::new();
        let reads = Rc::new(Cell::new(0));
        let input = NotifyingInput {
            base: ProducerBase::unowned(NotifyingInput::alloc_id(), &ints()),
            consumer: dirty.consumer(Box::new(|| {})),
            reads: reads.clone(),
        };
        let mut memo = MemoProducer::new(
            ProducerBase::unowned(MemoProducer::alloc_id(), &ints()),
            Box::new(input),
            dirty,
            shared_consumer(Box::new(|| {})).0,
            WakeupQueue::default(),
        );
        memo.get(ints().universal_guard());
        assert!(memo.dirty.intersects(&Projection::Everything));
        memo.get(ints().universal_guard());
        assert!(!memo.dirty.intersects(&Projection::Everything));
        memo.offer_impl(ints().universal_guard());
        assert_eq!(reads.get(), 2, "the clean third read uses the cache");
    }

    use super::*;
    use crate::interpreter::dispatcher::{Dispatcher, PipelineId};
    use crate::interpreter::tile_operators::Scheduler;
    use crate::interpreter::tile_operators::test_helpers::push_to;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, InputConsumer, NotifyingOp, ProjectionSpy, ProjectionSpyOp, int_entries,
        ints_by_position, keys_between, notify_input,
    };
    use crate::interpreter::{BaseType, Extent};

    const ROWS: u64 = 8;

    fn ints() -> Tiling {
        Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        )
    }

    /// A fan-out over a stream of `0..ROWS`, with two slots subscribed, and the input's logs.
    fn two_slots() -> (Box<dyn TileProducer>, Box<dyn TileProducer>, GuardLog) {
        let values: Vec<i64> = (0..ROWS as i64).collect();
        let (input, pulled, _) = ProjectionSpyOp::new(ints_by_position(&values, true), ints());
        let fan = FanOut::new(Box::new(input));
        let mut sched = Scheduler::new();
        let first = fan
            .slot()
            .subscribe(ints().empty_guard(), Box::new(|| {}), &mut sched);
        let second = fan
            .slot()
            .subscribe(ints().empty_guard(), Box::new(|| {}), &mut sched);
        (first, second, pulled)
    }

    /// `xs ▷ map(c)` fans a stream into two consumers that each read their own morsels. Each
    /// slot's answer is its own morsel, and the shared input is pulled at the region of the slot
    /// that pulls it: a producer states completeness only for the region it returns, so a pull of
    /// one region withdraws nothing it said of another.
    #[test]
    fn slots_read_their_own_morsels_through_one_input() {
        let (mut first, mut second, pulled) = two_slots();

        let one = first.get(keys_between(0, 3));
        assert_eq!(int_entries(&one), vec![(0, 0), (1, 1), (2, 2), (3, 3)]);

        let two = second.get(keys_between(4, 7));
        assert_eq!(int_entries(&two), vec![(4, 4), (5, 5), (6, 6), (7, 7)]);

        let pulled = pulled.borrow();
        assert_eq!(pulled[0], keys_between(0, 3));
        assert_eq!(
            pulled[1],
            keys_between(4, 7),
            "the second pull is the second slot's morsel alone"
        );
    }

    /// A slot pulled at `Nothing` before any other asks pulls nothing upstream, and the input
    /// stays untouched until a slot wants a region.
    #[test]
    fn a_slot_that_asks_for_nothing_pulls_nothing() {
        let (mut first, _second, pulled) = two_slots();
        let tile = first.get(ints().empty_guard());
        assert!(int_entries(&tile).is_empty());
        assert!(pulled.borrow().is_empty());
    }

    /// A slot that asks for everything after another took a morsel gets everything, and the
    /// morsel's slot is still answered at its own region afterwards.
    #[test]
    fn a_later_universal_pull_reads_everything_and_the_first_slot_keeps_its_region() {
        let (mut first, mut second, pulled) = two_slots();
        first.get(keys_between(0, 1));
        let all = second.get(ints().universal_guard());
        assert_eq!(int_entries(&all).len(), ROWS as usize);
        assert_eq!(*pulled.borrow().last().unwrap(), ints().universal_guard());

        let again = first.get(keys_between(0, 1));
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

    /// A walk toward a producer has a memo on a path to it read every region again, as a
    /// notification of `Everything` from it would, and leaves a memo on no path to it as it is.
    #[test]
    fn a_walk_toward_a_producer_has_the_memo_above_it_read_again() {
        let address =
            |producer: &dyn TileProducer| std::ptr::from_ref(producer).cast::<()>() as usize;
        let (mut memo, _, _) = memo_over_stream();
        memo.get(ints().universal_guard());
        let input = address(&*memo.input);
        let is_input = |producer: &dyn TileProducer| (address(producer) == input).then_some(true);
        assert!(read_again_toward(&mut memo, &is_input));
        assert_eq!(*memo.dirty.0.borrow(), Projection::Everything);

        let (mut other, _, _) = memo_over_stream();
        other.get(ints().universal_guard());
        assert!(!read_again_toward(&mut other, &is_input));
        assert!(!other.dirty.intersects(&Projection::Everything));
    }

    /// A walk does not descend beneath a producer its target stops at, as it stops at the
    /// recurrence slot of another loop's store: a memo above it reads nothing again.
    #[test]
    fn a_walk_stops_beneath_a_producer_its_target_stops_at() {
        let address =
            |producer: &dyn TileProducer| std::ptr::from_ref(producer).cast::<()>() as usize;
        let (inner, _, _) = memo_over_stream();
        let mut outer = MemoProducer::over(Box::new(inner), &ints());
        outer.get(ints().universal_guard());
        let inner = address(&*outer.input);
        let stop = |producer: &dyn TileProducer| (address(producer) == inner).then_some(false);
        assert!(!read_again_toward(&mut outer, &stop));
        assert!(!outer.dirty.intersects(&Projection::Everything));
    }

    /// A memo reads its input over the morsel it is asked for and releases only that, so the
    /// input keeps the rest for the next morsel. The answer is the morsel, not the cache.
    #[test]
    fn a_memo_reads_and_releases_one_morsel_at_a_time() {
        let (mut memo, pulled, released) = memo_over_stream();

        let first = memo.get(keys_between(0, 3));
        assert_eq!(int_entries(&first), vec![(0, 0), (1, 1), (2, 2), (3, 3)]);
        assert_eq!(pulled.borrow()[0], keys_between(0, 3));
        assert_eq!(released.borrow()[0], keys_between(0, 3));
        memo.release(keys_between(0, 3));

        let second = memo.get(keys_between(4, 7));
        assert_eq!(int_entries(&second), vec![(4, 4), (5, 5), (6, 6), (7, 7)]);
        assert_eq!(pulled.borrow()[1], keys_between(4, 7));
    }

    /// A region the memo has read is answered from the cache with no pull, even once the
    /// input is silent. A region it has not read pulls the input, and the answer joins the
    /// cache.
    #[test]
    fn a_memo_answers_a_read_region_from_its_cache_and_reads_a_new_one() {
        let (mut memo, pulled, _) = memo_over_stream();
        memo.get(keys_between(0, 3));
        memo.release(keys_between(0, 1));

        let kept = memo.get(keys_between(2, 3));
        assert_eq!(int_entries(&kept), vec![(2, 2), (3, 3)]);
        // A debug build probes a silent input once, at the same region.
        assert!(
            pulled.borrow()[1..]
                .iter()
                .all(|guard| *guard == keys_between(2, 3)),
            "a read region reaches the input only as a probe: {:?}",
            pulled.borrow()
        );

        let wider = memo.get(keys_between(2, 5));
        assert_eq!(
            *pulled.borrow().last().unwrap(),
            keys_between(2, 5),
            "an unread region reaches the input"
        );
        assert_eq!(wider_keys(&wider), vec![2, 3, 4, 5]);
    }

    /// A memo consumed whole answers every pull as a memo in pull mode does, from its cache.
    #[test]
    fn a_consuming_memo_answers_as_a_lazy_one_does() {
        let (mut lazy, _, _) = memo_over_stream();
        let (mut consuming, _, _) = memo_over_stream();
        consuming.enter_consuming_mode();
        consuming.consume_impl(InputId::ONLY, ints().universal_guard());
        assert_eq!(consuming.final_guard(), ints().universal_guard());

        for guard in [
            ints().universal_guard(),
            keys_between(0, 3),
            keys_between(2, 5),
            ints().empty_guard(),
        ] {
            assert_eq!(
                consuming.get(guard.clone()),
                lazy.get(guard.clone()),
                "a pull at {guard:?}"
            );
        }
    }

    /// A memo answers from the state `consume_impl` built once it is consuming, and not before, so
    /// the `get` wrapper holds its pulls in consuming mode to pulling nothing.
    #[test]
    fn a_memo_answers_from_state_once_consuming() {
        let (mut memo, _, _) = memo_over_stream();
        assert!(!memo.answers_from_state());
        memo.enter_consuming_mode();
        assert!(memo.answers_from_state());
    }

    /// `consume_impl` pulls the input at its guard and releases it at what the answer stated, and
    /// nothing after it reaches the input.
    #[test]
    fn a_consuming_memo_pulls_the_input_once_and_releases_it_whole() {
        let (mut memo, pulled, released) = memo_over_stream();
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, ints().universal_guard());
        assert_eq!(*pulled.borrow(), vec![ints().universal_guard()]);
        assert_eq!(*released.borrow(), vec![ints().universal_guard()]);

        for _ in 0..3 {
            memo.get(keys_between(0, 3));
            memo.get(ints().universal_guard());
        }
        assert_eq!(
            pulled.borrow().len(),
            1,
            "a consuming memo's offer pulls nothing, even in a debug build"
        );
    }

    /// A memo consumed at a region answers that region from its cache and pulls nothing for the
    /// rest: the statement of its cache says which region it answers.
    #[test]
    fn a_memo_consumed_in_part_answers_that_part_and_pulls_no_more() {
        let (mut memo, pulled, released) = memo_over_stream();
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, keys_between(0, 3));
        assert_eq!(*pulled.borrow(), vec![keys_between(0, 3)]);
        assert_eq!(*released.borrow(), vec![keys_between(0, 3)]);

        let part = memo.get(keys_between(0, 3));
        assert_eq!(int_entries(&part), vec![(0, 0), (1, 1), (2, 2), (3, 3)]);
        let rest = memo.get(keys_between(4, 7));
        assert!(int_entries(&rest).is_empty(), "the rest is not consumed");
        assert_eq!(pulled.borrow().len(), 1, "and it is not pulled either");
    }

    /// A memo in consuming mode answers a pull before its first consume with nothing and pulls its
    /// input nothing.
    #[test]
    fn a_consuming_memo_pulled_before_its_first_consume_pulls_nothing() {
        let (mut memo, pulled, _) = memo_over_stream();
        memo.enter_consuming_mode();
        let tile = memo.get(ints().universal_guard());
        assert!(tile.is_empty() && !tile.is_terminal(), "{tile:?}");
        assert!(pulled.borrow().is_empty());
    }

    /// A consume of a memo whose input has already drained pulls nothing.
    #[test]
    fn a_memo_whose_input_has_drained_consumes_nothing() {
        let (mut memo, pulled, _) = memo_over_stream();
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, ints().universal_guard());
        let pulls = pulled.borrow().len();
        memo.consume_impl(InputId::ONLY, ints().universal_guard());
        assert_eq!(memo.final_guard(), ints().universal_guard());
        assert_eq!(pulled.borrow().len(), pulls);
    }

    /// `finish` queues no wake. A consume that finds nothing new, on a memo whose input has
    /// drained, queues none either, so the queue is empty throughout.
    #[test]
    fn finish_queues_no_wake() {
        let (mut memo, _, _) = memo_over_stream();
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, ints().universal_guard());
        assert!(memo.wakeups.is_empty(), "a consume queues no wake");
        memo.consume_impl(InputId::ONLY, ints().universal_guard());
        push_to(&mut memo, &[1]);
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], usize::MAX);
        dispatcher.finish_by_hand(PipelineId(0), |pushes| memo.finish(pushes));
        assert!(dispatcher.pop().is_some(), "finish pushed a package");
        assert!(memo.wakeups.is_empty());
    }

    /// The final guard of one memo is the guard the memo that reads it consumes: the whole
    /// tiling less what the first released, which the second pulls and releases at.
    #[test]
    fn a_memo_consumes_the_final_guard_of_the_memo_before_it() {
        let (mut first, _, _) = memo_over_stream();
        let (mut second, pulled, released) = memo_over_stream();
        first.enter_consuming_mode();
        first.consume_impl(InputId::ONLY, ints().universal_guard());
        first.release(keys_between(0, 3));
        let handed = first.final_guard();
        assert_ne!(
            handed,
            ints().universal_guard(),
            "the released keys are not handed on"
        );
        second.enter_consuming_mode();
        second.consume_impl(InputId::ONLY, handed.clone());
        assert_eq!(*pulled.borrow(), vec![handed.clone()]);
        assert_eq!(*released.borrow(), vec![handed]);
        let rest = second.get(ints().universal_guard());
        assert_eq!(int_entries(&rest), vec![(4, 4), (5, 5), (6, 6), (7, 7)]);
    }

    /// A pull at `Nothing` consumes nothing.
    #[test]
    fn consuming_nothing_pulls_nothing() {
        let (mut memo, pulled, _) = memo_over_stream();
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, ints().empty_guard());
        assert!(pulled.borrow().is_empty());
        assert!(int_entries(&memo.get(ints().universal_guard())).is_empty());
    }

    /// A pull at `Nothing` answers empty and touches neither the cache nor the input.
    #[test]
    fn a_memo_asked_for_nothing_reads_nothing() {
        let (mut memo, pulled, _) = memo_over_stream();
        let tile = memo.get(ints().empty_guard());
        assert!(int_entries(&tile).is_empty());
        assert!(pulled.borrow().is_empty());
    }

    /// A `Memo` subscribed over an input whose rows a test writes, with the consumer the input
    /// notifies through and the log of the guards the input was pulled with.
    fn memo_over_growing_input() -> (
        Box<dyn TileProducer>,
        InputConsumer,
        Rc<RefCell<Tile>>,
        GuardLog,
    ) {
        let (input, notifier, rows, pulled) =
            NotifyingOp::scripted(ints_by_position(&[], false), ints());
        let memo = Memo::new(Box::new(input)).subscribe(
            ints().universal_guard(),
            Box::new(|| {}),
            &mut Scheduler::new(),
        );
        (memo, notifier, rows, pulled)
    }

    /// The rows of `keys`, each holding its own key, stated incomplete.
    fn rows_at(keys: std::ops::RangeInclusive<u64>) -> Tile {
        Tile::data_function(
            ColumnValue::from_uints(keys.clone().collect()),
            Box::new(Tile::Scalar(ColumnValue::Ints(
                keys.map(|key| key as i64).collect(),
            ))),
            Predicate::False,
            bit_set::BitSet::new(),
        )
    }

    fn notify_keys(notifier: &InputConsumer, from: u64, to: u64) {
        notify_input(
            notifier,
            &Projection::of(&keys_between(from, to)).expect("a region of keys"),
        );
    }

    /// A notification names the keys it changed, and the memo reads the input again over those
    /// keys only: a region it read before and that stayed silent is answered from the cache.
    #[test]
    fn a_memo_rereads_only_the_keys_its_input_notified() {
        let (mut memo, notifier, rows, _) = memo_over_growing_input();
        memo.get(keys_between(0, 2));
        memo.get(keys_between(3, 5));

        // Rows land at 3..=5 and the input says so; none land at 0..=2.
        *rows.borrow_mut() = rows_at(3..=5);
        notify_keys(&notifier, 3, 5);
        let silent = memo.get(keys_between(0, 2));
        assert!(int_entries(&silent).is_empty(), "{silent:?}");
        let notified = memo.get(keys_between(3, 5));
        assert_eq!(int_entries(&notified), vec![(3, 3), (4, 4), (5, 5)]);
    }

    /// A notification of everything, which a chain that re-keys delivers, makes every region
    /// the memo has read stale.
    #[test]
    fn a_memo_rereads_every_region_when_its_input_notifies_everything() {
        let (mut memo, notifier, rows, _) = memo_over_growing_input();
        memo.get(keys_between(0, 2));
        memo.get(keys_between(3, 5));

        *rows.borrow_mut() = rows_at(0..=5);
        notify_input(&notifier, &Projection::Everything);
        assert_eq!(
            int_entries(&memo.get(keys_between(0, 2))),
            vec![(0, 0), (1, 1), (2, 2)]
        );
        assert_eq!(
            int_entries(&memo.get(keys_between(3, 5))),
            vec![(3, 3), (4, 4), (5, 5)]
        );
    }

    /// A region nothing has read reaches the input, whatever the input has notified: the rows
    /// that were there from the start are read by the first pull of them.
    #[test]
    fn a_memo_reads_a_region_nothing_has_read() {
        let (mut memo, notifier, rows, _) = memo_over_growing_input();
        *rows.borrow_mut() = rows_at(6..=7);
        notify_keys(&notifier, 0, 2);
        assert_eq!(
            int_entries(&memo.get(keys_between(6, 7))),
            vec![(6, 6), (7, 7)]
        );
    }

    /// A pull of a region read and not notified since answers from the cache: the input is
    /// pulled to read it and, in a debug build, once to probe it, and no more.
    #[test]
    fn a_memo_answers_a_clean_region_from_the_cache() {
        let (mut memo, _, _, pulled) = memo_over_growing_input();
        for _ in 0..4 {
            memo.get(keys_between(0, 2));
        }
        assert!(
            pulled.borrow().len() <= 2,
            "a read and a probe at most: {:?}",
            pulled.borrow()
        );
    }

    /// An input whose second pull, the memo's probe, lands rows and notifies, as another thread
    /// writing rows and then notifying does between the memo taking its dirty and probing.
    #[cfg(debug_assertions)]
    struct LandsDuringProbe {
        base: ProducerBase,
        pulls: usize,
        dirty: DirtyRegion,
        /// The region the input notifies of as the rows land.
        notified: Projection,
    }

    #[cfg(debug_assertions)]
    impl TileProducer for LandsDuringProbe {
        impl_producer_base!();

        fn get_impl(&mut self, _projection_guard: TileGuard) -> Tile {
            self.pulls += 1;
            if self.pulls == 2 {
                self.dirty.consumer(Box::new(|| {})).notify(&self.notified);
            }
            match self.pulls {
                1 => ints_by_position(&[], false),
                _ => rows_at(0..=3),
            }
        }

        fn release_impl(&mut self, _obsolete_guard: TileGuard) {}
    }

    /// A memo over an input whose probe, its second pull, lands rows at keys 0 to 3 and notifies
    /// of `notified`.
    #[cfg(debug_assertions)]
    fn memo_over_rows_landing(notified: Projection) -> MemoProducer {
        let dirty = DirtyRegion::new();
        MemoProducer::new(
            ProducerBase::unowned(MemoProducer::alloc_id(), &ints()),
            Box::new(LandsDuringProbe {
                base: ProducerBase::unowned(LandsDuringProbe::alloc_id(), &ints()),
                pulls: 0,
                dirty: dirty.clone(),
                notified,
            }),
            dirty,
            shared_consumer(Box::new(|| {})).0,
            WakeupQueue::default(),
        )
    }

    /// The rows land and the notification is recorded while the probe runs, so it is waiting
    /// when the probe compares: the rows are the change it announces, not one that came without
    /// it. The next pull takes the notification and reads them.
    #[cfg(debug_assertions)]
    #[test]
    fn the_probe_tolerates_rows_whose_notification_has_not_been_taken_yet() {
        let mut memo = memo_over_rows_landing(Projection::Everything);
        memo.get(keys_between(0, 3));
        assert!(int_entries(&memo.get(keys_between(0, 3))).is_empty());
        assert_eq!(
            int_entries(&memo.get(keys_between(0, 3))),
            vec![(0, 0), (1, 1), (2, 2), (3, 3)]
        );
    }

    /// A pending notification announces the change in its own region only: rows landing beside
    /// it, at keys it does not name, are a change no notification announced.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "changed without notifying")]
    fn the_probe_catches_a_change_beside_a_pending_notification() {
        let mut memo = memo_over_rows_landing(Projection::admitting(Predicate::at_or_below(
            Value::UInt(1),
        )));
        memo.get(keys_between(0, 3));
        memo.get(keys_between(0, 3));
    }

    fn wider_keys(tile: &Tile) -> Vec<u64> {
        int_entries(tile).into_iter().map(|(k, _)| k).collect()
    }

    /// A notification of everything stands for news anywhere the memo has read. A pull at one
    /// region reads that region only, so the news for the other stays pending until it is pulled.
    #[test]
    fn a_pull_at_one_region_leaves_the_news_for_another_region_pending() {
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;

        let (input, rows) = ScriptedProducer::new(ints_by_position(&[], false), ints());
        let mut memo = MemoProducer::new(
            ProducerBase::unowned(MemoProducer::alloc_id(), &ints()),
            Box::new(input),
            DirtyRegion::new(),
            shared_consumer(Box::new(|| {})).0,
            WakeupQueue::default(),
        );
        memo.get(keys_between(0, 3));
        memo.get(keys_between(4, 7));

        // The input answers each region with its own rows once they land.
        let rows_at = |keys: std::ops::RangeInclusive<u64>| {
            Tile::data_function(
                ColumnValue::from_uints(keys.clone().collect()),
                Box::new(Tile::Scalar(ColumnValue::Ints(
                    keys.map(|key| key as i64).collect(),
                ))),
                Predicate::False,
                bit_set::BitSet::new(),
            )
        };
        *rows.borrow_mut() = rows_at(0..=3);
        memo.dirty
            .consumer(Box::new(|| {}))
            .notify(&Projection::Everything);
        memo.get(keys_between(0, 3));
        memo.release(keys_between(0, 3));

        *rows.borrow_mut() = rows_at(4..=7);
        let later = memo.get(keys_between(4, 7));
        assert_eq!(int_entries(&later), vec![(4, 4), (5, 5), (6, 6), (7, 7)]);
    }

    /// `xs ▷ map(converse(xs))`: each position of a stream is mapped to the positions that hold
    /// its value, which is a group-by read back at the stream. The stream is memoized and fanned
    /// to both the argument leg and, through `Converse`, the function leg.
    ///
    /// `Converse` reads the stream whole, so the shared input is widened to the whole stream
    /// once the function leg pulls it; the morsel's answer is cut at the map.
    #[test]
    fn a_morsel_of_a_map_over_a_converse_of_the_same_memoized_stream() {
        use crate::interpreter::CurryLevel;
        use crate::interpreter::tile_operators::{Converse, MapResult};

        let values = [0i64, 1, 0, 1, 2, 2, 0, 1];
        let (stream, pulled, _) = ProjectionSpyOp::new(ints_by_position(&values, true), ints());
        let fan = FanOut::new(Box::new(Memo::new(Box::new(stream))));
        let by_value = Converse::new(fan.slot());
        let mut map = MapResult::new_at(fan.slot(), Box::new(by_value), CurryLevel::new(1));
        let guard = map.tiling().universal_guard();
        let mut sched = Scheduler::new();
        let mut producer = map.subscribe(guard, Box::new(|| {}), &mut sched);

        let morsel = producer.get(keys_between(2, 3));
        let Tile::DataFunction { domain, .. } = &morsel else {
            panic!("a collection, got {morsel:?}")
        };
        assert_eq!(
            (0..domain.len())
                .map(|i| domain.index_at(i))
                .collect::<Vec<_>>(),
            vec![Value::UInt(2), Value::UInt(3)]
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
        assert_eq!(*members, ColumnValue::UInts(vec![2, 0, 6, 3, 1, 7]));
        // The memo pulls the stream at the morsel's keys for the argument leg, then whole for the
        // function leg, which `Converse` reads whole.
        assert_eq!(
            *pulled.borrow(),
            vec![keys_between(2, 3), ints().universal_guard()]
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
    use crate::interpreter::tile_operators::Scheduler;
    use crate::interpreter::tile_operators::growing::{
        Input, InputModel, KEYS, Region, Released, Rng, Shared, Step, entries, growing_source,
        ints, keys_of, keys_predicate, predicate, rows_of, same_region, source, value,
    };
    use crate::interpreter::tile_operators::test_helpers::keys_between;
    use crate::interpreter::tile_operators::test_helpers::push_to;
    use crate::interpreter::{Predicate, Value};

    /// A memo over `source`, and the consumer its input notifies through.
    fn memo_over(source: &Shared) -> (MemoProducer, Box<dyn Consumer>) {
        let dirty = DirtyRegion::new();
        let notifier = dirty.consumer(Box::new(|| {}));
        let memo = MemoProducer::new(
            ProducerBase::unowned(MemoProducer::alloc_id(), &ints()),
            Box::new(Input::over(source)),
            dirty,
            shared_consumer(Box::new(|| {})).0,
            WakeupQueue::default(),
        );
        (memo, notifier)
    }

    /// What the memo's cached tile states complete.
    fn statement(memo: &MemoProducer) -> Predicate {
        let Tile::DataFunction {
            domain_predicate, ..
        } = &memo.cached_tile
        else {
            panic!("a collection, got {:?}", memo.cached_tile)
        };
        domain_predicate.clone()
    }

    // ------------------------------------------------------------------------------------
    // The input notifies a region, and the memo consumes it
    // ------------------------------------------------------------------------------------

    /// A consume at the keys an input notified merges what the input answered for them, states
    /// complete those keys and no others, and releases the input at them.
    #[test]
    fn a_notified_region_of_keys_is_what_the_memo_consumes() {
        let source = source(0..10);
        let (mut memo, mut notifier) = memo_over(&source);
        let region = Keys(2, 5);

        notifier.notify(&region.projection());
        assert!(memo.dirty.intersects(&region.projection()));
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, region.guard());

        assert!(
            !memo.dirty.intersects(&region.projection()),
            "the consumed region is clean"
        );
        assert!(
            memo.dirty.intersects(&Keys(0, 1).projection()),
            "unread regions stay dirty"
        );
        assert_eq!(entries(&memo.cached_tile), rows_of(2..=5));
        let stated = statement(&memo);
        assert!(same_region(&stated, &keys_predicate(2, 5)), "{stated:?}");
        for outside in [0, 1, 6, 9] {
            assert!(!stated.contains(&Value::UInt(outside)), "key {outside}");
        }
        assert_eq!(source.borrow().pulled, vec![region.guard()]);
        assert_eq!(source.borrow().released, vec![region.guard()]);
    }

    /// A second region disjoint from the first joins the cache, which then states both.
    #[test]
    fn a_second_disjoint_region_joins_the_cache() {
        let source = source(0..10);
        let (mut memo, mut notifier) = memo_over(&source);
        for region in [Keys(1, 2), Keys(7, 9)] {
            notifier.notify(&region.projection());
            memo.enter_consuming_mode();
            memo.consume_impl(InputId::ONLY, region.guard());
        }
        assert_eq!(entries(&memo.cached_tile), rows_of([1, 2, 7, 8, 9]));
        let stated = statement(&memo);
        let both = keys_predicate(1, 2).union(&keys_predicate(7, 9));
        assert!(same_region(&stated, &both), "{stated:?}");
        assert!(
            !stated.contains(&Value::UInt(5)),
            "a key between is not stated"
        );
        assert_eq!(
            source.borrow().released,
            vec![keys_between(1, 2), keys_between(7, 9)]
        );
    }

    /// A region that overlaps the first is answered for the keys the input still holds, and the
    /// cache states the union.
    #[test]
    fn an_overlapping_region_adds_only_the_keys_the_input_still_holds() {
        let source = source(0..10);
        let (mut memo, mut notifier) = memo_over(&source);
        for region in [Keys(2, 5), Keys(4, 8)] {
            notifier.notify(&region.projection());
            memo.enter_consuming_mode();
            memo.consume_impl(InputId::ONLY, region.guard());
        }
        assert_eq!(entries(&memo.cached_tile), rows_of(2..=8));
        let stated = statement(&memo);
        assert!(same_region(&stated, &keys_predicate(2, 8)), "{stated:?}");
        assert_eq!(
            source.borrow().released,
            vec![keys_between(2, 5), keys_between(4, 8)],
            "the input is released at each guard consumed"
        );
    }

    /// `Everything` notified and consumed drains the input: the cache states the universe, and
    /// `final_guard` names all of it.
    #[test]
    fn everything_notified_and_consumed_has_the_universe_as_final_guard() {
        let source = source(0..10);
        let (mut memo, mut notifier) = memo_over(&source);
        notifier.notify(&Projection::Everything);
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, All.guard());
        assert_eq!(entries(&memo.cached_tile), rows_of(0..10));
        assert!(same_region(&statement(&memo), &Predicate::True));
        assert_eq!(memo.final_guard(), ints().universal_guard());
    }

    /// `Nothing` notified is not recorded, and consuming nothing reads nothing.
    #[test]
    fn nothing_notified_is_consumed_as_nothing() {
        let source = source(0..10);
        let (mut memo, mut notifier) = memo_over(&source);
        notifier.notify(&Projection::Nothing);
        assert_eq!(*memo.dirty.0.borrow(), Projection::Everything);
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, ints().empty_guard());
        assert!(source.borrow().pulled.is_empty());
        assert!(entries(&memo.cached_tile).is_empty());
    }

    /// A growing input states complete only the keys it holds, so the release leaves a key it
    /// has not answered, and a row that arrives there later is merged and released.
    #[test]
    fn a_key_the_input_withheld_is_merged_by_a_later_consume() {
        let source = growing_source([0, 1, 2, 4, 5]);
        let (mut memo, _) = memo_over(&source);
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, Keys(0, 5).guard());
        let first = predicate(&source.borrow().released[0]);
        assert!(first.contains(&Value::UInt(2)));
        assert!(
            !first.contains(&Value::UInt(3)),
            "the input did not answer key 3"
        );

        source.borrow_mut().rows.insert(3, value(3));
        memo.consume_impl(InputId::ONLY, Keys(0, 5).guard());
        assert_eq!(entries(&memo.cached_tile), rows_of(0..=5));
        let second = predicate(source.borrow().released.last().unwrap());
        assert!(second.contains(&Value::UInt(3)));
    }

    /// An offer at a region nothing consumed states nothing complete there.
    #[test]
    fn an_offer_at_a_region_never_consumed_states_nothing() {
        let (mut memo, _) = memo_over(&source(0..10));
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, Keys(0, 3).guard());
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
        let (mut memo, _) = memo_over(&source);
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, Keys(0, 3).guard());
        memo.release(Keys(0, 3).guard());
        memo.consume_impl(InputId::ONLY, Keys(0, 3).guard());
        assert!(entries(&memo.cached_tile).is_empty());
        assert!(entries(&memo.get(Keys(0, 3).guard())).is_empty());
    }

    /// A release of the whole output leaves nothing held, and a release of every key of the
    /// universe leaves exactly the keys beyond it.
    #[test]
    fn final_guard_after_releasing_everything_or_every_key_is_exact() {
        let (mut memo, _) = memo_over(&source(0..10));
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, All.guard());
        memo.release(All.guard());
        assert_eq!(memo.final_guard(), ints().empty_guard());

        let (mut memo, _) = memo_over(&source(0..10));
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, All.guard());
        memo.release(Keys(0, KEYS - 1).guard());
        assert!(same_region(
            &predicate(&memo.final_guard()),
            &Predicate::True.minus(&keys_predicate(0, KEYS - 1))
        ));
    }

    /// A release of nothing changes neither the cache nor what `final_guard` returns.
    #[test]
    fn a_release_of_nothing_changes_nothing() {
        let (mut memo, _) = memo_over(&source(0..10));
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, All.guard());
        let before = (entries(&memo.cached_tile), memo.final_guard());
        memo.release(ints().empty_guard());
        assert_eq!((entries(&memo.cached_tile), memo.final_guard()), before);
    }

    // ------------------------------------------------------------------------------------
    // What final_guard returns
    // ------------------------------------------------------------------------------------

    /// The final guard of a drained memo is the whole of what it consumed.
    #[test]
    fn final_guard_names_everything_consumed() {
        let source = source(0..10);
        let (mut memo, _) = memo_over(&source);
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, All.guard());
        assert_eq!(memo.final_guard(), ints().universal_guard());
    }

    /// A release of a sub-region leaves the rest: the guard excludes exactly the keys released.
    #[test]
    fn final_guard_excludes_what_was_released() {
        let source = source(0..10);
        let (mut memo, _) = memo_over(&source);
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, All.guard());
        memo.release(keys_between(2, 3));
        let guard = memo.final_guard();
        assert!(same_region(
            &predicate(&guard),
            &Predicate::True.minus(&keys_predicate(2, 3))
        ));
        assert_eq!(
            entries(&memo.cached_tile),
            rows_of([0, 1, 4, 5, 6, 7, 8, 9])
        );
    }

    /// Rows added after a first consume, and consumed, are in the guard; the released keys are
    /// still out of it.
    #[test]
    fn final_guard_includes_rows_added_and_consumed_later_and_still_excludes_released_ones() {
        let source = source(0..6);
        let (mut memo, mut notifier) = memo_over(&source);
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, keys_between(0, 5));
        memo.release(keys_between(2, 3));

        source.borrow_mut().rows.insert(9, value(9));
        notifier.notify(&Keys(6, 11).projection());
        memo.consume_impl(InputId::ONLY, All.guard());

        let guard = keys_of(&memo.final_guard());
        assert_eq!(guard, (0..KEYS).filter(|k| ![2, 3].contains(k)).collect());
        assert!(guard.contains(&9), "the row added later");
        assert_eq!(entries(&memo.cached_tile), rows_of([0, 1, 4, 5, 9]));
    }

    /// An input that has stated everything complete and holds no row leaves a cache that states
    /// the universe and holds nothing: its guard is the universe.
    #[test]
    fn final_guard_of_a_memo_over_an_empty_input_is_the_universe() {
        let source = source([]);
        let (mut memo, _) = memo_over(&source);
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, All.guard());
        assert!(entries(&memo.cached_tile).is_empty());
        assert_eq!(memo.final_guard(), ints().universal_guard());
    }

    /// A cache of outermost keys has no exact difference with a release of a scalar, so
    /// `final_guard` names the gap rather than answering another region.
    #[test]
    #[should_panic(expected = "the guard algebra has no difference")]
    fn guard_minus_of_a_shape_without_a_spelling_panics() {
        let scalar = TileGuard::Scalar(Predicate::qualified(
            Predicate::point(Value::UInt(1)),
            Predicate::True,
        ));
        guard_minus(&ints().universal_guard(), &scalar);
    }

    /// A memo of groups released beneath its keys holds every path of its groups but the ones
    /// released.
    #[test]
    fn a_release_beneath_the_groups_of_a_memo_leaves_the_paths_unreleased() {
        use crate::interpreter::tile_operators::growing::{NestedInput, nested_tiling};
        let mut memo =
            MemoProducer::over(Box::new(NestedInput::over(&source(0..4))), &nested_tiling());
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, nested_tiling().universal_guard());
        let released = TileGuard::Function(FunctionGuard::Codomain(Box::new(Keys(0, 1).guard())));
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
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, nested_tiling().universal_guard());
        memo.release(TileGuard::Function(FunctionGuard::Codomain(Box::new(
            Keys(0, 1).guard(),
        ))));
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], usize::MAX);
        dispatcher.finish_by_hand(PipelineId(0), |pushes| pushes.push_final(&memo));
        let crate::interpreter::dispatcher::Next::Package(package) =
            dispatcher.try_claim(Some(PipelineId(1)))
        else {
            panic!("the reader is queued the push")
        };
        let level = Projection::of(&package.guard)
            .expect("a push names a projection")
            .level();
        assert_eq!(level, Some(CurryLevel::new(1)), "{:?}", package.guard);
    }

    /// A memo released position by position through the last position of a row, over a finite
    /// range of positions, holds the row no more (`BreakingProducer::final_guard` closes it).
    #[test]
    fn a_row_released_through_its_last_position_is_held_no_more() {
        use crate::interpreter::tile_operators::test_helpers::TestTileProducer;
        use crate::interpreter::{BaseType, ColumnValue, Extent};
        use bit_set::BitSet;
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::data_function(
                Extent::uint_range(2),
                Tiling::Scalar(Extent::Base(BaseType::Int)),
            ),
        );
        // 0 ↦ {0 ↦ 1, 1 ↦ 2}, 1 ↦ {0 ↦ 3, 1 ↦ 4}, every level stated complete.
        let tile = Tile::data_function(
            ColumnValue::UInts(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 2],
                ColumnValue::UInts(vec![0, 1, 0, 1]),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3, 4]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let mut memo = MemoProducer::over(
            Box::new(TestTileProducer::new(tile, tiling.clone())),
            &tiling,
        );
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, tiling.universal_guard());
        for last in 0..2 {
            memo.release(TileGuard::Function(FunctionGuard::Codomain(Box::new(
                TileGuard::Function(FunctionGuard::Domain(Predicate::qualified(
                    Predicate::point(Value::UInt(0)),
                    Predicate::at_or_below(Value::UInt(last)),
                ))),
            ))));
        }
        let held = Projection::of(&memo.final_guard()).expect("a region of keys");
        assert_eq!(held.level(), Some(CurryLevel::OUTERMOST), "{held:?}");
        assert_eq!(
            held.intersect(&Projection::admitting(Predicate::point(Value::UInt(0)))),
            Projection::Nothing,
            "row 0 is released through its last position"
        );
    }

    /// A memo of records released at a key whole and at one field's cells under every key holds
    /// the other keys: the field it still holds there names them (`BreakingProducer::final_guard`).
    #[test]
    fn a_release_of_a_fields_cells_leaves_the_keys_held() {
        use crate::interpreter::tile_operators::test_helpers::TestTileProducer;
        use crate::interpreter::{BaseType, ColumnValue, Extent};
        use bit_set::BitSet;
        let int = || Tiling::Scalar(Extent::Base(BaseType::Int));
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::Record(HashMap::from([("_0".into(), int()), ("_1".into(), int())])),
        );
        // 0 ↦ (_0: 1, _1: 3), 1 ↦ (_0: 2, _1: 4).
        let tile = Tile::data_function(
            ColumnValue::UInts(vec![0, 1]),
            Box::new(Tile::Record {
                fields: HashMap::from([
                    ("_0".into(), Tile::Scalar(ColumnValue::Ints(vec![1, 2]))),
                    ("_1".into(), Tile::Scalar(ColumnValue::Ints(vec![3, 4]))),
                ]),
                absent: Default::default(),
            }),
            Predicate::True,
            BitSet::new(),
        );
        let mut memo = MemoProducer::over(
            Box::new(TestTileProducer::new(tile, tiling.clone())),
            &tiling,
        );
        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, tiling.universal_guard());
        let first_field = TileGuard::Function(FunctionGuard::Codomain(Box::new(
            TileGuard::Record(HashMap::from([
                ("_0".into(), TileGuard::Scalar(Predicate::True)),
                ("_1".into(), TileGuard::Scalar(Predicate::False)),
            ])),
        )));
        memo.release(TileGuard::Or(vec![
            TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(0)))),
            first_field,
        ]));
        let held = Projection::of(&memo.final_guard()).expect("a region of keys");
        let key = |k| Projection::admitting(Predicate::point(Value::UInt(k)));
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

    /// A consumer of a consuming memo is woken by the input's notification, as a memo's in pull mode
    /// is; `consume_impl` and `finish` queue no wake of their own for a read the notification
    /// announced.
    #[test]
    fn the_consumer_of_a_consuming_memo_is_woken_by_the_input_notification() {
        use crate::interpreter::scheduler::forwarding_consumer_keeping_keys;

        let woken = Rc::new(Cell::new(0));
        let counted = woken.clone();
        let (consumer, gate) = shared_consumer(Box::new(move || counted.set(counted.get() + 1)));
        let mut sched = Scheduler::new();
        let wakeups = sched.wakeup_queue();
        let dirty = DirtyRegion::new();
        let mut notifier = dirty.consumer(forwarding_consumer_keeping_keys(&consumer, &wakeups));
        let (mut memo, _) = memo_over(&source(0..4));
        memo.dirty = dirty;
        memo.consumer = consumer;
        memo.wakeups = wakeups;
        // A pull of the memo reopens the gate the notification closed, as it does in a program.
        memo.base = ProducerBase::unowned(MemoProducer::alloc_id(), &ints()).sharing(gate);

        notifier.notify(&All.projection());
        sched.check_for_notifications();
        assert_eq!(
            woken.get(),
            1,
            "the input's notification reaches the consumer"
        );

        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, All.guard());
        sched.check_for_notifications();
        assert_eq!(
            woken.get(),
            1,
            "the gate is closed until the consumer pulls"
        );
        memo.get(All.guard());
        push_to(&mut memo, &[1]);
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], usize::MAX);
        dispatcher.finish_by_hand(PipelineId(0), |pushes| memo.finish(pushes));
        assert!(dispatcher.pop().is_some(), "finish pushed a package");
        assert!(memo.wakeups.is_empty(), "finish queues no wake");
    }

    /// A consumer woken by the input's notification pulls a consuming memo before the driver
    /// consumes the keys notified: it is answered from the rows consumed so far, and the consume
    /// that merges the new rows wakes it no more. The package `finish` pushes announces them.
    #[test]
    fn a_consume_wakes_no_consumer_that_pulled_since_the_notification() {
        use crate::interpreter::scheduler::forwarding_consumer_keeping_keys;

        let woken = Rc::new(Cell::new(0));
        let counted = woken.clone();
        let (consumer, gate) = shared_consumer(Box::new(move || counted.set(counted.get() + 1)));
        let mut sched = Scheduler::new();
        let wakeups = sched.wakeup_queue();
        let dirty = DirtyRegion::new();
        let mut notifier = dirty.consumer(forwarding_consumer_keeping_keys(&consumer, &wakeups));
        let (mut memo, _) = memo_over(&source(0..4));
        memo.dirty = dirty;
        memo.consumer = consumer;
        memo.wakeups = wakeups;
        // A pull of the memo reopens the gate the notification closed, as it does in a program.
        memo.base = ProducerBase::unowned(MemoProducer::alloc_id(), &ints()).sharing(gate);

        memo.enter_consuming_mode();
        memo.consume_impl(InputId::ONLY, Keys(0, 1).guard());
        notifier.notify(&Keys(2, 3).projection());
        sched.check_for_notifications();
        assert_eq!(woken.get(), 1, "the notification wakes the consumer");

        let pulled = memo.get(All.guard());
        assert_eq!(
            entries(&pulled),
            rows_of([0, 1]),
            "the rows consumed so far"
        );

        memo.consume_impl(InputId::ONLY, Keys(2, 3).guard());
        sched.check_for_notifications();
        assert_eq!(woken.get(), 1, "a consuming memo wakes no consumer");
        assert_eq!(
            entries(&memo.get(All.guard())),
            rows_of(0..4),
            "the rows are merged"
        );
    }

    // ------------------------------------------------------------------------------------
    // Interleavings of consumes, releases, new rows and notifications
    // ------------------------------------------------------------------------------------

    /// A consuming memo and a twin in pull mode over growing inputs that receive the same script,
    /// and the model the consuming memo is held to. The input notifies both memos of every row
    /// and of its close, as its notification contract asks; a `Notify` step is a notification
    /// with no change behind it.
    struct Run {
        consuming: MemoProducer,
        consuming_notifier: Box<dyn Consumer>,
        consuming_source: Shared,
        lazy: MemoProducer,
        lazy_notifier: Box<dyn Consumer>,
        lazy_source: Shared,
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
            let (consuming_source, lazy_source) = (
                growing_source(initial.iter().copied()),
                growing_source(initial.iter().copied()),
            );
            let (mut consuming, consuming_notifier) = memo_over(&consuming_source);
            consuming.enter_consuming_mode();
            let (lazy, lazy_notifier) = memo_over(&lazy_source);
            Self {
                consuming,
                consuming_notifier,
                consuming_source,
                lazy,
                lazy_notifier,
                lazy_source,
                input: InputModel::new(initial),
                memo_released: Released::default(),
                memo_released_predicate: Predicate::False,
                stated: Predicate::False,
                cache: BTreeSet::new(),
                drained: false,
                trace,
            }
        }

        fn notify(&mut self, region: Projection) {
            self.consuming_notifier.notify(&region);
            self.lazy_notifier.notify(&region);
        }

        fn apply(&mut self, step: Step) {
            self.trace.push_str(&format!(" {step:?}"));
            match step {
                Add(key) => {
                    if self.input.add(key) {
                        for source in [&self.consuming_source, &self.lazy_source] {
                            source.borrow_mut().rows.insert(key, value(key));
                        }
                        self.notify(Keys(key, key).projection());
                    }
                }
                Notify(region) => self.notify(region.projection()),
                Close => {
                    self.input.closed = true;
                    for source in [&self.consuming_source, &self.lazy_source] {
                        source.borrow_mut().closed = true;
                    }
                    self.notify(Projection::Everything);
                }
                Consume(region) => {
                    self.consuming.consume_impl(InputId::ONLY, region.guard());
                    if !self.drained {
                        let (answered, stated) = self.input.pull(region);
                        self.cache.extend(answered);
                        self.stated = self.stated.union(&stated);
                        self.drained = self.input.closed && matches!(region, All);
                    }
                }
                Release(region) => {
                    self.consuming.release(region.guard());
                    self.lazy.release(region.guard());
                    if !self.memo_released.covers(region) {
                        let keys = region.keys();
                        self.cache.retain(|key| !keys.contains(key));
                        self.memo_released.add(region);
                        self.memo_released_predicate = self
                            .memo_released_predicate
                            .union(&predicate(&region.guard()));
                        self.input.release(region);
                    }
                }
            }
        }

        /// The consuming memo and the input against the model.
        fn check(&mut self) {
            let trace = &self.trace;
            assert_eq!(
                entries(&self.consuming.cached_tile),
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

        /// Close the input, consume everything, and compare what the consuming memo offers with
        /// what the twin in pull mode answers for the same script.
        fn finish(&mut self) {
            if !self.input.closed {
                self.apply(Close);
            }
            self.apply(Consume(All));
            self.check();
            for guard in [
                ints().universal_guard(),
                keys_between(0, 3),
                keys_between(4, 7),
                keys_between(2, 9),
            ] {
                assert_eq!(
                    entries(&self.consuming.get(guard.clone())),
                    entries(&self.lazy.get(guard.clone())),
                    "{}: offer at {guard:?}",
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
    use Step::{Add, Close, Consume, Notify, Release};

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
            &[
                Add(2),
                Consume(Keys(0, 3)),
                Add(3),
                Notify(Keys(0, 3)),
                Consume(Keys(0, 3)),
            ],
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
                let step = rng.step_among(&run.cache, true);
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
    use crate::interpreter::scheduler::SharedConsumer;
    use crate::interpreter::tile_operators::Scheduler;
    use crate::interpreter::{BaseType, ColumnValue, Extent};

    fn ints() -> Tiling {
        Tiling::Scalar(Extent::Base(BaseType::Int))
    }

    fn int(value: i64) -> Tile {
        Tile::Scalar(ColumnValue::Ints(vec![value]))
    }

    /// What a test shares with a [`StoreDouble`]: the recurrence slot it reads, the consumer
    /// that recurrence slot's subscription notifies, the cycle its fan-out hands it, the
    /// consumer it was subscribed with, and what each of its pulls read of its recurrence.
    #[derive(Default)]
    struct Wiring {
        recurrence: Option<Box<dyn TileOperator>>,
        inside: Option<Box<dyn Consumer>>,
        cycle: Option<Cycle>,
        own: Option<SharedConsumer>,
        read: Vec<Tile>,
        release_recurrence: bool,
    }

    // shared-state-ok: a test's handle on the double's wiring; no tile passes between
    // operators through it.
    type Wired = Rc<RefCell<Wiring>>;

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
            &mut self,
            intent_guard: TileGuard,
            consumer: Box<dyn Consumer>,
            scheduler: &mut Scheduler,
        ) -> Box<dyn TileProducer> {
            let own: SharedConsumer = Rc::new(RefCell::new(consumer));
            let (mut recurrence, inside) = {
                let mut wiring = self.wiring.borrow_mut();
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
            let recurrence = recurrence.subscribe(intent_guard, inside, scheduler);
            Box::new(StoreDoubleProducer {
                base: ProducerBase::new(
                    StoreDoubleProducer::alloc_id(),
                    self.tiling(),
                    &self.base,
                    scheduler,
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

        fn get_impl(&mut self, _guard: TileGuard) -> Tile {
            let read = self
                .recurrence
                .get(self.recurrence.tiling().universal_guard());
            self.wiring.borrow_mut().read.push(read);
            if self.wiring.borrow().release_recurrence {
                self.recurrence
                    .release(self.recurrence.tiling().universal_guard());
            }
            self.answer.clone()
        }

        fn release_impl(&mut self, _guard: TileGuard) {}

        fn enter_cycle(&mut self, cycle: Cycle) {
            self.wiring.borrow_mut().cycle = Some(cycle);
        }
    }

    /// A cyclic fan-out over a [`StoreDouble`] answering `answer`, whose recurrence slot's
    /// subscription notifies the consumer `inside` builds from the wiring.
    fn cyclic(answer: Tile, inside: impl FnOnce(&Wired) -> Box<dyn Consumer>) -> (FanOut, Wired) {
        let wiring = Wired::default();
        let fan = FanOut::new_cyclic(Box::new(StoreDouble {
            base: OperatorBase::new(ints()),
            wiring: wiring.clone(),
            answer,
        }));
        let consumer = inside(&wiring);
        {
            let mut wired = wiring.borrow_mut();
            wired.recurrence = Some(fan.recurrence_slot());
            wired.inside = Some(consumer);
        }
        (fan, wiring)
    }

    fn cycle_of(wiring: &Wired) -> Cycle {
        let cycle = wiring.borrow_mut().cycle.take();
        cycle.expect("the fan-out hands its store a cycle when the store is subscribed")
    }

    #[rstest::rstest]
    fn a_final_release_reaches_the_store_even_when_the_last_slot_is_reentrant(
        #[values(false, true)] reentrant_last: bool,
    ) {
        let (fan, wiring) = cyclic(int(2), |_| Box::new(|| {}));
        let mut cx = Scheduler::new();
        let whole = ints().universal_guard();
        let mut reader = fan
            .slot()
            .subscribe(whole.clone(), Box::new(|| {}), &mut cx);
        cycle_of(&wiring).publish(&int(1));
        if reentrant_last {
            reader.release(whole.clone());
        }
        wiring.borrow_mut().release_recurrence = true;
        let store = fan.store().unwrap();
        let _ = store.borrow_mut().get(whole.clone());
        // Repeating a release after the borrow ends cannot repair a lost forward.
        reader.release(whole);
        assert!(fan.shared.borrow().released.is_universal());
        assert!(
            store.borrow().obsolete_guard().is_universal(),
            "all slots released everything, but the store never received the release"
        );
    }

    #[rstest::rstest]
    fn a_mapped_store_borrow_retains_the_reentrant_release(#[values(false, true)] mapped: bool) {
        let (fan, wiring) = cyclic(int(2), |_| Box::new(|| {}));
        let mut cx = Scheduler::new();
        let whole = ints().universal_guard();
        let mut reader = fan
            .slot()
            .subscribe(whole.clone(), Box::new(|| {}), &mut cx);
        reader.release(whole.clone());
        wiring.borrow_mut().release_recurrence = true;
        let store = fan.store().unwrap();
        let borrow = store.borrow_mut();
        let mut borrow = if mapped { borrow.map(|p| p) } else { borrow };
        borrow.get(whole);
        assert!(!borrow.obsolete_guard().is_universal());
        drop(borrow);
        assert!(store.borrow().obsolete_guard().is_universal());
    }

    #[test]
    fn the_last_read_borrow_settles_the_exact_union_of_pending_releases() {
        use super::growing::{Input, keys_of, source};
        use super::test_helpers::keys_between;

        let source = source(0..10);
        let store = Store::new(Box::new(Input::over(&source)));
        let first = store.borrow();
        let last = store.borrow();
        store.release(keys_between(1, 2));
        store.release(keys_between(5, 6));
        assert!(source.borrow().released.is_empty());
        drop(first);
        assert!(source.borrow().released.is_empty());
        drop(last);
        let released = source.borrow();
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
        let mut scheduler = Scheduler::new();
        let mut reader =
            fan.slot()
                .subscribe(ints().universal_guard(), Box::new(|| {}), &mut scheduler);
        cycle_of(&wiring).publish(&int(1));
        assert_eq!(reader.get(ints().universal_guard()), int(2));
        assert_eq!(wiring.borrow().read, vec![int(1)]);
        assert_eq!(fan.cached_tile(), Some(int(2)));
    }

    /// A push through a cyclic fan-out reaches its reader slots and skips its recurrence slots,
    /// whose operators read the store within its own pipeline.
    #[test]
    fn a_push_through_a_cyclic_fan_out_skips_its_recurrence_slots() {
        let (fan, wiring) = cyclic(int(2), |_| {
            Box::new(Entry::new(PipelineId(2), ints(), Box::new(|| {})))
        });
        let mut scheduler = Scheduler::new();
        let _reader = fan.slot().subscribe(
            ints().universal_guard(),
            Box::new(Entry::new(PipelineId(1), ints(), Box::new(|| {}))),
            &mut scheduler,
        );
        let own = wiring
            .borrow()
            .own
            .clone()
            .expect("the store was subscribed");
        let mut landing = Landing::probe(PipelineId(0));
        own.borrow_mut().push(&Projection::Everything, &mut landing);
        let reached: Vec<_> = landing
            .arrivals()
            .into_iter()
            .map(|arrival| arrival.pipeline)
            .collect();
        assert_eq!(reached, [PipelineId(1)]);
    }
}
