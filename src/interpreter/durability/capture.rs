//! Each breaker's record, written as the breaker's operations end (`docs/durability.md`, "The
//! implementation").
//!
//! An operation is a consume, a finish, a pull, an acknowledgement or a release that reaches a
//! breaker or a root, or a borrow of a store. It runs between [`begin`] and one of the `Operation`
//! ends, and carries a token. A gate tags each release it holds with the tokens of the operations
//! the release rests on ([`current`]): the innermost operation on the thread, which is the one of
//! the breaker that issued the release, or the tokens [`as_issued`] names. The end copies the
//! breaker's issued releases and then its state. It writes them as the breaker's record where they
//! differ from its latest one, and resolves the token to the record's LSN. A gate passes the
//! release on once the committer has made every LSN it rests on durable
//! ([`all_covered`](super::gate::all_covered)).
//!
//! A consume, a finish and a parallel input's finish run as operations inside the breaker's own
//! provided wrappers (`Breaker::consume_held`, `Breaker::finish`,
//! `Breaker::finish_parallel_input`), as `release` wraps `release_impl`. A pull, a store's borrow,
//! a root's operations and a holder's release past its gate begin where they reach the breaker.
//!
//! A copy needs no other operation on the breaker half done. Operations on one breaker run beside
//! each other, and each breaker's capture counts those in flight ([`Capture::operations`]). The
//! operation whose end brings the count to zero copies the breaker while it holds the count's lock,
//! so no operation begins during the copy. An end that leaves others in flight leaves its token on
//! the breaker ([`Last::deferred`]), and the last end's copy resolves it.
//!
//! A store and the breakers beneath it are one [`Group`]: an operation on a member leaves its
//! token with the store, and the end of the store's next borrow copies the whole group as one
//! batch ([`Operation::end_group`]).
//! The batch holds the members that something touched since their last copy ([`Capture::touch`]):
//! a use of the store's borrow touches the store, and an operation's begin touches its breaker. A
//! member that another producer owns is copied every time ([`copy_group`]).
//!
//! A breaker's copies and writes take its [`Capture`]'s lock, so the committer's LSN order for
//! the breaker's key is the order of its copies, and the storage's latest record of a key is its
//! latest copy.

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError, Weak};

use super::CheckpointCommitter;
use super::records::{Batch, CheckpointError, CheckpointKey, Lsn};
use super::{BreakerRecord, Identity, SinkRecord, inputs_of};
use crate::interpreter::TileGuard;
use crate::interpreter::tile_operators::StoreCell;
use crate::interpreter::tile_operators::checkpoint::encode;
use crate::interpreter::tile_operators::{BreakingProducer, TileProducer};

/// What every capture of one durable run writes through, and where an operation's token resolves.
pub(crate) struct Recorder {
    committer: Arc<CheckpointCommitter>,
    next: AtomicU64,
    /// The tokens whose operations a durable record does not cover yet: each unresolved one, and
    /// each resolved one with the LSN of the record that covers its releases. A token absent
    /// from the table and below `next` is covered. [`token`](Self::token) enters each token
    /// unresolved, and an entry leaves only once its LSN is durable, which it stays, since
    /// `durable_through` only rises. An entry leaves at the lookup that finds it durable, or at the
    /// sweep of a later resolve ([`sweep`](Self::sweep)), so the table holds the unresolved
    /// operations and the records not yet durable, and no more.
    // shared-state-ok: the run's token table, which an operation's end and a gate's pass reach
    // on any thread; no operator reads it.
    outstanding: Mutex<Outstanding>,
}

impl Recorder {
    pub(super) fn new(committer: Arc<CheckpointCommitter>) -> Self {
        Self {
            committer,
            next: AtomicU64::new(0),
            outstanding: Mutex::new(Outstanding::default()),
        }
    }

    fn outstanding(&self) -> MutexGuard<'_, Outstanding> {
        self.outstanding
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// Whether the committer has made the batch of `lsn` durable.
    fn durable(&self, lsn: Lsn) -> bool {
        self.committer
            .durable_through()
            .is_some_and(|durable| lsn <= durable)
    }

    /// A new token, entered unresolved.
    fn token(&self) -> u64 {
        let mut outstanding = self.outstanding();
        let token = self.next.fetch_add(1, Ordering::SeqCst);
        outstanding.tokens.insert(token, None);
        token
    }

    /// Resolve `token` to `lsn`, the record that covers its operation's releases, `None` where
    /// that is the record the run started from.
    fn resolve(&self, token: u64, lsn: Option<Lsn>) {
        let mut outstanding = self.outstanding();
        let entry = outstanding.tokens.remove(&token);
        debug_assert!(
            entry == Some(None),
            "a token resolves once, from unresolved: token {token}"
        );
        if let Some(lsn) = lsn.filter(|lsn| !self.durable(*lsn)) {
            outstanding.tokens.insert(token, Some(lsn));
        }
        self.sweep(&mut outstanding);
    }

    /// Drop every entry whose LSN is durable, once the table has doubled since the last sweep,
    /// so a token that no gate looks up leaves too, at a cost amortized over the resolves.
    fn sweep(&self, outstanding: &mut Outstanding) {
        if outstanding.tokens.len() < (2 * outstanding.swept).max(SWEEP_AT_LEAST) {
            return;
        }
        let durable = self.committer.durable_through();
        outstanding
            .tokens
            .retain(|_, lsn| lsn.is_none_or(|lsn| durable.is_none_or(|durable| lsn > durable)));
        outstanding.swept = outstanding.tokens.len();
    }

    /// How many tokens the table holds.
    #[cfg(test)]
    fn outstanding_len(&self) -> usize {
        self.outstanding().tokens.len()
    }

    /// A token that durable records cover already: a holder's release onward, once its gate passes
    /// on what a durable record covers, which recovery replays through the holder.
    pub(super) fn covered_token(&self) -> u64 {
        let token = self.token();
        self.resolve(token, None);
        token
    }

    /// Whether the release tagged `token` is covered by a durable record: `None` while the
    /// operation has not resolved it.
    pub(crate) fn covered(&self, token: u64) -> Option<bool> {
        let mut outstanding = self.outstanding();
        let Some(&lsn) = outstanding.tokens.get(&token) else {
            debug_assert!(
                token < self.next.load(Ordering::SeqCst),
                "a token absent from the table was minted and is covered: token {token}"
            );
            return Some(true);
        };
        let durable = self.durable(lsn?);
        if durable {
            outstanding.tokens.remove(&token);
        }
        Some(durable)
    }

    /// Write `batch`, answering its LSN, or `None` where the committer refuses it. The committer
    /// keeps the refusal for the run ([`CheckpointCommitter::failure`]) and refuses every later
    /// write, and the caller leaves its tokens unresolved, so no gate passes on a release the batch
    /// would have covered.
    fn write(&self, batch: Batch) -> Option<Lsn> {
        self.committer.write(batch).ok()
    }

    /// The refusal that stopped the run's writes, where one did.
    pub(super) fn failure(&self) -> Option<CheckpointError> {
        self.committer.failure()
    }

    /// Whether the committer can still pass a release on ([`CheckpointCommitter::settling`]).
    pub(super) fn settling(&self) -> bool {
        self.committer.settling()
    }
}

/// The table of [`Recorder::outstanding`].
#[derive(Default)]
struct Outstanding {
    /// Per token, `None` while unresolved, and the LSN of its covering record once resolved.
    tokens: HashMap<u64, Option<Lsn>>,
    /// How many tokens the table held after its last sweep.
    swept: usize,
}

/// The table size below which a resolve sweeps nothing.
const SWEEP_AT_LEAST: usize = 64;

/// A breaker's or a root's link to its durable run: its key, and what its latest record holds.
pub(crate) struct Capture {
    recorder: Arc<Recorder>,
    key: usize,
    of: Of,
    // shared-state-ok: the latest record, which every copy of this breaker reads and replaces
    // under this lock, so copies and writes of one key are in one order.
    last: Mutex<Last>,
    /// The group of the store this breaker sits beneath, or that it is, set once at the run's
    /// start ([`join`](Self::join)).
    // shared-state-ok: written once at the run's start and read after; what crosses it is the
    // group's handle on its members' captures, never a tile.
    group: OnceLock<Group>,
    /// Whether something may have changed the breaker's record since a group's copy last read
    /// it ([`touch`](Self::touch)). A group's copy skips a member reached through a shared handle
    /// whose flag is clear ([`copy_group`]).
    touched: AtomicBool,
    /// How many operations on the breaker are in flight: [`begin`] counts one up, and its end
    /// counts it down. A copy holds this lock and finds no operation in flight, so no operation
    /// on the breaker is half done during the copy and none begins until it ends.
    // shared-state-ok: the durable run's count of operations on this breaker, which begins and
    // ends reach on any thread; no operator reads it.
    operations: Mutex<usize>,
}

/// A store's group: the store and the breakers beneath it down to the next store, whose records
/// are written together, so a crash keeps all of them as of one moment or none. A transaction's
/// store counts the proposals of each writer it has attempted, and a writer's record older than
/// the store's would number a recovered proposal below that count.
///
/// An operation on a member resolves through the group: its token waits on the head
/// ([`Last::deferred`]) until the store's next borrow ends ([`Operation::end_group`]) or a pass
/// after a commit retries the copy ([`Capture::retry`]).
struct Group {
    store: Weak<crate::interpreter::tile_operators::Store>,
    /// The store's capture, `None` on the store's own.
    head: Option<Arc<Capture>>,
}

enum Of {
    /// A breaker.
    Breaker { identity: Identity },
    /// A sink, by the root it pulls, and whether a run handed its `main` output the terminal
    /// answer: the recorded value at the start, set by the `SinkBreaker` as it hands it.
    Sink { handed_terminal: AtomicBool },
}

struct Last {
    record: Recorded,
    /// The LSN of the latest record, `None` where it is the state the run started from.
    lsn: Option<Lsn>,
    /// Tokens of operations whose copy was deferred, which the next copy resolves.
    deferred: Vec<u64>,
    /// Whether a group's copy has taken `deferred` and not yet written its record or put the
    /// tokens back ([`Operation::end_group`]). The latest record then misses changes that
    /// `deferred` no longer shows.
    copying: bool,
}

#[derive(PartialEq)]
enum Recorded {
    Breaker {
        released: Vec<TileGuard>,
        state: Vec<u8>,
    },
    Sink(SinkRecord),
}

impl Capture {
    /// The capture of the breaker at `key`, whose latest record holds `released` and `state`.
    pub(super) fn breaker(
        recorder: &Arc<Recorder>,
        key: usize,
        identity: Identity,
        released: Vec<TileGuard>,
        state: Vec<u8>,
    ) -> Arc<Self> {
        Arc::new(Self {
            recorder: recorder.clone(),
            key,
            of: Of::Breaker { identity },
            last: Mutex::new(Last {
                record: Recorded::Breaker { released, state },
                lsn: None,
                deferred: Vec::new(),
                copying: false,
            }),
            group: OnceLock::new(),
            touched: AtomicBool::new(true),
            operations: Mutex::new(0),
        })
    }

    /// The capture of the root at `key`, whose latest record is `record`.
    pub(super) fn sink(recorder: &Arc<Recorder>, key: usize, record: SinkRecord) -> Arc<Self> {
        Arc::new(Self {
            recorder: recorder.clone(),
            key,
            of: Of::Sink {
                handed_terminal: AtomicBool::new(record.handed_terminal),
            },
            last: Mutex::new(Last {
                record: Recorded::Sink(record),
                lsn: None,
                deferred: Vec::new(),
                copying: false,
            }),
            group: OnceLock::new(),
            touched: AtomicBool::new(true),
            operations: Mutex::new(0),
        })
    }

    /// Join the group of `store`, whose capture is `head`, `None` where this is the store's own.
    pub(super) fn join(&self, store: &StoreCell, head: Option<Arc<Capture>>) {
        let joined = self.group.set(Group {
            store: Arc::downgrade(store),
            head,
        });
        assert!(joined.is_ok(), "a breaker joins one group, once");
    }

    /// Mark that the breaker's record may differ from its latest copy. A caller touches the
    /// breaker after a change it makes, or while it holds the breaker, so that a group's copy that
    /// clears the flag ([`copy_group`]) either reads the change or leaves the flag set.
    pub(crate) fn touch(&self) {
        // Every breaker handle acquisition touches, so a load that finds the flag set keeps the
        // flag's cache line shared instead of writing it on each acquisition.
        if !self.touched.load(Ordering::SeqCst) {
            self.touched.store(true, Ordering::SeqCst);
        }
    }

    /// Whether this breaker is `head`, the store at the head of a group, or a member of its group.
    /// A breaker beneath the store that the walk reached first from elsewhere is in no group or
    /// in another, and its own operations copy it.
    fn in_group_of(self: &Arc<Self>, head: &Arc<Capture>) -> bool {
        Arc::ptr_eq(self, head)
            || self
                .group
                .get()
                .and_then(|group| group.head.as_ref())
                .is_some_and(|of| Arc::ptr_eq(of, head))
    }

    fn last(&self) -> MutexGuard<'_, Last> {
        self.last.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Whether this is a store's capture: the head of its group.
    fn is_store(&self) -> bool {
        self.group.get().is_some_and(|group| group.head.is_none())
    }

    fn operations(&self) -> MutexGuard<'_, usize> {
        self.operations
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// Whether an operation's copy of this breaker waits for a retry.
    pub(crate) fn deferred(&self) -> bool {
        !self.last().deferred.is_empty()
    }

    /// Wait until a durable record holds every change made before the call. Answers `false`
    /// without waiting where an operation's copy is deferred, or a group's copy has taken the
    /// deferred tokens and not finished: the latest record then misses that operation's change,
    /// and the caller ends another operation on the breaker to copy it.
    /// Answers the committer's refusal where it has refused a write and the latest record is not
    /// durable.
    pub(crate) fn wait_durable(&self) -> Result<bool, CheckpointError> {
        let lsn = {
            let last = self.last();
            if !last.deferred.is_empty() || last.copying {
                return Ok(false);
            }
            last.lsn
        };
        match lsn {
            // The committer answers a durable record first, and its refusal only where the record
            // is not durable.
            Some(lsn) => self.recorder.committer.wait_durable(lsn)?,
            None => {
                if let Some(failed) = self.recorder.failure() {
                    return Err(failed);
                }
            }
        }
        Ok(true)
    }

    /// Retry the copy of this store's group that an operation deferred: the pass after a commit
    /// does, holding nothing else. A store's copy is its group's, which a borrow of the store ends
    /// with, and a copy that still finds a member busy waits for the next pass. Only a group defers
    /// past the end of every operation: a breaker in no group is copied by the last operation on it
    /// to end ([`Operation::end`]).
    pub(super) fn retry(self: &Arc<Self>) {
        let Some(group) = self.group.get() else {
            return;
        };
        debug_assert!(
            group.head.is_none(),
            "a member of a store's group defers to the store, never to itself"
        );
        if let Some(store) = group.store.upgrade() {
            drop(store.try_write());
        }
    }

    /// Whether this breaker heads a store's group and the store has dropped, so no borrow or
    /// retry copies the group again ([`retry`](Self::retry)).
    pub(super) fn store_dropped(&self) -> bool {
        self.group
            .get()
            .is_some_and(|group| group.store.strong_count() == 0)
    }

    /// The copy of the root, from what its producer has released.
    fn sink_record(&self, producer: &dyn TileProducer) -> SinkRecord {
        SinkRecord {
            released: producer.obsolete_guard(),
            handed_terminal: self.handed_terminal(),
        }
    }

    /// Whether a run handed the root's `main` output its terminal answer, this one or the one its
    /// record is of.
    ///
    /// # Panics
    ///
    /// Where this is a breaker's capture.
    pub(crate) fn handed_terminal(&self) -> bool {
        let Of::Sink { handed_terminal } = &self.of else {
            unreachable!("only a root's capture records a terminal answer")
        };
        handed_terminal.load(Ordering::SeqCst)
    }

    /// Record that the run handed the root's `main` output its terminal answer. The root's next
    /// copy holds it.
    ///
    /// # Panics
    ///
    /// Where this is a breaker's capture.
    pub(crate) fn hand_terminal(&self) {
        let Of::Sink { handed_terminal } = &self.of else {
            unreachable!("only a root's capture records a terminal answer")
        };
        handed_terminal.store(true, Ordering::SeqCst);
    }

    /// Write the `copies` that differ from their breakers' latest records as one batch, and
    /// resolve `tokens` to the batch's LSN, or to an unchanged breaker's latest LSN. A copy
    /// of `None` is a group member that [`copy_group`] found unchanged without copying it. With
    /// [`Drain::Deferred`], resolve every deferred token of those breakers too: the caller holds
    /// the one copied breaker exclusively from its copy through this call, so a token deferred on
    /// it before this call rests on a change the copy holds. A group's copy releases each member
    /// as it copies it, so it names its tokens instead ([`Operation::end_group`]).
    fn write_copies(
        &self,
        copies: Vec<(Arc<Capture>, Option<Recorded>)>,
        tokens: Vec<u64>,
        drain: Drain,
    ) {
        let captures: Vec<Arc<Capture>> =
            copies.iter().map(|(capture, _)| capture.clone()).collect();
        debug_assert!(
            captures
                .iter()
                .enumerate()
                .all(|(at, capture)| captures[..at]
                    .iter()
                    .all(|seen| !Arc::ptr_eq(seen, capture))),
            "a batch copies each breaker once"
        );
        let mut lasts: Vec<MutexGuard<'_, Last>> =
            captures.iter().map(|capture| capture.last()).collect();
        let mut batch = Vec::new();
        let mut changed = Vec::new();
        let mut covering = None;
        for (at, (capture, record)) in copies.into_iter().enumerate() {
            let Some(record) = record.filter(|record| lasts[at].record != *record) else {
                covering = covering.max(lasts[at].lsn);
                continue;
            };
            let (Of::Breaker { identity, .. }, Recorded::Breaker { released, state }) =
                (&capture.of, &record)
            else {
                unreachable!("a breaker's capture copies a breaker")
            };
            batch.push((
                CheckpointKey::Breaker(capture.key),
                encode(
                    "a breaker record",
                    &BreakerRecord {
                        identity: identity.clone(),
                        state: state.clone(),
                        released: released.clone(),
                    },
                ),
            ));
            changed.push((at, record));
        }
        if !batch.is_empty() {
            let Some(lsn) = self.recorder.write(batch) else {
                return;
            };
            for (at, record) in changed {
                lasts[at].record = record;
                lasts[at].lsn = Some(lsn);
            }
            covering = covering.max(Some(lsn));
        }
        if drain == Drain::Deferred {
            for last in &mut lasts {
                for deferred in std::mem::take(&mut last.deferred) {
                    self.recorder.resolve(deferred, covering.max(last.lsn));
                }
            }
        }
        for token in tokens {
            self.recorder.resolve(token, covering);
        }
    }
}

/// Which tokens [`Capture::write_copies`] resolves besides the ones it is given.
#[derive(PartialEq)]
enum Drain {
    /// Every token deferred on a copied breaker.
    Deferred,
    /// None.
    Given,
}

/// `breaker`'s issued releases and then its state. A breaker releases a region only once its
/// state holds what it needs of it, so a state copied after the releases covers them.
fn copy(breaker: &dyn BreakingProducer) -> Recorded {
    let released = inputs_of(breaker);
    let state = breaker.checkpoint();
    Recorded::Breaker { released, state }
}

/// An entry of the operations running on a thread ([`OPERATIONS`]).
enum Entry {
    /// An operation, from [`begin`] to its end.
    Operation(u64),
    /// The tokens of every operation a release rests on, while [`as_issued`] applies it: none
    /// for an issuer outside every operation.
    Issued(Vec<u64>),
}

impl Entry {
    fn tokens(&self) -> Vec<u64> {
        match self {
            Entry::Operation(token) => vec![*token],
            Entry::Issued(tokens) => tokens.clone(),
        }
    }
}

// shared-state-ok: the tokens of the operations running on this thread, which a release issued
// inside one reads to tag what the gate holds. The release paths take no context parameter to
// carry them; what crosses it is operation tokens, never a tile.
thread_local! {
    // shared-state-ok: the stack itself, for the reason on the macro above.
    /// The operations running on this thread, innermost last.
    static OPERATIONS: RefCell<Vec<Entry>> = const { RefCell::new(Vec::new()) };
}

/// The tokens a release a gate holds now rests on: those of the innermost entry on this thread.
/// Empty outside every operation.
pub(crate) fn current() -> Vec<u64> {
    OPERATIONS.with(|operations| {
        operations
            .borrow()
            .last()
            .map(Entry::tokens)
            .unwrap_or_default()
    })
}

/// Run `f` as the operations `tokens` name, whose releases what `f` applies rests on. A store
/// applies a release queued while it was borrowed under the tokens it was issued with, and a
/// fan-out releases its input under the tokens of every slot's latest release.
pub(crate) fn as_issued<R>(tokens: Vec<u64>, f: impl FnOnce() -> R) -> R {
    /// Pops the entry `as_issued` pushed, an unwind out of `f` included.
    struct Issued;
    impl Drop for Issued {
        fn drop(&mut self) {
            OPERATIONS.with(|operations| {
                let popped = operations.borrow_mut().pop();
                debug_assert!(
                    matches!(popped, Some(Entry::Issued(_))),
                    "the entry `as_issued` pushed is innermost when it returns"
                );
            });
        }
    }
    OPERATIONS.with(|operations| operations.borrow_mut().push(Entry::Issued(tokens)));
    let _issued = Issued;
    f()
}

/// An operation on a breaker or a root of a durable run, from [`begin`] to one of its ends.
#[must_use]
pub(crate) struct Operation {
    capture: Arc<Capture>,
    token: u64,
    ended: bool,
}

/// Begin an operation on `producer`, where a durable run captures it. A breaker's operation
/// counts itself in flight ([`Capture::operations`]), waiting while a copy of the breaker runs,
/// and touches the breaker ([`Capture::touch`]). A store's borrow is an operation that may use
/// nothing, so it leaves the touch to each use of the borrow (`StoreBorrow`).
pub(crate) fn begin(producer: &dyn TileProducer) -> Option<Operation> {
    let capture = producer.base().capture.get()?.clone();
    if let Of::Breaker { .. } = capture.of {
        *capture.operations() += 1;
        if !capture.is_store() {
            capture.touch();
        }
    }
    let token = capture.recorder.token();
    OPERATIONS.with(|operations| operations.borrow_mut().push(Entry::Operation(token)));
    Some(Operation {
        capture,
        token,
        ended: false,
    })
}

/// End `operation`, an operation on the breaker whose producer is `breaker` ([`Operation::end`]).
/// The provided wrappers on [`Breaker`](crate::interpreter::tile_operators::Breaker) end their
/// operations here.
pub(crate) fn end(operation: Option<Operation>, breaker: Option<&dyn BreakingProducer>) {
    if let Some(operation) = operation {
        operation.end(breaker.expect("a captured breaker is a producer"));
    }
}

impl Operation {
    /// Take the operation off its thread's stack, and, on a breaker, out of the operations in
    /// flight. Answers the count's lock with the operation counted out, held for a copy where none
    /// is left in flight, and `None` on a root.
    fn pop(&mut self) -> Option<MutexGuard<'_, usize>> {
        self.pop_thread();
        let Of::Breaker { .. } = self.capture.of else {
            return None;
        };
        let mut operations = self.capture.operations();
        *operations -= 1;
        Some(operations)
    }

    fn pop_thread(&mut self) {
        self.ended = true;
        OPERATIONS.with(|operations| {
            let mut operations = operations.borrow_mut();
            let at = operations
                .iter()
                .rposition(|entry| matches!(entry, Entry::Operation(token) if *token == self.token))
                .expect("an operation ends on the thread that began it");
            operations.remove(at);
        });
    }

    /// Leave `token`, of an operation on the breaker `capture` captures, to the group's next copy,
    /// where the breaker is in a store's group. Answers whether it did. An operation on the store
    /// itself runs inside a borrow of it, whose end copies the group.
    fn defer_to_group(capture: &Arc<Capture>, token: u64) -> bool {
        let Some(group) = capture.group.get() else {
            return false;
        };
        group
            .head
            .as_ref()
            .unwrap_or(capture)
            .last()
            .deferred
            .push(token);
        true
    }

    /// End the operation on `breaker`. Where it was the last operation on the breaker in flight,
    /// copy the breaker while holding the count's lock, and resolve every token left on it. Where
    /// others are in flight, leave the token on the breaker for the copy the last of them takes.
    /// A member of a store's group leaves its token with the store instead.
    pub(crate) fn end(mut self, breaker: &dyn BreakingProducer) {
        let token = self.token;
        let capture = self.capture.clone();
        let operations = self.pop();
        capture.touch();
        if Self::defer_to_group(&capture, token) {
            // No other thread holds the member during the store's copy only once the count is
            // zero, which the group's copy checks without waiting. A gate holds a release resting
            // on the token until then, and a transaction drive's superseded rows wait behind
            // such gates.
            drop(operations);
            if let Some(store) = capture.group.get().and_then(|group| group.store.upgrade()) {
                drop(store.try_write());
            }
            return;
        }
        if operations.as_ref().is_some_and(|in_flight| **in_flight > 0) {
            capture.last().deferred.push(token);
            return;
        }
        // The count's lock stays held through the copy, so no operation begins during it.
        capture.write_copies(
            vec![(capture.clone(), Some(copy(breaker)))],
            vec![token],
            Drain::Deferred,
        );
        drop(operations);
    }

    /// End the operation on a store, which the caller borrows: copy the store's group as one
    /// batch, and resolve the operation and every member operation that waits on the group.
    /// Where a member is held elsewhere, the copy waits for the next borrow or the next pass.
    ///
    /// The waiting tokens are taken before the copies: a member's operation leaves its token
    /// after the change it made, so a copy taken after the token was left holds the change.
    pub(crate) fn end_group(mut self, store: &dyn TileProducer) {
        // The borrow holds the store exclusively, so no operation on it begins before the copy.
        drop(self.pop());
        debug_assert!(
            self.capture
                .group
                .get()
                .is_some_and(|group| group.head.is_none()),
            "a borrow ends an operation on the store at the head of its group"
        );
        let mut tokens = {
            let mut last = self.capture.last();
            last.copying = true;
            std::mem::take(&mut last.deferred)
        };
        tokens.push(self.token);
        let mut group = Vec::new();
        if copy_group(store, &self.capture, &mut group, true) {
            self.capture.write_copies(group, tokens, Drain::Given);
        } else {
            // The copies are discarded. An entry with a copy may be one whose flag this copy
            // cleared, so its flag is set again. An entry without a copy kept its record, which
            // its clear flag still describes.
            for (capture, record) in &group {
                if record.is_some() {
                    capture.touch();
                }
            }
            self.capture.last().deferred.extend(tokens);
        }
        self.capture.last().copying = false;
    }

    /// End the operation on a root, whose producer is `producer`.
    pub(crate) fn end_root(mut self, producer: &dyn TileProducer) {
        self.pop_thread();
        // The copy is taken under the lock its write holds, so concurrent consumes of the root
        // write their copies in the order they took them, and the latest record is the latest
        // copy: what a root released only grows.
        let mut last = self.capture.last();
        debug_assert!(
            last.deferred.is_empty(),
            "a root's operations end with a copy, never deferring it"
        );
        let record = self.capture.sink_record(producer);
        let recorded = Recorded::Sink(record);
        if last.record != recorded {
            let (Recorded::Sink(record), Recorded::Sink(before)) = (&recorded, &last.record) else {
                unreachable!("a root's capture records a root")
            };
            debug_assert!(
                record.released.subsumes(&before.released),
                "a root's release only grows: {:?} after {:?}",
                record.released,
                before.released
            );
            let Some(lsn) = self.capture.recorder.write(vec![(
                CheckpointKey::Sink(self.capture.key),
                encode("a sink record", record),
            )]) else {
                return;
            };
            last.record = recorded;
            last.lsn = Some(lsn);
        }
        self.capture.recorder.resolve(self.token, last.lsn);
    }
}

impl Drop for Operation {
    /// An operation a panic cuts short leaves its token unresolved, so a gate holds its releases.
    fn drop(&mut self) {
        if !self.ended {
            drop(self.pop());
        }
    }
}

/// Copy every breaker beneath `producer` with a capture, `producer` included, down to the next
/// store: a store's group. It takes every lock without waiting
/// ([`TileProducer::try_visit_input_producers`]), since it runs inside operations that hold other
/// locks, and answers `false` where one is held elsewhere or a member has an operation in flight
/// ([`Capture::operations`]), having copied part of the group.
///
/// `shared` says whether `producer` is reached through a handle of its own: the store's borrow, or
/// a shared breaker's handle, whose every call is an operation. A member reached that way whose
/// [`Capture::touched`] flag is clear is entered as `None`, unchanged, without a copy. A member
/// that some other producer owns is copied every time: that owner's operations and the pulls
/// through a fan-out above it reach it with no operation of its own.
fn copy_group(
    producer: &dyn TileProducer,
    head: &Arc<Capture>,
    group: &mut Vec<(Arc<Capture>, Option<Recorded>)>,
    shared: bool,
) -> bool {
    if producer.recurrence_of().is_some() || producer.store_read().is_some() {
        return true;
    }
    if let Some(handle) = producer.shared_breaker() {
        return copy_group(&**handle, head, group, true);
    }
    if let Some(breaker) = producer.as_breaking()
        && let Some(capture) = breaker.base().capture.get().cloned()
        && capture.in_group_of(head)
    {
        if group.iter().any(|(seen, _)| Arc::ptr_eq(seen, &capture)) {
            return true;
        }
        let Ok(operations) = capture.operations.try_lock() else {
            return false;
        };
        if *operations > 0 {
            return false;
        }
        // Cleared while no operation on the breaker is in flight and none can begin: a change
        // made before it is in the copy, and one made after it touches the breaker again.
        let touched = capture.touched.swap(false, Ordering::SeqCst);
        let record = if touched || !shared {
            Some(copy(breaker))
        } else {
            #[cfg(debug_assertions)]
            verify_untouched(&capture, breaker);
            None
        };
        drop(operations);
        group.push((capture, record));
    }
    let mut complete = true;
    complete &= producer.try_visit_input_producers(&mut |_, input| {
        complete &= copy_group(input, head, group, false);
    });
    complete
}

/// In a debug build, check that a fresh copy of each member the group's copy skips equals its
/// latest record. A change that reaches a member without touching it fails here, at the end of the
/// next borrow of the member's store.
#[cfg(debug_assertions)]
fn verify_untouched(capture: &Capture, breaker: &dyn BreakingProducer) {
    let fresh = Recorded::Breaker {
        released: inputs_of(breaker),
        state: breaker.checkpoint(),
    };
    assert!(
        capture.last().record == fresh,
        "an untouched member's copy is its latest record: {}",
        breaker.name()
    );
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicU64, Ordering};

    use super::{Capture, Recorded, Recorder, as_issued, current};
    use crate::interpreter::dispatcher::BreakerHandle;
    use crate::interpreter::durability::{CheckpointCommitter, Forwarder, Passed, identity_of};
    use crate::interpreter::tile_operators::test_helpers::two_levels_of_ints;
    use crate::interpreter::tile_operators::{
        Breaker, BreakingProducer, Checkpointed, InputId, ProducerBase, Store, StoreCell,
        TileProducer, impl_producer_base, share_breaker,
    };
    use crate::interpreter::{Tile, TileGuard, Tiling};

    /// A breaker whose state is one number, which the test changes while it holds the breaker,
    /// over the inputs it owns.
    struct Counter {
        base: ProducerBase,
        value: Arc<AtomicU64>,
        inputs: Vec<Box<dyn TileProducer>>,
    }

    impl Counter {
        fn over(inputs: Vec<Box<dyn TileProducer>>) -> Self {
            let (_, tiling) = two_levels_of_ints();
            Self {
                base: ProducerBase::unowned(Counter::alloc_id(), &tiling),
                value: Arc::default(),
                inputs,
            }
        }
    }

    impl TileProducer for Counter {
        impl_producer_base!();

        fn get_impl(&self, _: TileGuard) -> Tile {
            self.tiling().empty_tile()
        }

        fn release_impl(&self, _: TileGuard) {}

        fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
            for input in &self.inputs {
                visit("input", &**input);
            }
        }

        fn as_breaking(&self) -> Option<&dyn BreakingProducer> {
            Some(self)
        }
    }

    impl Breaker for Counter {
        fn consume_impl(&self, _: InputId, _: TileGuard) {}

        fn input_tiling(&self, _: InputId) -> Tiling {
            self.tiling().clone()
        }

        fn input_released(&self, _: InputId) -> TileGuard {
            self.tiling().universal_guard()
        }

        fn as_producer(&self) -> Option<&dyn BreakingProducer> {
            Some(self)
        }
    }

    impl BreakingProducer for Counter {
        fn complete(&self) -> TileGuard {
            self.tiling().empty_guard()
        }

        fn morsels(&self, guard: &TileGuard, _: usize) -> Vec<TileGuard> {
            vec![guard.clone()]
        }
    }

    impl Checkpointed for Counter {
        fn checkpoint(&self) -> Vec<u8> {
            self.value.load(Ordering::SeqCst).to_le_bytes().to_vec()
        }

        fn restore(&self, _state: &[u8]) {
            unreachable!("no durable run restores a test breaker")
        }
    }

    /// A store over `members` counters, each behind its own handle, captured as one group of a
    /// durable run, with the handles in input order.
    struct Group {
        committer: Arc<CheckpointCommitter>,
        recorder: Arc<Recorder>,
        cell: StoreCell,
        handles: Vec<BreakerHandle>,
        values: Vec<Arc<AtomicU64>>,
    }

    impl Group {
        fn of(members: usize) -> Self {
            let (committer, recorder) = recorder();
            let recorder = Arc::new(recorder);
            let mut handles = Vec::new();
            let mut values = Vec::new();
            let readers = (0..members)
                .map(|_| {
                    let member = Counter::over(Vec::new());
                    values.push(member.value.clone());
                    let reader = share_breaker(member);
                    handles.push(
                        reader
                            .shared_breaker()
                            .cloned()
                            .expect("the reader shares its breaker"),
                    );
                    reader
                })
                .collect();
            let cell = Store::cell(Box::new(Counter::over(readers)));
            let head = {
                let borrow = cell.read();
                let store = borrow.untouched();
                let head = capture(&recorder, 0, store.as_breaking().unwrap());
                head.join(&cell, None);
                assert!(store.base().capture.set(head.clone()).is_ok());
                head
            };
            for (at, handle) in handles.iter().enumerate() {
                let capture = capture(&recorder, at + 1, &**handle);
                capture.join(&cell, Some(head.clone()));
                assert!(handle.base().capture.set(capture).is_ok());
            }
            // The captures start touched; the first borrow's end copies them all.
            drop(cell.write());
            committer.flush();
            Self {
                committer,
                recorder,
                cell,
                handles,
                values,
            }
        }

        /// The capture of member `at`.
        fn member(&self, at: usize) -> Arc<Capture> {
            self.handles[at].base().capture.get().cloned().unwrap()
        }

        /// Add one to member `at`'s state and touch it, as a call on the breaker outside an
        /// operation would.
        fn bump(&self, at: usize) {
            self.values[at].fetch_add(1, Ordering::SeqCst);
            self.member(at).touch();
        }

        /// The token of a borrow of the store that ends having used nothing.
        fn idle_borrow(&self) -> u64 {
            let borrow = self.cell.write();
            let token = *current().last().expect("a borrow runs as an operation");
            drop(borrow);
            token
        }
    }

    fn capture(
        recorder: &Arc<Recorder>,
        key: usize,
        breaker: &dyn BreakingProducer,
    ) -> Arc<Capture> {
        Capture::breaker(
            recorder,
            key,
            identity_of(breaker),
            super::inputs_of(breaker),
            breaker.checkpoint(),
        )
    }

    /// The state member `at`'s latest record holds.
    fn recorded(group: &Group, at: usize) -> u64 {
        let capture = group.member(at);
        let Recorded::Breaker { state, .. } = &capture.last().record else {
            unreachable!("a member's record is a breaker's")
        };
        u64::from_le_bytes(state.as_slice().try_into().unwrap())
    }

    fn recorder() -> (Arc<CheckpointCommitter>, Recorder) {
        let committer = Arc::new(CheckpointCommitter::in_memory());
        committer
            .open(0)
            .expect("a committer over empty storage opens");
        (committer.clone(), Recorder::new(committer))
    }

    #[test]
    fn a_covered_token_waits_for_its_lsn_to_be_durable() {
        let (committer, recorder) = recorder();
        let lsn = recorder
            .write(vec![(super::CheckpointKey::Sink(0), vec![0])])
            .expect("the committer takes the write");
        let token = recorder.token();
        assert_eq!(recorder.covered(token), None, "an unresolved token");
        recorder.resolve(token, Some(lsn));
        assert_eq!(recorder.covered(token), Some(false));
        committer.flush();
        assert_eq!(recorder.covered(token), Some(true));
        assert_eq!(
            recorder.covered(recorder.covered_token()),
            Some(true),
            "a token resolved to the start state is covered at once"
        );
    }

    /// Many operations, most of whose tokens no gate looks up, leave the table holding only what
    /// is not durable yet.
    #[test]
    fn the_token_table_holds_only_what_is_not_durable() {
        let group = Group::of(1);
        let mut first = None;
        for round in 0..10_000 {
            group.bump(0);
            let token = group.idle_borrow();
            first.get_or_insert(token);
            if round % 16 == 0 {
                group.committer.flush();
            }
            assert!(
                group.recorder.outstanding_len() <= 2 * super::SWEEP_AT_LEAST,
                "round {round}: {} tokens outstanding",
                group.recorder.outstanding_len()
            );
        }
        group.committer.flush();
        let first = first.expect("a borrow ran");
        assert_eq!(
            group.recorder.covered(first),
            Some(true),
            "a token that left the table is covered"
        );
        let unresolved = group.recorder.token();
        assert_eq!(
            group.recorder.covered(unresolved),
            None,
            "an unresolved token stays until it resolves"
        );
    }

    #[test]
    fn an_issued_entry_unwinds_and_names_its_tokens() {
        assert!(current().is_empty(), "no operation runs outside one");
        as_issued(vec![3, 4], || {
            assert_eq!(current(), vec![3, 4]);
            as_issued(vec![5], || assert_eq!(current(), vec![5]));
            assert_eq!(current(), vec![3, 4], "the inner entry is gone");
        });
        let unwound = std::panic::catch_unwind(|| as_issued(vec![6], || panic!("cut short")));
        assert!(unwound.is_err());
        assert!(current().is_empty(), "an unwind pops the entry");
    }

    #[test]
    fn a_borrow_that_touches_no_member_writes_nothing_and_resolves_its_token() {
        let group = Group::of(1);
        group.bump(0);
        drop(group.cell.write());
        assert_eq!(
            group.committer.uncommitted(),
            1,
            "the touched member's change is one batch"
        );
        group.committer.flush();
        let token = group.idle_borrow();
        assert_eq!(
            group.committer.uncommitted(),
            0,
            "an untouched group writes no batch"
        );
        assert_eq!(
            group.recorder.covered(token),
            Some(true),
            "the token resolves to the member's latest, durable LSN"
        );
    }

    #[test]
    fn a_change_through_a_handle_between_borrows_is_written_at_the_next_end() {
        let group = Group::of(1);
        group.idle_borrow();
        assert_eq!(recorded(&group, 0), 0);
        group.bump(0);
        group.idle_borrow();
        assert_eq!(recorded(&group, 0), 1);
        assert_eq!(group.committer.uncommitted(), 1);
    }

    /// A counter in no store's group, captured at key 0 of a durable run over `recorder`.
    fn lone_counter(recorder: &Arc<Recorder>) -> (Counter, Arc<Capture>) {
        let counter = Counter::over(Vec::new());
        let capture = capture(recorder, 0, &counter);
        assert!(counter.base().capture.set(capture.clone()).is_ok());
        (counter, capture)
    }

    /// Every order of `0..count`.
    fn orders(count: usize) -> Vec<Vec<usize>> {
        if count == 0 {
            return vec![Vec::new()];
        }
        let mut all = Vec::new();
        for order in orders(count - 1) {
            for at in 0..=order.len() {
                let mut longer = order.clone();
                longer.insert(at, count - 1);
                all.push(longer);
            }
        }
        all
    }

    /// Operations on one breaker that run beside each other and end in any order leave the copy to
    /// the last of them to end, which copies the breaker once and resolves every token.
    #[test]
    fn operations_ending_in_any_order_copy_their_breaker_once_at_the_last_end() {
        for count in [2, 3] {
            for order in orders(count) {
                let (committer, recorder) = recorder();
                let recorder = Arc::new(recorder);
                let (counter, capture) = lone_counter(&recorder);
                let mut operations: Vec<Option<super::Operation>> =
                    (0..count).map(|_| super::begin(&counter)).collect();
                let tokens: Vec<u64> = operations
                    .iter()
                    .map(|operation| operation.as_ref().expect("the run captures it").token)
                    .collect();
                counter.value.fetch_add(1, Ordering::SeqCst);
                for (ended, &at) in order.iter().enumerate() {
                    super::end(operations[at].take(), Some(&counter));
                    let last = ended + 1 == count;
                    assert_eq!(
                        capture.deferred(),
                        !last,
                        "order {order:?}: an end before the last leaves its token on the breaker"
                    );
                    assert_eq!(
                        committer.uncommitted(),
                        usize::from(last),
                        "order {order:?}: only the last end copies"
                    );
                    if !last {
                        assert_eq!(recorder.covered(tokens[at]), None, "order {order:?}");
                    }
                }
                committer.flush();
                for token in tokens {
                    assert_eq!(
                        recorder.covered(token),
                        Some(true),
                        "order {order:?}: the last end's copy covers token {token}"
                    );
                }
            }
        }
    }

    /// An operation that never reaches its end, as a panic leaves it, leaves its token unresolved,
    /// so a gate holds a release resting on it. It counts itself out of the operations in flight,
    /// so the next operation's end copies the breaker and resolves the tokens left on it.
    #[test]
    fn an_operation_cut_short_leaves_its_token_unresolved() {
        let (committer, recorder) = recorder();
        let recorder = Arc::new(recorder);
        let (counter, capture) = lone_counter(&recorder);
        let ended = super::begin(&counter).expect("the run captures the breaker");
        let cut_short = super::begin(&counter).expect("the run captures the breaker");
        let (ended_token, cut_short_token) = (ended.token, cut_short.token);
        counter.value.fetch_add(1, Ordering::SeqCst);
        super::end(Some(ended), Some(&counter));
        drop(cut_short);
        assert!(
            current().is_empty(),
            "an operation cut short leaves its thread's stack"
        );
        assert!(capture.deferred(), "no end has copied the breaker");
        assert_eq!(committer.uncommitted(), 0);
        let next = super::begin(&counter).expect("the run captures the breaker");
        let next_token = next.token;
        super::end(Some(next), Some(&counter));
        assert!(!capture.deferred(), "the next end copies the breaker");
        committer.flush();
        assert_eq!(recorder.covered(ended_token), Some(true));
        assert_eq!(recorder.covered(next_token), Some(true));
        assert_eq!(
            recorder.covered(cut_short_token),
            None,
            "the token of an operation cut short never resolves"
        );
    }

    /// A refused write leaves the latest record where it was and its tokens unresolved, so no gate
    /// passes on a release the batch would have covered. A batch the storage refuses at its commit
    /// never becomes durable, so the tokens resolved to it are never covered.
    #[test]
    fn a_refused_write_leaves_every_token_it_would_have_covered_held() {
        let group = Group::of(1);
        group
            .committer
            .another_process()
            .open(0)
            .expect("the same program opens again");
        group.bump(0);
        let refused_at_commit = group.idle_borrow();
        group.committer.flush();
        assert!(matches!(
            group.recorder.failure(),
            Some(super::CheckpointError::Fenced)
        ));
        assert_eq!(group.recorder.covered(refused_at_commit), Some(false));
        group.bump(0);
        let refused_at_write = group.idle_borrow();
        assert_eq!(
            group.recorder.covered(refused_at_write),
            None,
            "a token whose write is refused stays unresolved"
        );
    }

    /// A storage failure refuses the write that follows it, as a fence does.
    #[test]
    fn a_write_after_a_storage_failure_leaves_its_token_unresolved() {
        let committer = Arc::new(CheckpointCommitter::held(Arc::new(
            super::super::tests::FailsCommits,
        )));
        committer.open(0).expect("the storage opens");
        let recorder = Arc::new(Recorder::new(committer.clone()));
        let (counter, _capture) = lone_counter(&recorder);
        let first = super::begin(&counter).expect("the run captures the breaker");
        let failed_at_commit = first.token;
        counter.value.fetch_add(1, Ordering::SeqCst);
        super::end(Some(first), Some(&counter));
        committer.flush();
        assert!(matches!(
            recorder.failure(),
            Some(super::CheckpointError::Storage(_))
        ));
        assert_eq!(recorder.covered(failed_at_commit), Some(false));
        let second = super::begin(&counter).expect("the run captures the breaker");
        let refused_at_write = second.token;
        counter.value.fetch_add(1, Ordering::SeqCst);
        super::end(Some(second), Some(&counter));
        assert_eq!(recorder.covered(refused_at_write), None);
    }

    /// A wait for durability answers a record that became durable before the committer refused a
    /// write, and the refusal where the latest record is not durable: one the refusal left behind,
    /// or the state the run started from once a refusal stopped the records.
    #[test]
    fn a_wait_for_durability_answers_the_refusal_where_the_latest_record_is_not_durable() {
        let (committer, recorder) = recorder();
        let recorder = Arc::new(recorder);
        let counters: Vec<(Counter, Arc<Capture>)> = (0..3)
            .map(|key| {
                let counter = Counter::over(Vec::new());
                let capture = capture(&recorder, key, &counter);
                assert!(counter.base().capture.set(capture.clone()).is_ok());
                (counter, capture)
            })
            .collect();
        let change = |(counter, _): &(Counter, Arc<Capture>)| {
            let operation = super::begin(counter);
            counter.value.fetch_add(1, Ordering::SeqCst);
            super::end(operation, Some(counter));
        };
        change(&counters[0]);
        committer.flush();
        committer
            .another_process()
            .open(0)
            .expect("the same program opens again");
        change(&counters[1]);
        assert!(
            matches!(counters[0].1.wait_durable(), Ok(true)),
            "a record durable before the refusal stays durable"
        );
        assert!(matches!(
            counters[1].1.wait_durable(),
            Err(super::CheckpointError::Fenced)
        ));
        assert!(
            matches!(
                counters[2].1.wait_durable(),
                Err(super::CheckpointError::Fenced)
            ),
            "the start state is no durable record once the records stopped"
        );
    }

    /// A shared counter: its reader, its handle and its state.
    fn shared_counter() -> (Box<dyn TileProducer>, BreakerHandle, Arc<AtomicU64>) {
        let counter = Counter::over(Vec::new());
        let value = counter.value.clone();
        let reader = share_breaker(counter);
        let handle = reader
            .shared_breaker()
            .cloned()
            .expect("the reader shares its breaker");
        (reader, handle, value)
    }

    impl Group {
        /// A store over `inputs`, captured as one group of a durable run with the shared counters
        /// `members` beneath it, as [`Group::of`] captures its members, with its first copy
        /// durable.
        fn over(
            inputs: Vec<Box<dyn TileProducer>>,
            members: Vec<(BreakerHandle, Arc<AtomicU64>)>,
        ) -> Self {
            let (committer, recorder) = recorder();
            let recorder = Arc::new(recorder);
            let cell = Store::cell(Box::new(Counter::over(inputs)));
            let head = {
                let borrow = cell.read();
                let store = borrow.untouched();
                let head = capture(&recorder, 0, store.as_breaking().unwrap());
                head.join(&cell, None);
                assert!(store.base().capture.set(head.clone()).is_ok());
                head
            };
            let (handles, values): (Vec<_>, Vec<_>) = members.into_iter().unzip();
            for (at, handle) in handles.iter().enumerate() {
                let capture = capture(&recorder, at + 1, &**handle);
                capture.join(&cell, Some(head.clone()));
                assert!(handle.base().capture.set(capture).is_ok());
            }
            drop(cell.write());
            committer.flush();
            Self {
                committer,
                recorder,
                cell,
                handles,
                values,
            }
        }

        /// The store's capture, the head of the group, read through member 0 rather than a read
        /// of the store, whose end would copy the group.
        fn head(&self) -> Arc<Capture> {
            self.member(0)
                .group
                .get()
                .and_then(|group| group.head.clone())
                .expect("a member joins the store's group")
        }
    }

    /// A producer between a store and a member of its group, which a group's copy treats apart
    /// from a breaker.
    struct Edge {
        base: ProducerBase,
        kind: EdgeKind,
    }

    enum EdgeKind {
        /// A second reader of a shared breaker.
        Reads(BreakerHandle),
        /// A recurrence slot, which reads the store the copy came from.
        Recurrence(Box<dyn TileProducer>),
        /// A fan-out whose input another thread holds.
        Held(Box<dyn TileProducer>),
    }

    impl Edge {
        fn boxed(kind: EdgeKind) -> Box<dyn TileProducer> {
            let (_, tiling) = two_levels_of_ints();
            Box::new(Self {
                base: ProducerBase::unowned(Edge::alloc_id(), &tiling),
                kind,
            })
        }
    }

    impl TileProducer for Edge {
        impl_producer_base!();

        fn get_impl(&self, _: TileGuard) -> Tile {
            self.tiling().empty_tile()
        }

        fn release_impl(&self, _: TileGuard) {}

        fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
            match &self.kind {
                EdgeKind::Reads(handle) => visit("breaker", &**handle),
                EdgeKind::Recurrence(input) | EdgeKind::Held(input) => visit("input", &**input),
            }
        }

        fn try_visit_input_producers(
            &self,
            visit: &mut dyn FnMut(&str, &dyn TileProducer),
        ) -> bool {
            if matches!(self.kind, EdgeKind::Held(_)) {
                return false;
            }
            self.visit_input_producers(visit);
            true
        }

        fn shared_breaker(&self) -> Option<&BreakerHandle> {
            match &self.kind {
                EdgeKind::Reads(handle) => Some(handle),
                _ => None,
            }
        }

        fn recurrence_of(&self) -> Option<usize> {
            matches!(self.kind, EdgeKind::Recurrence(_)).then_some(0)
        }
    }

    /// A member that two paths beneath the store reach is copied once, and its change written.
    #[test]
    fn a_group_copies_a_member_reached_twice_once() {
        let (reader, handle, value) = shared_counter();
        let again = Edge::boxed(EdgeKind::Reads(handle.clone()));
        let group = Group::over(vec![reader, again], vec![(handle, value)]);
        group.bump(0);
        group.idle_borrow();
        assert_eq!(recorded(&group, 0), 1);
    }

    /// A breaker beneath the store that is in no group is not copied, and the copy goes on to the
    /// members beneath it.
    #[test]
    fn a_group_copy_passes_through_a_breaker_outside_the_group() {
        let (reader, handle, value) = shared_counter();
        let outside = Box::new(Counter::over(vec![reader]));
        let group = Group::over(vec![outside], vec![(handle, value)]);
        group.bump(0);
        group.idle_borrow();
        assert_eq!(recorded(&group, 0), 1);
    }

    /// A recurrence slot reads the store the copy came from, so the copy stops there: a breaker
    /// reached only through it is not copied.
    #[test]
    fn a_group_copy_stops_at_a_recurrence_slot() {
        let (reader, handle, value) = shared_counter();
        let slot = Edge::boxed(EdgeKind::Recurrence(reader));
        let group = Group::over(vec![slot], vec![(handle, value)]);
        group.bump(0);
        let token = group.idle_borrow();
        assert!(!group.head().deferred(), "the copy is complete");
        assert_eq!(
            group.committer.uncommitted(),
            0,
            "the copy does not reach the member"
        );
        group.committer.flush();
        assert_eq!(group.recorder.covered(token), Some(true));
    }

    /// A copy that cannot take an input's lock discards the group's copy and leaves its tokens on
    /// the store, so a gate holds what rests on them.
    #[test]
    fn a_group_copy_that_finds_an_input_held_waits() {
        let (reader, handle, value) = shared_counter();
        let held = Edge::boxed(EdgeKind::Held(reader));
        let group = Group::over(vec![held], vec![(handle, value)]);
        group.bump(0);
        let token = group.idle_borrow();
        assert!(group.head().deferred());
        assert_eq!(group.recorder.covered(token), None);
    }

    /// A member the store owns, rather than reads through a handle, has no operations of its own:
    /// the store's operations reach it. The group's copy copies it every time, touched or not, so a change
    /// made without touching it is written at the next borrow's end.
    #[test]
    fn a_group_copies_a_member_its_store_owns_at_every_borrow() {
        let (committer, recorder) = recorder();
        let recorder = Arc::new(recorder);
        let owned = Counter::over(Vec::new());
        let value = owned.value.clone();
        let member = capture(&recorder, 1, &owned);
        assert!(owned.base().capture.set(member.clone()).is_ok());
        let cell = Store::cell(Box::new(Counter::over(vec![Box::new(owned)])));
        {
            let borrow = cell.read();
            let store = borrow.untouched();
            let head = capture(&recorder, 0, store.as_breaking().unwrap());
            head.join(&cell, None);
            member.join(&cell, Some(head.clone()));
            assert!(store.base().capture.set(head).is_ok());
        }
        drop(cell.write());
        committer.flush();
        value.fetch_add(1, Ordering::SeqCst);
        drop(cell.write());
        assert_eq!(
            committer.uncommitted(),
            1,
            "the copy writes the change no call touched"
        );
    }

    /// A copy that finds a member's count of operations locked discards the group's copy, and the
    /// retry of a pass copies the group once the lock is free: not while a reader holds the store,
    /// whose end copies the group instead, and at once where the store is free.
    #[test]
    fn a_retry_copies_a_deferred_group_once_the_store_is_free() {
        let group = Group::of(1);
        let head = group.head();
        let member = group.member(0);
        group.bump(0);
        let counted = member.operations();
        let token = group.idle_borrow();
        drop(counted);
        assert!(head.deferred(), "the copy found the member's count locked");
        let read = group.cell.read();
        head.retry();
        assert!(
            head.deferred(),
            "a retry waits while a reader holds the store"
        );
        assert_eq!(group.recorder.covered(token), None);
        drop(read);
        assert!(!head.deferred(), "the read's end copies the group");
        assert_eq!(recorded(&group, 0), 1);

        group.bump(0);
        let counted = member.operations();
        let token = group.idle_borrow();
        drop(counted);
        assert!(head.deferred());
        head.retry();
        assert!(
            !head.deferred(),
            "a retry over a free store copies the group"
        );
        assert_eq!(recorded(&group, 0), 2);
        group.committer.flush();
        assert_eq!(group.recorder.covered(token), Some(true));
    }

    /// A store dropped while an operation on a member is in flight cannot copy its group, so the
    /// tokens deferred on it stay unresolved: no gate passes on a release that rests on a change
    /// no record holds.
    #[test]
    fn a_store_dropped_while_a_member_operation_is_in_flight_leaves_its_tokens_held() {
        let Group {
            recorder,
            cell,
            handles,
            values,
            ..
        } = Group::of(1);
        let head = cell.read().base().capture.get().cloned().unwrap();
        let operation = super::begin(&*handles[0]);
        let member_token = operation
            .as_ref()
            .expect("the run captures the member")
            .token;
        values[0].fetch_add(1, Ordering::SeqCst);
        let borrow = cell.write();
        let borrow_token = *current().last().expect("a borrow runs as an operation");
        drop(borrow);
        assert!(
            head.deferred(),
            "the member's operation keeps the copy waiting"
        );
        drop(cell);
        super::end(operation, Some(&*handles[0]));
        head.retry();
        assert_eq!(recorder.covered(borrow_token), None);
        assert_eq!(recorder.covered(member_token), None);
    }

    /// A forwarder over no roots whose passes retry `captures`. A run's forwarder holds the roots
    /// that own each store, which a test holds instead.
    fn forwarder_over(recorder: &Arc<Recorder>, captures: Vec<Arc<Capture>>) -> Forwarder {
        Forwarder {
            recorder: recorder.clone(),
            graph: std::sync::Mutex::new(Some(Passed {
                roots: Vec::new(),
                captures,
            })),
        }
    }

    /// A pass leaves work while a member operation keeps the store's group copy deferred, and none
    /// once the operation's end copies the group, so the commit thread's passes end.
    #[test]
    fn a_pass_leaves_work_until_the_member_operation_a_group_copy_waits_on_ends() {
        let Group {
            committer,
            recorder,
            cell,
            handles,
            values,
        } = Group::of(1);
        let head = cell.read().base().capture.get().cloned().unwrap();
        let forwarder = forwarder_over(&recorder, vec![head.clone()]);
        let operation = super::begin(&*handles[0]);
        let member_token = operation
            .as_ref()
            .expect("the run captures the member")
            .token;
        values[0].fetch_add(1, Ordering::SeqCst);
        let borrow = cell.write();
        let borrow_token = *current().last().expect("a borrow runs as an operation");
        drop(borrow);
        assert!(
            forwarder.pass(),
            "the member's operation keeps the copy waiting"
        );
        super::end(operation, Some(&*handles[0]));
        assert!(!forwarder.pass(), "the operation's end copies the group");
        committer.flush();
        assert_eq!(recorder.covered(borrow_token), Some(true));
        assert_eq!(recorder.covered(member_token), Some(true));
    }

    /// A pass that reaches a store's capture with deferred tokens after the store dropped would
    /// report left work at every pass, so a debug build refuses it.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "outlives the forwarder's hold on the roots that own it")]
    fn a_pass_over_a_dropped_store_with_deferred_tokens_fails_the_debug_check() {
        let Group {
            recorder,
            cell,
            handles,
            ..
        } = Group::of(1);
        let head = cell.read().base().capture.get().cloned().unwrap();
        let forwarder = forwarder_over(&recorder, vec![head]);
        let operation = super::begin(&*handles[0]);
        drop(cell.write());
        drop(cell);
        super::end(operation, Some(&*handles[0]));
        forwarder.pass();
    }

    /// A group copy that finds an operation on member B in flight discards its copy of A, whose
    /// flag it cleared, and sets the flag again, so the next borrow's end writes A's change.
    #[test]
    fn a_discarded_copy_leaves_its_member_touched() {
        let group = Group::of(2);
        group.bump(0);
        let held = group.handles[1].clone();
        let (taken, take) = std::sync::mpsc::channel();
        let (release, released) = std::sync::mpsc::channel::<()>();
        let holder = std::thread::spawn(move || {
            let operation = super::begin(&*held);
            taken.send(()).unwrap();
            released.recv().unwrap();
            super::end(operation, Some(&*held));
        });
        take.recv().unwrap();
        group.idle_borrow();
        assert_eq!(recorded(&group, 0), 0, "the copy waits for B");
        release.send(()).unwrap();
        holder.join().unwrap();
        group.idle_borrow();
        assert_eq!(recorded(&group, 0), 1, "A's change is in the next batch");
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "an untouched member's copy is its latest record")]
    fn a_change_that_touches_nothing_fails_the_debug_check() {
        let group = Group::of(1);
        group.values[0].fetch_add(1, Ordering::SeqCst);
        group.idle_borrow();
    }
}
