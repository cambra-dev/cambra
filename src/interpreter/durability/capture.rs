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
//! release on once the store has made every LSN it rests on durable ([`all_covered`]).
//!
//! A copy needs the breaker held exclusively, so no other operation on it is half done. An end
//! that holds the breaker shared and cannot take it exclusively defers the copy: the token waits
//! on the breaker ([`Last::deferred`]), and the next copy of the breaker resolves it. The run's
//! step retries a deferred copy (`DurableRun::step`).
//!
//! A store and the breakers beneath it are one [`Group`]: an operation on a member leaves its
//! token with the store, and the end of the store's next borrow copies the whole group as one
//! batch ([`Operation::end_group`]).
//! The batch holds the members that something touched since their last copy ([`Capture::touch`]):
//! a use of the store's borrow touches the store, and taking a breaker handle's lock touches the
//! breaker (`BreakerCell`). A member that another producer owns is copied every time
//! ([`copy_group`]).
//!
//! A breaker's copies and writes take its [`Capture`]'s lock, so the store's LSN order for the
//! breaker's key is the order of its copies, and the store's latest record of a key is its latest
//! copy.

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError, Weak};

use super::store::{Batch, CheckpointKey, CheckpointStore, Fence, Lsn, StoreError};
use super::{BreakerRecord, DeltaRecord, Identity, SinkRecord, inputs_of};
use crate::interpreter::TileGuard;
use crate::interpreter::dispatcher::BreakerHandle;
use crate::interpreter::tile_operators::StoreCell;
use crate::interpreter::tile_operators::checkpoint::encode;
use crate::interpreter::tile_operators::{BreakingProducer, Changes, Delta, TileProducer};

/// What every capture of one durable run writes through, and where an operation's token resolves.
pub(crate) struct Shared {
    store: Arc<dyn CheckpointStore>,
    fence: Fence,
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
    /// The first refusal of a write, after which no record is written and no token resolves, so
    /// the gates hold every release from then on. The run's step reports it.
    // shared-state-ok: the run's failure, which a write on any thread records; no operator reads
    // it.
    failed: Mutex<Option<StoreError>>,
}

impl Shared {
    pub(super) fn new(store: Arc<dyn CheckpointStore>, fence: Fence) -> Self {
        Self {
            store,
            fence,
            next: AtomicU64::new(0),
            outstanding: Mutex::new(Outstanding::default()),
            failed: Mutex::new(None),
        }
    }

    fn outstanding(&self) -> MutexGuard<'_, Outstanding> {
        self.outstanding
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// Whether the store has made the batch of `lsn` durable.
    fn durable(&self, lsn: Lsn) -> bool {
        self.store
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
        let durable = self.store.durable_through();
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

    /// Write `batch`, answering its LSN, or `None` once the store has refused a write. A refusal
    /// is recorded for the run's step, and the caller leaves its tokens unresolved, so no gate
    /// passes on a release the batch would have covered.
    fn write(&self, batch: Batch) -> Option<Lsn> {
        let mut failed = self.failed.lock().unwrap_or_else(PoisonError::into_inner);
        if failed.is_some() {
            return None;
        }
        match self.store.write(self.fence, batch) {
            Ok(lsn) => Some(lsn),
            Err(refused) => {
                *failed = Some(refused);
                None
            }
        }
    }

    /// The refusal that stopped the run's writes, where one did.
    pub(super) fn failure(&self) -> Option<StoreError> {
        self.failed
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }
}

/// The table of [`Shared::outstanding`].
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
    shared: Arc<Shared>,
    key: usize,
    of: Of,
    // shared-state-ok: the latest record, which every copy of this breaker reads and replaces
    // under this lock, so copies and writes of one key are in one order.
    last: Mutex<Last>,
    /// The group of the store this breaker sits beneath, or that it is, set once at the run's
    /// start ([`join`](Self::join)).
    group: OnceLock<Group>,
    /// Whether something may have changed the breaker's record since a group's copy last read
    /// it ([`touch`](Self::touch)). A group's copy skips a member reached through its own lock
    /// whose flag is clear ([`copy_group`]).
    touched: AtomicBool,
}

/// A store's group: the store and the breakers beneath it down to the next store, whose records
/// are written together, so a crash keeps all of them as of one moment or none. A transaction's
/// store counts the proposals of each writer it has attempted, and a writer's record older than
/// the store's would number a recovered proposal below that count.
///
/// An operation on a member resolves through the group: its token waits on the head
/// ([`Last::deferred`]) until the store's next borrow ends ([`Operation::end_group`]) or the
/// run's step borrows the store ([`Capture::retry`]).
struct Group {
    store: Weak<crate::interpreter::tile_operators::Store>,
    /// The store's capture, `None` on the store's own.
    head: Option<Arc<Capture>>,
}

enum Of {
    /// A breaker, and the handle its readers pull it through, where it has one.
    Breaker {
        identity: Identity,
        handle: Option<Weak<crate::interpreter::dispatcher::BreakerCell<dyn BreakingProducer>>>,
    },
    /// A sink, by the root it pulls, and whether a run handed its output, a `main` output or a
    /// sink, the terminal answer.
    Sink { handed: Option<Arc<AtomicBool>> },
}

struct Last {
    record: Recorded,
    /// The LSN of the latest record, `None` where it is the state the run started from.
    lsn: Option<Lsn>,
    /// Tokens of operations whose copy was deferred, which the next copy resolves.
    deferred: Vec<u64>,
}

enum Recorded {
    Breaker(BreakerLast),
    Sink(SinkRecord),
}

/// What a breaker's latest record restores to, and the chain of deltas the record ends.
struct BreakerLast {
    released: Vec<TileGuard>,
    /// The state the latest record restores to. A release build drops it once a delta follows
    /// the base, since a keyed copy never compares the whole state. A debug build keeps it, and
    /// checks each delta and each skip against it.
    state: Option<Vec<u8>>,
    chain: Chain,
}

/// How many deltas follow a base before the next copy of the breaker writes a base again.
const DELTAS_PER_BASE: u64 = 64;

/// The deltas written on a breaker's latest base.
struct Chain {
    /// The base's generation: one more than the base before it, and `0` before the first.
    generation: u64,
    /// How many deltas follow the base.
    deltas: u64,
    /// Their encoded bytes.
    delta_bytes: usize,
    /// The base's encoded bytes.
    base_bytes: usize,
    /// The whole parts as of the latest record, `None` until a keyed copy took them.
    whole: Option<Vec<u8>>,
    /// Whether the next keyed copy writes a base: until this run has written one, since the run
    /// writes no delta on a base an earlier run wrote, and after a discarded copy took the
    /// changes.
    rebase: bool,
}

impl Chain {
    /// Whether the next keyed copy writes a base: once [`DELTAS_PER_BASE`] deltas follow the
    /// base, or once their bytes exceed the base's.
    fn wants_base(&self) -> bool {
        self.rebase || self.deltas >= DELTAS_PER_BASE || self.delta_bytes > self.base_bytes
    }
}

/// A copy of a breaker, taken while it is held exclusively ([`copy`]).
enum Copied {
    /// The breaker's latest record still restores to its state.
    Unchanged,
    /// The whole state. `whole` holds the whole parts where the breaker's changes are keyed.
    Base {
        released: Vec<TileGuard>,
        state: Vec<u8>,
        whole: Option<Vec<u8>>,
    },
    /// The changes since the latest record. `state` is the fresh checkpoint the delta was
    /// checked against, in a debug build only.
    Delta {
        released: Vec<TileGuard>,
        delta: Delta,
        state: Option<Vec<u8>>,
    },
}

impl Capture {
    /// The capture of the breaker at `key`, whose latest record holds `released` and `state`, the
    /// base of `generation` and its deltas applied.
    pub(super) fn breaker(
        shared: &Arc<Shared>,
        key: usize,
        identity: Identity,
        breaker: &dyn BreakingProducer,
        (released, state): (Vec<TileGuard>, Vec<u8>),
        generation: u64,
    ) -> Arc<Self> {
        Arc::new(Self {
            shared: shared.clone(),
            key,
            of: Of::Breaker {
                identity,
                handle: breaker.base().breaker_handle.clone(),
            },
            last: Mutex::new(Last {
                record: Recorded::Breaker(BreakerLast {
                    released,
                    state: Some(state),
                    chain: Chain {
                        generation,
                        deltas: 0,
                        delta_bytes: 0,
                        base_bytes: 0,
                        whole: None,
                        rebase: true,
                    },
                }),
                lsn: None,
                deferred: Vec::new(),
            }),
            group: OnceLock::new(),
            touched: AtomicBool::new(true),
        })
    }

    /// The capture of the root at `key`, whose latest record is `record`.
    pub(super) fn sink(
        shared: &Arc<Shared>,
        key: usize,
        record: SinkRecord,
        handed: Option<Arc<AtomicBool>>,
    ) -> Arc<Self> {
        Arc::new(Self {
            shared: shared.clone(),
            key,
            of: Of::Sink { handed },
            last: Mutex::new(Last {
                record: Recorded::Sink(record),
                lsn: None,
                deferred: Vec::new(),
            }),
            group: OnceLock::new(),
            touched: AtomicBool::new(true),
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

    /// Whether an operation's copy of this breaker waits for a retry.
    pub(crate) fn deferred(&self) -> bool {
        !self.last().deferred.is_empty()
    }

    /// Copy `breaker`, which the run is dropping, where an operation deferred its copy, and
    /// resolve the deferred tokens to that record. `BreakerCell`'s drop calls it and holds the
    /// breaker exclusively. After the drop no retry can take the breaker, so a token left
    /// deferred would hold every release resting on it for good. A store's deferred tokens are its
    /// group's, and the store's drop copies the group through a last borrow (`Store`'s drop).
    ///
    /// The copy is the record recovery restores the breaker from. The recompiled graph holds the
    /// breaker at its key whether or not the run had dropped it. So a release the breaker issued
    /// passes only once a durable record holds the state that the release rests on, as for a live
    /// breaker.
    pub(crate) fn end_dropped(self: &Arc<Self>, breaker: &dyn BreakingProducer) {
        if !self.deferred() {
            return;
        }
        debug_assert!(
            self.group.get().is_none(),
            "a member of a store's group defers to the store, and a store drops through its cell, \
             never through a breaker handle"
        );
        self.write_copies(
            vec![(self.clone(), copy_touched(self, breaker))],
            Vec::new(),
            Drain::Deferred,
        );
    }

    /// Retry the copy of this breaker that an operation deferred: the run's step does, holding
    /// nothing else. A store's copy is its group's, which a borrow of the store ends with. A copy
    /// that still cannot take its breaker waits for the next step. A breaker the run has dropped
    /// copied itself at its drop ([`end_dropped`](Self::end_dropped)).
    pub(super) fn retry(self: &Arc<Self>) {
        if let Some(group) = self.group.get() {
            debug_assert!(
                group.head.is_none(),
                "a member of a store's group defers to the store, never to itself"
            );
            if let Some(store) = group.store.upgrade() {
                drop(store.try_write());
            }
            return;
        }
        let Of::Breaker {
            handle: Some(handle),
            ..
        } = &self.of
        else {
            return;
        };
        let Some(handle) = handle.upgrade() else {
            return;
        };
        let Ok(breaker) = handle.try_write_untouched() else {
            return;
        };
        self.write_copies(
            vec![(self.clone(), copy_touched(self, &*breaker))],
            Vec::new(),
            Drain::Deferred,
        );
    }

    /// The copy of the root, from what its producer has released.
    fn sink_record(&self, producer: &dyn TileProducer) -> SinkRecord {
        let Of::Sink { handed } = &self.of else {
            unreachable!("a root's capture copies a root")
        };
        SinkRecord {
            released: producer.obsolete_guard(),
            handed_terminal: handed
                .as_ref()
                .is_some_and(|handed| handed.load(Ordering::SeqCst)),
        }
    }

    /// Write the `copies` that differ from their breakers' latest records as one batch, and
    /// resolve `tokens` to the batch's LSN, or to an unchanged breaker's latest LSN. A copy
    /// of [`Copied::Unchanged`] writes nothing, and neither does a base equal to the latest
    /// record. With [`Drain::Deferred`], resolve every deferred token of those breakers too: the
    /// caller holds the one copied breaker exclusively from its copy through this call, so a
    /// token deferred on it before this call rests on a change the copy holds. A group's copy
    /// releases each member as it copies it, so it names its tokens instead
    /// ([`Operation::end_group`]).
    fn write_copies(&self, copies: Vec<(Arc<Capture>, Copied)>, tokens: Vec<u64>, drain: Drain) {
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
        for (at, (capture, copy)) in copies.into_iter().enumerate() {
            let Of::Breaker { identity, .. } = &capture.of else {
                unreachable!("a breaker's capture copies a breaker")
            };
            let Recorded::Breaker(last) = &lasts[at].record else {
                unreachable!("a breaker's capture records a breaker")
            };
            let (key, bytes, recorded) = match copy {
                Copied::Base {
                    released,
                    state,
                    whole: None,
                } if last.released == released && last.state.as_ref() == Some(&state) => {
                    covering = covering.max(lasts[at].lsn);
                    continue;
                }
                Copied::Unchanged => {
                    covering = covering.max(lasts[at].lsn);
                    continue;
                }
                Copied::Base {
                    released,
                    state,
                    whole,
                } => {
                    let generation = last.chain.generation + 1;
                    let bytes = encode(
                        "a breaker record",
                        &BreakerRecord {
                            identity: identity.clone(),
                            generation,
                            state: state.clone(),
                            released: released.clone(),
                        },
                    );
                    let chain = Chain {
                        generation,
                        deltas: 0,
                        delta_bytes: 0,
                        base_bytes: bytes.len(),
                        whole,
                        rebase: false,
                    };
                    let recorded = BreakerLast {
                        released,
                        state: Some(state),
                        chain,
                    };
                    (CheckpointKey::Breaker(capture.key), bytes, recorded)
                }
                Copied::Delta {
                    released,
                    delta,
                    state,
                } => {
                    debug_assert!(
                        !last.chain.rebase && last.chain.generation > 0,
                        "a delta follows a base this run wrote"
                    );
                    let whole = delta.whole.clone();
                    let bytes = encode(
                        "a delta record",
                        &DeltaRecord {
                            generation: last.chain.generation,
                            released: released.clone(),
                            delta,
                        },
                    );
                    let key = CheckpointKey::Delta {
                        breaker: capture.key,
                        at: last.chain.deltas,
                    };
                    let chain = Chain {
                        generation: last.chain.generation,
                        deltas: last.chain.deltas + 1,
                        delta_bytes: last.chain.delta_bytes + bytes.len(),
                        base_bytes: last.chain.base_bytes,
                        whole: Some(whole),
                        rebase: false,
                    };
                    (
                        key,
                        bytes,
                        BreakerLast {
                            released,
                            state,
                            chain,
                        },
                    )
                }
            };
            batch.push((key, bytes));
            changed.push((at, recorded));
        }
        if !batch.is_empty() {
            let Some(lsn) = self.shared.write(batch) else {
                return;
            };
            for (at, recorded) in changed {
                lasts[at].record = Recorded::Breaker(recorded);
                lasts[at].lsn = Some(lsn);
            }
            covering = covering.max(Some(lsn));
        }
        if drain == Drain::Deferred {
            for last in &mut lasts {
                for deferred in std::mem::take(&mut last.deferred) {
                    self.shared.resolve(deferred, covering.max(last.lsn));
                }
            }
        }
        for token in tokens {
            self.shared.resolve(token, covering);
        }
    }

    /// Have the next keyed copy write a base: a copy that took the breaker's changes was
    /// discarded.
    fn rebase(&self) {
        if let Recorded::Breaker(last) = &mut self.last().record {
            last.chain.rebase = true;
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

/// `breaker`'s issued releases and then its state: the whole state, or the changes since the
/// latest record of `capture` where the breaker names them ([`Checkpointed::take_changes`]).
/// A breaker releases a region only once its state holds what it needs of it, so a state copied
/// after the releases covers them. The caller holds `breaker` exclusively.
///
/// # Panics
///
/// In a debug build, where a delta applied to the latest record's state differs from a fresh
/// checkpoint, or where the breaker names no change and its checkpoint differs from that state.
fn copy(capture: &Capture, breaker: &dyn BreakingProducer) -> Copied {
    let released = inputs_of(breaker);
    let Changes::Keyed {
        changed,
        removed,
        whole_changed,
    } = breaker.take_changes()
    else {
        return Copied::Base {
            released,
            state: breaker.checkpoint(),
            whole: None,
        };
    };
    let last = capture.last();
    let Recorded::Breaker(recorded) = &last.record else {
        unreachable!("a breaker's capture records a breaker")
    };
    if recorded.chain.wants_base() {
        drop(last);
        let whole = breaker
            .checkpoint_delta(&breaker.tiling().empty_guard())
            .whole;
        return Copied::Base {
            released,
            state: breaker.checkpoint(),
            whole: Some(whole),
        };
    }
    // A breaker that names no change and no change of its whole parts has the latest record's
    // state, so the copy encodes nothing.
    let parts = (whole_changed || !changed.is_empty() || !removed.is_empty())
        .then(|| breaker.checkpoint_delta(&changed));
    let unchanged = changed.is_empty()
        && removed.is_empty()
        && recorded.released == released
        && parts
            .as_ref()
            .is_none_or(|parts| recorded.chain.whole.as_ref() == Some(&parts.whole));
    if unchanged {
        #[cfg(debug_assertions)]
        assert!(
            recorded
                .state
                .as_ref()
                .is_some_and(|state| breaker.same_checkpoint(state, &breaker.checkpoint())),
            "a breaker that names no change has the latest record's state: {}",
            breaker.name()
        );
        return Copied::Unchanged;
    }
    // Only the issued releases moved: the delta carries the whole parts unchanged.
    let parts = parts.unwrap_or_else(|| breaker.checkpoint_delta(&changed));
    let delta = Delta {
        changed,
        removed,
        region: parts.region,
        whole: parts.whole,
    };
    #[cfg(debug_assertions)]
    let state = {
        let fresh = breaker.checkpoint();
        let before = recorded
            .state
            .as_ref()
            .expect("a debug build keeps each record's state");
        assert!(
            breaker.same_checkpoint(
                &breaker.apply_deltas(before, std::slice::from_ref(&delta)),
                &fresh
            ),
            "a delta applied to the latest record's state is a fresh checkpoint: {}",
            breaker.name()
        );
        Some(fresh)
    };
    #[cfg(not(debug_assertions))]
    let state = None;
    Copied::Delta {
        released,
        delta,
        state,
    }
}

/// [`copy`] where something touched `breaker` since its latest copy ([`Capture::touch`]), and
/// [`Copied::Unchanged`] otherwise. The flag is cleared under the breaker's exclusive hold: a
/// change made before it is in the copy, and one made after it touches the breaker again.
fn copy_touched(capture: &Capture, breaker: &dyn BreakingProducer) -> Copied {
    if capture.touched.swap(false, Ordering::SeqCst) {
        copy(capture, breaker)
    } else {
        #[cfg(debug_assertions)]
        verify_untouched(capture, breaker);
        Copied::Unchanged
    }
}

/// An entry of the operations running on a thread ([`OPERATIONS`]).
enum Entry {
    /// An operation, from [`begin`] to its end.
    Operation(u64),
    /// The tokens of every operation a release rests on, while [`as_issued`] applies it: none
    /// for an issuer outside every operation.
    Issued(Vec<u64>),
    /// [`DurableRun::start`](super::DurableRun::start)'s replay of the recorded releases, while a
    /// [`Recovery`] lives. It rests on no token, as a release outside every operation does.
    Recovery,
}

impl Entry {
    fn tokens(&self) -> Vec<u64> {
        match self {
            Entry::Operation(token) => vec![*token],
            Entry::Issued(tokens) => tokens.clone(),
            Entry::Recovery => Vec::new(),
        }
    }
}

thread_local! {
    /// The operations running on this thread, innermost last.
    static OPERATIONS: RefCell<Vec<Entry>> = const { RefCell::new(Vec::new()) };
}

/// The replay of a durable run's recorded releases on this thread, from [`Recovery::enter`] to its
/// drop.
pub(crate) struct Recovery(());

impl Recovery {
    pub(crate) fn enter() -> Self {
        OPERATIONS.with(|operations| operations.borrow_mut().push(Entry::Recovery));
        Self(())
    }
}

impl Drop for Recovery {
    fn drop(&mut self) {
        OPERATIONS.with(|operations| {
            let popped = operations.borrow_mut().pop();
            debug_assert!(
                matches!(popped, Some(Entry::Recovery)),
                "the recovery's entry is innermost when the replay ends"
            );
        });
    }
}

/// Whether this thread is replaying a durable run's recorded releases ([`Recovery`]).
pub(crate) fn recovering() -> bool {
    OPERATIONS.with(|operations| {
        operations
            .borrow()
            .iter()
            .any(|entry| matches!(entry, Entry::Recovery))
    })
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

/// Whether durable records cover a release resting on `tokens`: each resolved and covered. A
/// release resting on no token was issued outside every operation and is never covered.
pub(crate) fn all_covered(tokens: &[u64], covered: &impl Fn(u64) -> Option<bool>) -> bool {
    !tokens.is_empty() && tokens.iter().all(|token| covered(*token) == Some(true))
}

/// An operation on a breaker or a root of a durable run, from [`begin`] to one of its ends.
#[must_use]
pub(crate) struct Operation {
    capture: Arc<Capture>,
    token: u64,
    ended: bool,
}

/// Begin an operation on `producer`, where a durable run captures it.
pub(crate) fn begin(producer: &dyn TileProducer) -> Option<Operation> {
    let capture = producer.base().capture.clone()?;
    let token = capture.shared.token();
    OPERATIONS.with(|operations| operations.borrow_mut().push(Entry::Operation(token)));
    Some(Operation {
        capture,
        token,
        ended: false,
    })
}

impl Operation {
    fn pop(&mut self) {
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

    /// Leave the operation's token to the group's next copy, where the breaker is in a store's
    /// group. Answers whether it did. An operation on the store itself runs inside a borrow of
    /// it, whose end copies the group.
    fn defer_to_group(&self) -> bool {
        let Some(group) = self.capture.group.get() else {
            return false;
        };
        group
            .head
            .as_ref()
            .unwrap_or(&self.capture)
            .last()
            .deferred
            .push(self.token);
        true
    }

    /// End the operation on `breaker`, which the caller holds exclusively. The copy is skipped
    /// where nothing touched the breaker since its latest copy ([`copy_touched`]): the lock the
    /// caller took to reach the breaker touches it, and so does a caller that reached it without
    /// one and changed it.
    pub(crate) fn end(mut self, breaker: &dyn BreakingProducer) {
        self.pop();
        if self.defer_to_group() {
            // The group's copy skips an untouched member reached through its own lock. The touch
            // keeps that skip from resting on how the caller reached the member.
            self.capture.touch();
            return;
        }
        self.capture.write_copies(
            vec![(self.capture.clone(), copy_touched(&self.capture, breaker))],
            vec![self.token],
            Drain::Deferred,
        );
    }

    /// End the operation on the breaker `handle` holds, which the caller no longer holds: copy it
    /// where it can take it exclusively, and defer the copy where it cannot.
    pub(crate) fn end_shared(mut self, handle: &BreakerHandle) {
        self.pop();
        if self.defer_to_group() {
            self.capture.touch();
            // The caller holds the member no longer, so the group can be copied now where the
            // store is free, as a release to an available store settles at once
            // (`Store::release`). A gate holds a release resting on the token until then, and a
            // transaction drive's superseded rows wait behind such gates.
            if let Some(store) = self
                .capture
                .group
                .get()
                .and_then(|group| group.store.upgrade())
            {
                drop(store.try_write());
            }
            return;
        }
        // The caller's shared hold touched the breaker, and the copy takes it without touching.
        match handle.try_write_untouched() {
            Ok(breaker) => self.capture.write_copies(
                vec![(self.capture.clone(), copy_touched(&self.capture, &*breaker))],
                vec![self.token],
                Drain::Deferred,
            ),
            Err(_) => self.capture.last().deferred.push(self.token),
        }
    }

    /// End the operation on a store, which the caller borrows: copy the store's group as one
    /// batch, and resolve the operation and every member operation that waits on the group.
    /// Where a member is held elsewhere, the copy waits for the next borrow or the run's step.
    ///
    /// The waiting tokens are taken before the copies: a member's operation leaves its token
    /// after the change it made, so a copy taken after the token was left holds the change.
    pub(crate) fn end_group(mut self, store: &mut dyn TileProducer) {
        self.pop();
        debug_assert!(
            self.capture
                .group
                .get()
                .is_some_and(|group| group.head.is_none()),
            "a borrow ends an operation on the store at the head of its group"
        );
        let mut tokens = std::mem::take(&mut self.capture.last().deferred);
        tokens.push(self.token);
        let mut group = Vec::new();
        if copy_group(store, &self.capture, &mut group, true) {
            self.capture.write_copies(group, tokens, Drain::Given);
        } else {
            // The copies are discarded. An entry with a copy may be one whose flag this copy
            // cleared, so its flag is set again, and one whose changes this copy took, so its next
            // copy is a base. An entry without a copy kept its record, which its clear flag still
            // describes.
            for (capture, copy) in &group {
                if !matches!(copy, Copied::Unchanged) {
                    capture.touch();
                    capture.rebase();
                }
            }
            self.capture.last().deferred.extend(tokens);
        }
    }

    /// End the operation on a root, whose producer is `producer`.
    pub(crate) fn end_root(mut self, producer: &dyn TileProducer) {
        self.pop();
        // The copy is taken under the lock its write holds, so concurrent consumes of the root
        // write their copies in the order they took them, and the latest record is the latest
        // copy: what a root released only grows.
        let mut last = self.capture.last();
        debug_assert!(
            last.deferred.is_empty(),
            "a root's operations end with a copy, never deferring it"
        );
        let record = self.capture.sink_record(producer);
        let Recorded::Sink(before) = &last.record else {
            unreachable!("a root's capture records a root")
        };
        if *before != record {
            debug_assert!(
                record.released.subsumes(&before.released),
                "a root's release only grows: {:?} after {:?}",
                record.released,
                before.released
            );
            let Some(lsn) = self.capture.shared.write(vec![(
                CheckpointKey::Sink(self.capture.key),
                encode("a sink record", &record),
            )]) else {
                return;
            };
            last.record = Recorded::Sink(record);
            last.lsn = Some(lsn);
        }
        self.capture.shared.resolve(self.token, last.lsn);
    }
}

impl Drop for Operation {
    /// An operation a panic cuts short leaves its token unresolved, so a gate holds its releases.
    fn drop(&mut self) {
        if !self.ended {
            self.pop();
        }
    }
}

/// Copy every breaker beneath `producer` with a capture, `producer` included, down to the next
/// store: a store's group. It takes every lock without waiting
/// ([`TileProducer::try_visit_input_producers_mut`]), since it runs inside operations that hold
/// other locks, and answers `false` where one is held elsewhere, having copied part of the group.
///
/// `own_lock` says whether `producer` is reached through a lock of its own: the store's borrow,
/// or a breaker handle. A member reached that way whose [`Capture::touched`] flag is clear is
/// entered as [`Copied::Unchanged`] without a copy. A member that some other producer owns is
/// copied every time: that owner's operations and the pulls through a fan-out above it reach it
/// with no operation of its own.
fn copy_group(
    producer: &mut dyn TileProducer,
    head: &Arc<Capture>,
    group: &mut Vec<(Arc<Capture>, Copied)>,
    own_lock: bool,
) -> bool {
    if producer.recurrence_of().is_some() || producer.store_read().is_some() {
        return true;
    }
    if let Some(handle) = producer.shared_breaker() {
        let Ok(mut breaker) = handle.try_write_untouched() else {
            return false;
        };
        return copy_group(&mut *breaker, head, group, true);
    }
    if let Some(breaker) = producer.as_breaking_mut()
        && let Some(capture) = breaker.base().capture.clone()
        && capture.in_group_of(head)
    {
        if group.iter().any(|(seen, _)| Arc::ptr_eq(seen, &capture)) {
            return true;
        }
        if !own_lock {
            capture.touch();
        }
        let copy = copy_touched(&capture, breaker);
        group.push((capture, copy));
    }
    let mut complete = true;
    complete &= producer.try_visit_input_producers_mut(&mut |_, input| {
        complete &= copy_group(input, head, group, false);
    });
    complete
}

/// In a debug build, check that a fresh copy of each breaker a copy skips equals its latest
/// record. A change that reaches a breaker without touching it fails here, at the breaker's next
/// copy.
#[cfg(debug_assertions)]
fn verify_untouched(capture: &Capture, breaker: &dyn BreakingProducer) {
    let last = capture.last();
    let Recorded::Breaker(recorded) = &last.record else {
        unreachable!("a breaker's capture records a breaker")
    };
    assert!(
        recorded.released == inputs_of(breaker)
            && recorded
                .state
                .as_ref()
                .is_some_and(|state| breaker.same_checkpoint(state, &breaker.checkpoint())),
        "an untouched breaker's copy is its latest record: {}",
        breaker.name()
    );
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicU64, Ordering};

    use super::{Capture, Recorded, Shared, all_covered, as_issued, current};
    use crate::interpreter::dispatcher::BreakerHandle;
    use crate::interpreter::durability::gate::ReleaseGate;
    use crate::interpreter::durability::{CheckpointStore, MemoryStore, identity_of};
    use crate::interpreter::tile_operators::checkpoint::{decode, encode};
    use crate::interpreter::tile_operators::test_helpers::two_levels_of_ints;
    use crate::interpreter::tile_operators::{
        Breaker, BreakingProducer, Checkpointed, InputId, ProducerBase, Store, StoreCell,
        TileProducer, impl_producer_base, share_breaker,
    };
    use crate::interpreter::tile_operators::{Changes, Delta, DeltaParts};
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

        fn visit_input_producers_mut(
            &mut self,
            visit: &mut dyn FnMut(&str, &mut dyn TileProducer),
        ) {
            for input in &mut self.inputs {
                visit("input", &mut **input);
            }
        }

        fn as_breaking_mut(&mut self) -> Option<&mut dyn BreakingProducer> {
            Some(self)
        }
    }

    impl Breaker for Counter {
        fn consume_impl(&self, _: InputId, _: TileGuard) {}

        fn input_tiling(&self, _: InputId) -> Tiling {
            self.tiling().clone()
        }

        fn input_taken(&self, _: InputId) -> TileGuard {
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

        fn restore(&mut self, _state: &[u8]) {
            unreachable!("no durable run restores a test breaker")
        }
    }

    /// A store over `members` counters, each behind its own handle, captured as one group of a
    /// durable run, with the handles in input order.
    struct Group {
        store: Arc<MemoryStore>,
        shared: Arc<Shared>,
        cell: StoreCell,
        handles: Vec<BreakerHandle>,
        values: Vec<Arc<AtomicU64>>,
    }

    impl Group {
        fn of(members: usize) -> Self {
            let (store, shared) = shared();
            let shared = Arc::new(shared);
            let mut handles = Vec::new();
            let mut values = Vec::new();
            let readers = (0..members)
                .map(|_| {
                    let member = Counter::over(Vec::new());
                    values.push(member.value.clone());
                    let reader = share_breaker(member);
                    reader.visit_input_producers(&mut |_, member| {
                        handles.push(
                            member
                                .base()
                                .breaker_handle
                                .clone()
                                .and_then(|handle| handle.upgrade())
                                .expect("the reader owns its breaker"),
                        );
                    });
                    reader
                })
                .collect();
            let cell = Store::cell(Box::new(Counter::over(readers)));
            let head = {
                let mut borrow = cell.write();
                let store = borrow.untouched();
                let head = capture(&shared, 0, store.as_breaking_mut().unwrap());
                head.join(&cell, None);
                store.base_mut().capture = Some(head.clone());
                head
            };
            for (at, handle) in handles.iter().enumerate() {
                let mut member = handle.write_untouched().unwrap();
                let capture = capture(&shared, at + 1, &*member);
                capture.join(&cell, Some(head.clone()));
                member.base_mut().capture = Some(capture);
            }
            // The captures start touched; the first borrow's end copies them all.
            drop(cell.write());
            store.flush();
            Self {
                store,
                shared,
                cell,
                handles,
                values,
            }
        }

        /// The capture of member `at`.
        fn member(&self, at: usize) -> Arc<Capture> {
            self.handles[at]
                .write_untouched()
                .unwrap()
                .base()
                .capture
                .clone()
                .unwrap()
        }

        /// Add one to member `at`'s state under its handle's lock, which touches it.
        fn bump(&self, at: usize) {
            let _member = self.handles[at].write().unwrap();
            self.values[at].fetch_add(1, Ordering::SeqCst);
        }

        /// The token of a borrow of the store that ends having used nothing.
        fn idle_borrow(&self) -> u64 {
            let borrow = self.cell.write();
            let token = *current().last().expect("a borrow runs as an operation");
            drop(borrow);
            token
        }
    }

    fn capture(shared: &Arc<Shared>, key: usize, breaker: &dyn BreakingProducer) -> Arc<Capture> {
        Capture::breaker(
            shared,
            key,
            identity_of(breaker),
            breaker,
            (super::inputs_of(breaker), breaker.checkpoint()),
            0,
        )
    }

    /// The state member `at`'s latest record holds.
    fn recorded(group: &Group, at: usize) -> u64 {
        let capture = group.member(at);
        let Recorded::Breaker(recorded) = &capture.last().record else {
            unreachable!("a member's record is a breaker's")
        };
        let state = recorded
            .state
            .as_ref()
            .expect("a whole copy keeps its state");
        u64::from_le_bytes(state.as_slice().try_into().unwrap())
    }

    fn shared() -> (Arc<MemoryStore>, Shared) {
        let store = Arc::new(MemoryStore::default());
        let (fence, _) = store.open(0).expect("an empty store opens");
        (store.clone(), Shared::new(store, fence))
    }

    #[test]
    fn a_release_resting_on_no_operation_is_never_covered() {
        assert!(!all_covered(&[], &|_| Some(true)));
        assert!(all_covered(&[1, 2], &|_| Some(true)));
        assert!(
            !all_covered(&[1, 2], &|token| (token == 1).then_some(true)),
            "a token not resolved yet holds the release"
        );
    }

    #[test]
    fn a_covered_token_waits_for_its_lsn_to_be_durable() {
        let (store, shared) = shared();
        let lsn = shared
            .write(vec![(super::CheckpointKey::Sink(0), vec![0])])
            .expect("the store takes the write");
        let token = shared.token();
        assert_eq!(shared.covered(token), None, "an unresolved token");
        shared.resolve(token, Some(lsn));
        assert_eq!(shared.covered(token), Some(false));
        store.flush();
        assert_eq!(shared.covered(token), Some(true));
        assert_eq!(
            shared.covered(shared.covered_token()),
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
                group.store.flush();
            }
            assert!(
                group.shared.outstanding_len() <= 2 * super::SWEEP_AT_LEAST,
                "round {round}: {} tokens outstanding",
                group.shared.outstanding_len()
            );
        }
        group.store.flush();
        let first = first.expect("a borrow ran");
        assert_eq!(
            group.shared.covered(first),
            Some(true),
            "a token that left the table is covered"
        );
        let unresolved = group.shared.token();
        assert_eq!(
            group.shared.covered(unresolved),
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
            group.store.pending(),
            1,
            "the touched member's change is one batch"
        );
        group.store.flush();
        let token = group.idle_borrow();
        assert_eq!(
            group.store.pending(),
            0,
            "an untouched group writes no batch"
        );
        assert_eq!(
            group.shared.covered(token),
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
        assert_eq!(group.store.pending(), 1);
    }

    /// A group copy that cannot take member B discards its copy of A, whose flag it cleared, and
    /// sets the flag again, so the next borrow's end writes A's change.
    #[test]
    fn a_discarded_copy_leaves_its_member_touched() {
        let group = Group::of(2);
        group.bump(0);
        let held = group.handles[1].clone();
        let (taken, take) = std::sync::mpsc::channel();
        let (release, released) = std::sync::mpsc::channel::<()>();
        let holder = std::thread::spawn(move || {
            let _member = held.write().unwrap();
            taken.send(()).unwrap();
            released.recv().unwrap();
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
    #[should_panic(expected = "an untouched breaker's copy is its latest record")]
    fn a_change_that_touches_nothing_fails_the_debug_check() {
        let group = Group::of(1);
        let member = group.handles[0].write_untouched().unwrap();
        group.values[0].fetch_add(1, Ordering::SeqCst);
        drop(member);
        group.idle_borrow();
    }

    /// The state `capture`'s latest record holds.
    fn recorded_value(capture: &Capture) -> u64 {
        let Recorded::Breaker(recorded) = &capture.last().record else {
            unreachable!("a counter's record is a breaker's")
        };
        let state = recorded
            .state
            .as_ref()
            .expect("a whole copy keeps its state");
        u64::from_le_bytes(state.as_slice().try_into().unwrap())
    }

    /// The handle of the breaker `reader` reads.
    fn handle_of(reader: &dyn TileProducer) -> BreakerHandle {
        let mut handle = None;
        reader.visit_input_producers(&mut |_, breaker| {
            handle = breaker
                .base()
                .breaker_handle
                .clone()
                .and_then(|handle| handle.upgrade());
        });
        handle.expect("the reader owns its breaker")
    }

    /// A gate over a counter's tiling holding a release that rests on the innermost operation.
    fn gate_on_current() -> (ReleaseGate, TileGuard) {
        let (_, tiling) = two_levels_of_ints();
        let gate = ReleaseGate::new(tiling.clone(), tiling.empty_guard());
        gate.issue(&tiling.universal_guard(), current());
        (gate, tiling.universal_guard())
    }

    /// An operation on a shared breaker that another reader holds defers its copy. The run then
    /// drops the breaker. The drop copies it, so the operation's token resolves to a record that
    /// holds its change, and a gate passes on the release that rests on the token.
    #[test]
    fn dropping_a_breaker_resolves_the_tokens_deferred_on_it() {
        let (store, shared) = shared();
        let shared = Arc::new(shared);
        let counter = Counter::over(Vec::new());
        let value = counter.value.clone();
        let reader = share_breaker(counter);
        let handle = handle_of(&*reader);
        let capture = {
            let mut breaker = handle.write_untouched().unwrap();
            let capture = capture(&shared, 0, &*breaker);
            breaker.base_mut().capture = Some(capture.clone());
            capture
        };
        let held = handle.read().unwrap();
        let operation = super::begin(&*held).expect("the run captures the breaker");
        value.fetch_add(1, Ordering::SeqCst);
        let (gate, released) = gate_on_current();
        operation.end_shared(&handle);
        assert!(
            capture.deferred(),
            "the other reader's hold defers the copy"
        );
        drop(held);
        drop(handle);
        drop(reader);
        capture.retry();
        store.flush();
        assert_eq!(
            gate.durable(|token| shared.covered(token)),
            Some(released),
            "the dropped breaker's token resolves to a durable record"
        );
        assert_eq!(recorded_value(&capture), 1, "the record holds the change");
    }

    /// An operation on a store's member leaves its token with the store, and the group's copy
    /// cannot take the member while another reader holds it. The run then drops the store. The
    /// drop copies the group, so the token resolves.
    #[test]
    fn dropping_a_store_resolves_the_tokens_deferred_on_its_group() {
        let Group {
            store,
            shared,
            cell,
            handles,
            values,
        } = Group::of(1);
        let head = cell.read().base().capture.clone().unwrap();
        let member = handles[0].write_untouched().unwrap().base().capture.clone();
        let member = member.unwrap();
        let held = handles[0].read().unwrap();
        let operation = super::begin(&*held).expect("the run captures the member");
        values[0].fetch_add(1, Ordering::SeqCst);
        let (gate, released) = gate_on_current();
        operation.end_shared(&handles[0]);
        assert!(
            head.deferred(),
            "the held member keeps the group's copy waiting"
        );
        drop(held);
        drop(handles);
        drop(cell);
        head.retry();
        store.flush();
        assert_eq!(
            gate.durable(|token| shared.covered(token)),
            Some(released),
            "the dropped group's token resolves to a durable record"
        );
        assert_eq!(recorded_value(&member), 1, "the record holds the change");
    }

    /// A breaker whose state is a map from keys to counts over a collection of ints, and whose
    /// changes name the keys it set. `forget` names a key whose change it leaves out.
    struct Keyed {
        base: ProducerBase,
        // shared-state-ok: the test breaker's own state.
        state: std::sync::Mutex<(std::collections::BTreeMap<u64, u64>, Option<Changes>)>,
        forget: Option<u64>,
        /// How many times a copy cut the state to a region ([`Checkpointed::checkpoint_delta`]).
        cuts: AtomicU64,
    }

    fn one_level() -> Tiling {
        use crate::interpreter::{BaseType, Extent};
        Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        )
    }

    fn key(at: u64) -> TileGuard {
        use crate::interpreter::{FunctionGuard, Predicate, Value};
        TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(at))))
    }

    impl Keyed {
        fn new(forget: Option<u64>) -> Self {
            Self {
                base: ProducerBase::unowned(Keyed::alloc_id(), &one_level()),
                state: std::sync::Mutex::default(),
                forget,
                cuts: AtomicU64::new(0),
            }
        }

        /// Set `at` to `value`, or remove it where `value` is `None`.
        fn set(&self, at: u64, value: Option<u64>) {
            let mut state = self.state.lock().unwrap();
            let (map, changes) = &mut *state;
            match value {
                Some(value) => map.insert(at, value),
                None => map.remove(&at),
            };
            if let Some(Changes::Keyed {
                changed, removed, ..
            }) = changes
                && self.forget != Some(at)
            {
                match value {
                    Some(_) => *changed = changed.union(&key(at)),
                    None => *removed = removed.union(&key(at)),
                }
            }
        }
    }

    impl TileProducer for Keyed {
        impl_producer_base!();

        fn get_impl(&self, _: TileGuard) -> Tile {
            self.tiling().empty_tile()
        }

        fn release_impl(&self, _: TileGuard) {}

        fn visit_input_producers(&self, _: &mut dyn FnMut(&str, &dyn TileProducer)) {}

        fn visit_input_producers_mut(&mut self, _: &mut dyn FnMut(&str, &mut dyn TileProducer)) {}

        fn as_breaking_mut(&mut self) -> Option<&mut dyn BreakingProducer> {
            Some(self)
        }
    }

    impl Breaker for Keyed {
        fn consume_impl(&self, _: InputId, _: TileGuard) {}

        fn input_tiling(&self, _: InputId) -> Tiling {
            self.tiling().clone()
        }

        fn input_taken(&self, _: InputId) -> TileGuard {
            self.tiling().empty_guard()
        }

        fn as_producer(&self) -> Option<&dyn BreakingProducer> {
            Some(self)
        }
    }

    impl BreakingProducer for Keyed {
        fn complete(&self) -> TileGuard {
            self.tiling().empty_guard()
        }
    }

    impl Checkpointed for Keyed {
        fn checkpoint(&self) -> Vec<u8> {
            encode("a test", &self.state.lock().unwrap().0)
        }

        fn take_changes(&self) -> Changes {
            let empty = Changes::Keyed {
                changed: self.tiling().empty_guard(),
                removed: self.tiling().empty_guard(),
                whole_changed: false,
            };
            self.state
                .lock()
                .unwrap()
                .1
                .replace(empty)
                .unwrap_or(Changes::Whole)
        }

        fn checkpoint_delta(&self, changed: &TileGuard) -> DeltaParts {
            use crate::interpreter::Value;
            self.cuts.fetch_add(1, Ordering::SeqCst);
            let state = self.state.lock().unwrap();
            let region: std::collections::BTreeMap<u64, u64> = state
                .0
                .iter()
                .filter(|(at, _)| changed.covers_path(&[Value::UInt(**at)]))
                .map(|(at, value)| (*at, *value))
                .collect();
            DeltaParts {
                region: encode("a test", &region),
                whole: Vec::new(),
            }
        }

        fn apply_deltas(&self, state: &[u8], deltas: &[Delta]) -> Vec<u8> {
            use crate::interpreter::Value;
            let mut map: std::collections::BTreeMap<u64, u64> = decode("a test", state);
            for delta in deltas {
                map.retain(|at, _| {
                    let path = [Value::UInt(*at)];
                    !delta.changed.covers_path(&path) && !delta.removed.covers_path(&path)
                });
                map.extend(decode::<std::collections::BTreeMap<u64, u64>>(
                    "a test",
                    &delta.region,
                ));
            }
            encode("a test", &map)
        }

        fn restore(&mut self, _state: &[u8]) {
            unreachable!("no durable run restores a test breaker")
        }
    }

    /// A keyed breaker over keys `0..keys`, captured at key 0 of a durable run, with its base
    /// written. The first copy starts the breaker gathering its changes and finds the whole state
    /// the run started from, which it does not write. The second writes the base.
    fn keyed(keys: u64, forget: Option<u64>) -> (Arc<MemoryStore>, Arc<Capture>, Keyed) {
        let (store, shared) = shared();
        let breaker = Keyed::new(forget);
        breaker
            .state
            .lock()
            .unwrap()
            .0
            .extend((0..keys).map(|at| (at, at)));
        let capture = capture(&Arc::new(shared), 0, &breaker);
        record(&capture, &breaker);
        assert_eq!(store.pending(), 0, "the start state needs no record");
        record(&capture, &breaker);
        assert_eq!(chain(&capture), (1, 0));
        (store, capture, breaker)
    }

    /// Copy `breaker` as an operation's end does, whether or not something touched it.
    fn record(capture: &Arc<Capture>, breaker: &Keyed) {
        capture.touch();
        capture.write_copies(
            vec![(capture.clone(), super::copy_touched(capture, breaker))],
            Vec::new(),
            super::Drain::Given,
        );
    }

    /// The chain of the latest record: its generation and how many deltas follow its base.
    fn chain(capture: &Capture) -> (u64, u64) {
        let Recorded::Breaker(recorded) = &capture.last().record else {
            unreachable!("a breaker's capture records a breaker")
        };
        (recorded.chain.generation, recorded.chain.deltas)
    }

    /// The state a recovery reads back from `store`'s durable records of breaker 0.
    fn recovered(store: &MemoryStore, breaker: &Keyed) -> Vec<u8> {
        let (_, mut records) = store.crashed().open(0).expect("the same program opens");
        let base: super::BreakerRecord = decode(
            "a breaker record",
            &records
                .remove(&super::CheckpointKey::Breaker(0))
                .expect("a base"),
        );
        let mut chains = crate::interpreter::durability::deltas_by_breaker(&mut records);
        let deltas: Vec<Delta> = crate::interpreter::durability::following(
            chains.remove(&0).unwrap_or_default(),
            base.generation,
        )
        .into_iter()
        .map(|record| record.delta)
        .collect();
        breaker.apply_deltas(&base.state, &deltas)
    }

    #[test]
    fn a_base_and_its_deltas_recover_the_state() {
        let (store, capture, breaker) = keyed(1000, None);
        for at in 0..10 {
            breaker.set(at % 4, Some(at + 100));
            if at % 3 == 0 {
                breaker.set(at + 10, None);
            }
            record(&capture, &breaker);
        }
        assert_eq!(chain(&capture), (1, 10), "one base, then a delta per copy");
        store.flush();
        assert_eq!(recovered(&store, &breaker), breaker.checkpoint());
    }

    #[test]
    fn a_copy_of_no_change_writes_nothing() {
        let (store, capture, breaker) = keyed(100, None);
        breaker.set(1, Some(7));
        record(&capture, &breaker);
        store.flush();
        record(&capture, &breaker);
        assert_eq!(store.pending(), 0, "an empty change set writes no delta");
        assert_eq!(chain(&capture), (1, 1));
    }

    /// A copy of a touched breaker that names no change cuts nothing: it neither encodes the
    /// region nor the whole parts.
    #[test]
    fn a_touch_with_no_change_cuts_nothing() {
        let (store, capture, breaker) = keyed(100, None);
        store.flush();
        let cuts = breaker.cuts.load(Ordering::SeqCst);
        for _ in 0..5 {
            record(&capture, &breaker);
        }
        assert_eq!(breaker.cuts.load(Ordering::SeqCst), cuts);
        assert_eq!(store.pending(), 0);
        breaker.set(1, Some(7));
        record(&capture, &breaker);
        assert_eq!(breaker.cuts.load(Ordering::SeqCst), cuts + 1);
    }

    #[test]
    fn a_base_follows_a_full_chain() {
        let (store, capture, breaker) = keyed(1000, None);
        for at in 0..super::DELTAS_PER_BASE {
            breaker.set(0, Some(at + 1000));
            record(&capture, &breaker);
        }
        assert_eq!(chain(&capture), (1, super::DELTAS_PER_BASE));
        breaker.set(0, Some(0));
        record(&capture, &breaker);
        assert_eq!(
            chain(&capture),
            (2, 0),
            "the copy after a full chain is a base"
        );
        store.flush();
        assert_eq!(recovered(&store, &breaker), breaker.checkpoint());
    }

    #[test]
    fn a_base_follows_deltas_larger_than_it() {
        let (store, capture, breaker) = keyed(2, None);
        for at in 10..50 {
            breaker.set(at, Some(at));
        }
        record(&capture, &breaker);
        assert_eq!(chain(&capture), (1, 1));
        breaker.set(0, Some(7));
        record(&capture, &breaker);
        assert_eq!(
            chain(&capture),
            (2, 0),
            "the chain's bytes exceed the base's"
        );
        store.flush();
        assert_eq!(recovered(&store, &breaker), breaker.checkpoint());
    }

    /// A later base removes the records of the earlier chain, and a crash that loses part of the
    /// later chain recovers the base and the deltas that are durable.
    #[test]
    fn a_base_removes_the_deltas_of_the_earlier_chain() {
        let (store, capture, breaker) = keyed(1000, None);
        for at in 0..super::DELTAS_PER_BASE + 3 {
            breaker.set(at % 7, Some(at + 1000));
            record(&capture, &breaker);
        }
        assert_eq!(chain(&capture), (2, 2));
        store.flush();
        let (_, mut records) = store.crashed().open(0).expect("the same program opens");
        let chains = crate::interpreter::durability::deltas_by_breaker(&mut records);
        assert_eq!(
            chains[&0].keys().copied().collect::<Vec<_>>(),
            [0, 1],
            "the store holds the chain of the latest base alone"
        );
        let expected = breaker.checkpoint();
        breaker.set(1, Some(1));
        record(&capture, &breaker);
        assert_eq!(
            recovered(&store, &breaker),
            expected,
            "the last delta is not durable"
        );
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "a delta applied to the latest record's state is a fresh checkpoint")]
    fn a_change_left_out_of_the_change_set_fails_the_debug_check() {
        let (_store, capture, breaker) = keyed(10, Some(3));
        breaker.set(1, Some(10));
        breaker.set(3, Some(30));
        record(&capture, &breaker);
    }
}
