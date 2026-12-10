//! Each breaker's record, written as the breaker's operations end (`docs/durability.md`, "The
//! implementation").
//!
//! An operation is a consume, a finish, a pull, an acknowledgement or a release that reaches a
//! breaker or a root, or a borrow of a store. It runs between [`begin`] and one of the `Operation`
//! ends, and carries a token. A gate tags each release it holds with the tokens of the operations
//! the release rests on ([`current`]): the innermost operation on the thread, which is the one of
//! the breaker that issued the release, or the tokens [`as_issued`] names. The end copies the
//! breaker's issued releases and then its state. It writes them as the breaker's record where they
//! differ from its latest one, with the token, and the commit that makes the record durable covers
//! the token. Where the copy is unchanged, the token waits on the breaker's latest record. A gate
//! passes the release on once every token it rests on is covered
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
//! the breaker ([`Last::deferred`]), and the last end's copy covers it.
//!
//! A store and the breakers beneath it are one [`Group`]: an operation on a member leaves its
//! token with the store, and the end of the store's next borrow copies the whole group as one
//! batch ([`Operation::end_group`]). The groups of the stores one store encloses write to that
//! store's file ([`Capture::file`]). A group's copy waits while the copy of a group in its file
//! that some path reaches beneath its store is pending ([`Enclosure`]).
//! The batch holds the members that something touched since their last copy ([`Capture::touch`]):
//! a use of the store's borrow touches the store, and an operation's begin touches its breaker. A
//! member that another producer owns is copied every time ([`copy_group`]).
//!
//! A breaker's copies and writes take its [`Capture`]'s lock, so the committer takes the breaker's
//! batches in the order of its copies, and the storage's latest record of a key is its latest
//! copy.

use std::cell::RefCell;
#[cfg(debug_assertions)]
use std::collections::HashMap;
#[cfg(debug_assertions)]
use std::sync::atomic::AtomicU64;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError, Weak};

use super::CheckpointCommitter;
use super::committer::Written;
use super::records::{Batch, CheckpointError, CheckpointFile, CheckpointKey, Removal};
use super::{Identity, SinkRecord, inputs_of};
use crate::interpreter::TileGuard;
use crate::interpreter::tile_operators::Changes;
use crate::interpreter::tile_operators::StoreCell;
use crate::interpreter::tile_operators::checkpoint::encode;
use crate::interpreter::tile_operators::{
    BreakingProducer, KeyFilter, KeyedParts, Part, TileProducer,
};

/// What every capture of one durable run writes through, and where its operations' tokens come
/// from.
pub(crate) struct Recorder {
    committer: Arc<CheckpointCommitter>,
}

impl Recorder {
    pub(super) fn new(committer: Arc<CheckpointCommitter>) -> Self {
        Self { committer }
    }

    /// A new token, uncovered.
    fn token(&self) -> u64 {
        self.committer.tokens().mint()
    }

    /// A token that durable records cover already: a holder's release onward, once its gate passes
    /// on what a durable record covers, which recovery replays through the holder.
    pub(super) fn covered_token(&self) -> u64 {
        let token = self.token();
        self.committer.cover(None, vec![token]);
        token
    }

    /// Whether a durable record covers the release tagged `token`.
    pub(crate) fn covered(&self, token: u64) -> bool {
        self.committer.tokens().covered(token)
    }

    /// How many tokens are uncovered.
    #[cfg(test)]
    fn uncovered_len(&self) -> usize {
        self.committer.tokens().uncovered_len()
    }

    /// Write `batch` to `file`, whose commit covers `tokens`, answering its handle, or `None` where
    /// the committer refuses it. The committer keeps the refusal for the run
    /// ([`CheckpointCommitter::failure`]) and refuses every later write, so `tokens` stay uncovered
    /// and no gate passes on a release the batch would have covered.
    fn write(&self, file: CheckpointFile, batch: Batch, tokens: Vec<u64>) -> Option<Arc<Written>> {
        self.committer.write(file, batch, tokens).ok()
    }

    /// Cover `tokens` once `latest` is durable ([`CheckpointCommitter::cover`]).
    fn cover(&self, latest: Option<&Arc<Written>>, tokens: Vec<u64>) {
        self.committer.cover(latest, tokens);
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
    /// How many copies and skips of the breaker have reached the point where a debug build may
    /// check its parts ([`check_due`](Self::check_due)).
    #[cfg(debug_assertions)]
    checks: AtomicU64,
}

/// A store's group: the store and the breakers beneath it down to the next store, whose records
/// are written together, so a crash keeps all of them as of one moment or none. A transaction's
/// store counts the proposals of each writer it has attempted, and a writer's record older than
/// the store's would number a recovered proposal below that count.
///
/// An operation on a member is covered through the group: its token waits on the head
/// ([`Last::deferred`]) until the store's next borrow ends ([`Operation::end_group`]) or a pass
/// after a commit retries the copy ([`Capture::retry`]).
struct Group {
    store: Weak<crate::interpreter::tile_operators::Store>,
    /// The store's capture, `None` on the store's own.
    head: Option<Arc<Capture>>,
    /// The file the group's records are written to: the file of the outermost store whose group
    /// encloses the store, or the store's own where none does ([`Capture::file`]).
    file: CheckpointFile,
    /// On the store's own capture, the nested and the enclosing stores in its file ([`Enclosure`]),
    /// set once after the run's walk ([`Capture::enclose`]).
    enclosure: OnceLock<Enclosure>,
}

/// Where a store's group sits among the groups that share its file ([`Group::file`]).
struct Enclosure {
    /// The stores in this store's file that some path reaches beneath this store, whose answers
    /// this store's record can rest on. This store's copy is written only once none of theirs is
    /// pending ([`Operation::end_group`]).
    /// They are in order of how many stores read each beneath them, fewest first.
    nested: Vec<Arc<Capture>>,
    /// The stores in this store's file that some path reaches this store beneath, innermost first:
    /// the one that the most stores read beneath them first.
    /// A copy of this group that writes its batch retries each of theirs that waits. Each of them
    /// holds this store's capture in its `nested`, so these are weak.
    enclosing: Vec<Weak<Capture>>,
}

enum Of {
    /// A breaker.
    Breaker { identity: Identity },
    /// A sink, by the root it pulls, and whether a run sent its output, a `main` output or a
    /// sink, the terminal answer: the recorded value at the start, set as the run sends it.
    Sink { sent_terminal: AtomicBool },
}

struct Last {
    record: Recorded,
    /// The batch of the latest record, `None` where it is the state the run started from.
    latest: Option<Arc<Written>>,
    /// Tokens of operations whose copy was deferred, which the next copy covers.
    deferred: Vec<u64>,
    /// Whether a group's copy has taken `deferred` and not yet written its record or put the
    /// tokens back ([`Operation::end_group`]). The latest record then misses changes that
    /// `deferred` no longer shows.
    copying: bool,
}

enum Recorded {
    Breaker(BreakerLast),
    Sink(SinkRecord),
}

/// What the storage holds of a breaker, as of its latest record.
struct BreakerLast {
    released: Vec<TileGuard>,
    /// Whether the next copy writes every part: the storage holds no record of the breaker, or a
    /// discarded copy took the breaker's changes.
    rewrite: bool,
    /// Every part as the latest record holds it, which a debug build compares with a fresh
    /// encoding at some copies and skips ([`Capture::check_due`]).
    #[cfg(debug_assertions)]
    parts: HashMap<Part, Vec<u8>>,
}

/// A copy of a breaker, taken while it is held exclusively ([`copy`]).
enum Copied {
    /// The latest record still holds every part of the breaker and its released guards.
    Unchanged,
    /// What the batch writes: the identity on a copy of every part, the released guards where
    /// they moved, the unkeyed part where it changed, the keyed parts that changed, and the keys of
    /// the parts the breaker dropped, listed or named by the filters in `removals`, which the batch
    /// applies before its writes.
    Parts {
        identity: bool,
        released: Vec<TileGuard>,
        released_moved: bool,
        unkeyed: Option<Vec<u8>>,
        put: KeyedParts,
        delete: Vec<Vec<u8>>,
        removals: Vec<KeyFilter>,
    },
}

impl Capture {
    /// The capture of the breaker at `key`. With `recovered`, the storage holds a record of the
    /// breaker, which released the guards `recovered` holds. Without, the next copy writes every
    /// part.
    pub(super) fn breaker(
        recorder: &Arc<Recorder>,
        key: usize,
        identity: Identity,
        breaker: &dyn BreakingProducer,
        recovered: Option<super::Recovered>,
    ) -> Arc<Self> {
        let rewrite = recovered.is_none();
        let released = recovered.unwrap_or_else(|| inputs_of(breaker));
        Arc::new(Self {
            recorder: recorder.clone(),
            key,
            of: Of::Breaker { identity },
            last: Mutex::new(Last {
                record: Recorded::Breaker(BreakerLast {
                    released,
                    rewrite,
                    #[cfg(debug_assertions)]
                    parts: encode_all(breaker),
                }),
                latest: None,
                deferred: Vec::new(),
                copying: false,
            }),
            group: OnceLock::new(),
            touched: AtomicBool::new(true),
            operations: Mutex::new(0),
            #[cfg(debug_assertions)]
            checks: AtomicU64::new(0),
        })
    }

    /// The capture of the root at `key`, whose latest record is `record`.
    pub(super) fn sink(recorder: &Arc<Recorder>, key: usize, record: SinkRecord) -> Arc<Self> {
        Arc::new(Self {
            recorder: recorder.clone(),
            key,
            of: Of::Sink {
                sent_terminal: AtomicBool::new(record.sent_terminal),
            },
            last: Mutex::new(Last {
                record: Recorded::Sink(record),
                latest: None,
                deferred: Vec::new(),
                copying: false,
            }),
            group: OnceLock::new(),
            touched: AtomicBool::new(true),
            operations: Mutex::new(0),
            #[cfg(debug_assertions)]
            checks: AtomicU64::new(0),
        })
    }

    /// Join the group of `store`, whose capture is `head`, `None` where this is the store's own and
    /// no other store's group encloses it. The group writes to its head's file.
    pub(super) fn join(&self, store: &StoreCell, head: Option<Arc<Capture>>) {
        let file = head
            .as_ref()
            .map_or(CheckpointFile::Group(self.key), |head| head.file());
        self.set_group(Group {
            store: Arc::downgrade(store),
            head,
            file,
            enclosure: OnceLock::new(),
        });
    }

    /// Head the group of `store`, which the group of the store `outermost` captures encloses, with
    /// no store enclosing `outermost`. The group writes to `outermost`'s file.
    pub(super) fn join_nested(&self, store: &StoreCell, outermost: &Capture) {
        debug_assert!(
            outermost.is_store() && outermost.file() == CheckpointFile::Group(outermost.key),
            "a nested store's group writes to the file of the outermost store enclosing it"
        );
        self.set_group(Group {
            store: Arc::downgrade(store),
            head: None,
            file: outermost.file(),
            enclosure: OnceLock::new(),
        });
    }

    fn set_group(&self, group: Group) {
        let joined = self.group.set(group);
        assert!(joined.is_ok(), "a breaker joins one group, once");
    }

    /// Name the stores that some path reaches beneath this store, `nested`, and the stores that
    /// some path reaches this store beneath, `enclosing`, innermost first. Only those that write to
    /// this store's file are kept: the order of writes is an order of durability only within a
    /// file. Each pending copy of a kept nested group holds this store's copy back, and this
    /// store's copy retries each kept enclosing copy that waits ([`Operation::end_group`]).
    pub(super) fn enclose(&self, nested: Vec<Arc<Capture>>, enclosing: Vec<Weak<Capture>>) {
        let group = self
            .group
            .get()
            .expect("a store encloses other stores once it heads its group");
        debug_assert!(
            group.head.is_none(),
            "only a store's group encloses other stores"
        );
        let shares_file = |store: &Capture| {
            debug_assert!(
                store.is_store(),
                "only a store heads a group that another store's group waits for or retries"
            );
            store.file() == group.file
        };
        assert!(
            !nested
                .iter()
                .any(|store| std::ptr::eq(Arc::as_ptr(store), self)),
            "no store reads beneath itself: a store in its own nested set never writes its copy"
        );
        let nested: Vec<Arc<Capture>> = nested
            .into_iter()
            .filter(|store| shares_file(store))
            .collect();
        let enclosing: Vec<Weak<Capture>> = enclosing
            .into_iter()
            .filter(|store| store.upgrade().is_some_and(|store| shares_file(&store)))
            .collect();
        assert!(
            group.enclosure.set(Enclosure { nested, enclosing }).is_ok(),
            "a store names the stores it encloses once"
        );
    }

    /// The nested stores ([`Enclosure::nested`]).
    fn nested(&self) -> &[Arc<Capture>] {
        self.group
            .get()
            .and_then(|group| group.enclosure.get())
            .map_or(&[], |enclosure| enclosure.nested.as_slice())
    }

    /// Retry the copy of each enclosing store's group that waits, innermost first
    /// ([`enclose`](Self::enclose)). A copy of this store's group calls it once its batch is
    /// written, since a pending copy of this group may be what held theirs back.
    fn retry_enclosing(&self) {
        let Some(enclosure) = self.group.get().and_then(|group| group.enclosure.get()) else {
            return;
        };
        for store in enclosure.enclosing.iter().filter_map(Weak::upgrade) {
            if store.deferred() {
                store.retry();
            }
        }
    }

    /// Retry the pending copy of each nested store's group ([`Enclosure::nested`]), innermost
    /// first.
    fn retry_nested(&self) {
        for nested in self.nested().iter().rev() {
            if nested.copy_pending() {
                nested.retry();
            }
        }
    }

    /// Whether no copy of a nested store's group is pending, retrying each pending one once before
    /// answering `false`.
    fn nested_settled(&self) -> bool {
        if !self.nested_copy_pending() {
            return true;
        }
        self.retry_nested();
        !self.nested_copy_pending()
    }

    /// Whether a copy of this store's group is pending: an operation left a token for it, or a
    /// copy has taken the tokens and not written its batch yet. The latest written batch then
    /// misses a change that an operation on the group made.
    fn copy_pending(&self) -> bool {
        let last = self.last();
        !last.deferred.is_empty() || last.copying
    }

    /// Whether a copy of any nested store's group is pending ([`copy_pending`](Self::copy_pending)).
    fn nested_copy_pending(&self) -> bool {
        self.nested().iter().any(|store| store.copy_pending())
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

    /// The file this breaker's or root's records are written to ([`CheckpointFile`]): a breaker's
    /// group's, which it joins before any operation on it ends, its own where it is in no group,
    /// or the root's own. The groups of the stores one store encloses write to that store's file
    /// ([`join_nested`](Self::join_nested)).
    fn file(&self) -> CheckpointFile {
        match &self.of {
            Of::Sink { .. } => CheckpointFile::Sink(self.key),
            Of::Breaker { .. } => self
                .group
                .get()
                .map_or(CheckpointFile::Group(self.key), |group| group.file),
        }
    }

    /// The file this breaker's or root's records are written to ([`file`](Self::file)).
    #[cfg(test)]
    pub(super) fn file_for_test(&self) -> CheckpointFile {
        self.file()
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
        let latest = {
            let last = self.last();
            if !last.deferred.is_empty() || last.copying {
                return Ok(false);
            }
            last.latest.clone()
        };
        match latest {
            // The committer answers a durable record first, and its refusal only where the record
            // is not durable.
            Some(latest) => self.recorder.committer.wait_durable(&latest)?,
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
            sent_terminal: self.sent_terminal(),
        }
    }

    /// Whether a run sent the root's output its terminal answer, this one or the one its record is
    /// of.
    ///
    /// # Panics
    ///
    /// Where this is a breaker's capture.
    pub(crate) fn sent_terminal(&self) -> bool {
        let Of::Sink { sent_terminal } = &self.of else {
            unreachable!("only a root's capture records a terminal answer")
        };
        sent_terminal.load(Ordering::SeqCst)
    }

    /// Record that the run sent the root's output its terminal answer. The root's next copy holds
    /// it.
    ///
    /// # Panics
    ///
    /// Where this is a breaker's capture.
    pub(crate) fn send_terminal(&self) {
        let Of::Sink { sent_terminal } = &self.of else {
            unreachable!("only a root's capture records a terminal answer")
        };
        sent_terminal.store(true, Ordering::SeqCst);
    }

    /// Write the `copies` that differ from their breakers' latest records as one batch, whose
    /// commit covers `tokens`. Where every copy is unchanged, `tokens` wait on the latest of the
    /// breakers' latest batches. A copy of [`Copied::Unchanged`] writes nothing, and neither does a
    /// base equal to the latest record. With [`Drain::Deferred`], cover every deferred token of
    /// those breakers the same way: the caller holds the one copied breaker exclusively from its
    /// copy through this call, so a token deferred on it before this call rests on a change the
    /// copy holds. A group's copy releases each member as it copies it, so it names its tokens
    /// instead ([`Operation::end_group`]).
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
        let mut batch = Batch::default();
        let mut changed = Vec::new();
        #[cfg(debug_assertions)]
        let mut new_parts = Vec::new();
        let mut covering: Option<&Arc<Written>> = None;
        for (at, (capture, copy)) in copies.into_iter().enumerate() {
            let Of::Breaker { identity, .. } = &capture.of else {
                unreachable!("a breaker's capture copies a breaker")
            };
            let (write_identity, released, released_moved, unkeyed, put, delete, removals) =
                match copy {
                    Copied::Unchanged => {
                        covering = later(covering, lasts[at].latest.as_ref());
                        continue;
                    }
                    Copied::Parts {
                        identity,
                        released,
                        released_moved,
                        unkeyed,
                        put,
                        delete,
                        removals,
                    } => (
                        identity,
                        released,
                        released_moved,
                        unkeyed,
                        put,
                        delete,
                        removals,
                    ),
                };
            #[cfg(debug_assertions)]
            new_parts.push((
                at,
                removals.clone(),
                unkeyed.clone(),
                put.clone(),
                delete.clone(),
            ));
            batch
                .removals
                .extend(removals.into_iter().map(|covers| Removal {
                    breaker: capture.key,
                    covers,
                }));
            if write_identity {
                batch.writes.push((
                    CheckpointKey::Identity(capture.key),
                    Some(encode("a breaker identity", identity)),
                ));
            }
            if released_moved {
                batch.writes.push((
                    CheckpointKey::Released(capture.key),
                    Some(encode("a breaker's released guards", &released)),
                ));
            }
            if let Some(unkeyed) = unkeyed {
                batch
                    .writes
                    .push((CheckpointKey::unkeyed(capture.key), Some(unkeyed)));
            }
            for (key, bytes) in put {
                batch.writes.push((
                    CheckpointKey::Part {
                        breaker: capture.key,
                        part: Part::Key(key),
                    },
                    Some(bytes),
                ));
            }
            for key in delete {
                batch.writes.push((
                    CheckpointKey::Part {
                        breaker: capture.key,
                        part: Part::Key(key),
                    },
                    None,
                ));
            }
            changed.push((at, released));
        }
        let mut tokens = tokens;
        if drain == Drain::Deferred {
            for last in &lasts {
                tokens.extend(&last.deferred);
            }
        }
        if batch.is_empty() {
            let covering = covering.cloned();
            self.recorder.cover(covering.as_ref(), tokens);
        } else {
            // The batch is later than every breaker's latest, so its commit makes each of them
            // durable too: the committer commits its batches in the order written.
            let file = captures[0].file();
            debug_assert!(
                captures.iter().all(|capture| capture.file() == file),
                "a batch copies the breakers of one file"
            );
            let Some(written) = self.recorder.write(file, batch, tokens) else {
                // Each refused copy took its breaker's changes, which the record its capture holds
                // does not have, so the breaker's next copy writes every part.
                for (at, _) in changed {
                    if let Recorded::Breaker(last) = &mut lasts[at].record {
                        last.rewrite = true;
                    }
                }
                return;
            };
            for (at, released) in changed {
                let Recorded::Breaker(last) = &mut lasts[at].record else {
                    unreachable!("a breaker's capture records a breaker")
                };
                last.released = released;
                last.rewrite = false;
                lasts[at].latest = Some(written.clone());
            }
            #[cfg(debug_assertions)]
            for (at, removals, unkeyed, put, delete) in new_parts {
                if let Recorded::Breaker(last) = &mut lasts[at].record {
                    apply_copy(&mut last.parts, &removals, unkeyed.as_ref(), &put, &delete);
                }
            }
        }
        if drain == Drain::Deferred {
            for last in &mut lasts {
                last.deferred.clear();
            }
        }
    }

    /// Whether a debug build checks the breaker's recorded parts against a fresh encoding at this
    /// copy or skip ([`check_parts`]): at the first, the second, the fourth, and so on. A check
    /// encodes every part, so checking at every copy would cost a copy the whole state. A recorded
    /// part that a missed change left stale stays stale until a later change rewrites it, so a
    /// later check finds it unless such a change comes first.
    #[cfg(debug_assertions)]
    fn check_due(&self) -> bool {
        (self.checks.fetch_add(1, Ordering::Relaxed) + 1).is_power_of_two()
    }

    /// Have the next copy write every part: a copy that took the breaker's changes was
    /// discarded.
    fn rebase(&self) {
        if let Recorded::Breaker(last) = &mut self.last().record {
            last.rewrite = true;
        }
    }
}

/// The later of two batches, either of which may be absent.
fn later<'a>(a: Option<&'a Arc<Written>>, b: Option<&'a Arc<Written>>) -> Option<&'a Arc<Written>> {
    match (a, b) {
        (Some(a), Some(b)) => Some(Written::later(a, b)),
        (a, b) => a.or(b),
    }
}

/// Which tokens [`Capture::write_copies`] covers besides the ones it is given.
#[derive(PartialEq)]
enum Drain {
    /// Every token deferred on a copied breaker.
    Deferred,
    /// None.
    Given,
}

/// `breaker`'s issued releases and then the parts that changed since the latest record of
/// `capture` ([`Checkpointed::take_changes`]), or every part where the storage holds no record to
/// change. A breaker releases a region only once its state holds what it needs of it, so parts
/// copied after the releases cover them. The caller holds `breaker` exclusively.
///
/// # Panics
///
/// In a debug build, at a copy that checks ([`Capture::check_due`]), where the parts the latest
/// record holds, with this copy's applied, differ from a fresh encoding of every part
/// ([`check_parts`]).
fn copy(capture: &Capture, breaker: &dyn BreakingProducer) -> Copied {
    let released = inputs_of(breaker);
    let changes = breaker.take_changes();
    let last = capture.last();
    let Recorded::Breaker(recorded) = &last.record else {
        unreachable!("a breaker's capture records a breaker")
    };
    let every = recorded.rewrite || matches!(changes, Changes::Every);
    // A copy of every part removes every keyed record the storage holds of the breaker first, so a
    // part the breaker dropped since does not stay.
    let (put, delete, removals, unkeyed_changed) = match changes {
        Changes::Since {
            changed,
            removed,
            removed_where,
            unkeyed,
        } if !every => (changed, removed, removed_where, unkeyed),
        _ => {
            let every_key: KeyFilter = Arc::new(|_: &[u8]| true);
            (breaker.keyed_parts(), Vec::new(), vec![every_key], true)
        }
    };
    let released_moved = every || released != recorded.released;
    if put.is_empty()
        && delete.is_empty()
        && removals.is_empty()
        && !unkeyed_changed
        && !released_moved
    {
        #[cfg(debug_assertions)]
        if capture.check_due() {
            check_parts(breaker, &recorded.parts);
        }
        return Copied::Unchanged;
    }
    #[cfg(debug_assertions)]
    let mut checked = capture.check_due().then(|| recorded.parts.clone());
    drop(last);
    let unkeyed = unkeyed_changed.then(|| breaker.encode_unkeyed());
    #[cfg(debug_assertions)]
    if let Some(parts) = &mut checked {
        apply_copy(parts, &removals, unkeyed.as_ref(), &put, &delete);
        check_parts(breaker, parts);
    }
    Copied::Parts {
        identity: every,
        released,
        released_moved,
        unkeyed,
        put,
        delete,
        removals,
    }
}

/// Apply to `parts`, a debug build's copy of a breaker's latest record, a copy's writes in the
/// order its batch applies them: the removals, the unkeyed part, the keyed parts, and the deletes.
#[cfg(debug_assertions)]
fn apply_copy(
    parts: &mut HashMap<Part, Vec<u8>>,
    removals: &[KeyFilter],
    unkeyed: Option<&Vec<u8>>,
    put: &KeyedParts,
    delete: &[Vec<u8>],
) {
    parts.retain(|part, _| match part {
        Part::Unkeyed => true,
        Part::Key(key) => !removals.iter().any(|covers| covers(key)),
    });
    if let Some(unkeyed) = unkeyed {
        parts.insert(Part::Unkeyed, unkeyed.clone());
    }
    for (key, bytes) in put {
        parts.insert(Part::Key(key.clone()), bytes.clone());
    }
    for key in delete {
        parts.remove(&Part::Key(key.clone()));
    }
}

/// Every part of `breaker`, encoded.
#[cfg(debug_assertions)]
fn encode_all(breaker: &dyn BreakingProducer) -> HashMap<Part, Vec<u8>> {
    breaker
        .keyed_parts()
        .into_iter()
        .map(|(key, bytes)| (Part::Key(key), bytes))
        .chain([(Part::Unkeyed, breaker.encode_unkeyed())])
        .collect()
}

/// In a debug build, check that `parts` holds every part of `breaker` as a fresh encoding does,
/// part by part ([`Checkpointed::same_part`]).
///
/// # Panics
///
/// Where a part differs, or `parts` holds a key the breaker does not or lacks one it does.
#[cfg(debug_assertions)]
fn check_parts(breaker: &dyn BreakingProducer, parts: &HashMap<Part, Vec<u8>>) {
    let fresh = encode_all(breaker);
    let differ: Vec<&Part> = fresh
        .keys()
        .chain(parts.keys())
        .filter(|part| match (fresh.get(*part), parts.get(*part)) {
            (Some(fresh), Some(recorded)) => !breaker.same_part(part, recorded, fresh),
            _ => true,
        })
        .collect();
    assert!(
        differ.is_empty(),
        "{}'s recorded parts are a fresh encoding of its state: {} recorded, {} fresh, differing \
         {differ:?}",
        breaker.name(),
        parts.len(),
        fresh.len()
    );
}

/// [`copy`] where something touched `breaker` since its latest copy ([`Capture::touch`]), and
/// [`Copied::Unchanged`] otherwise. The flag is cleared while no operation on the breaker is in
/// flight and none can begin: a change made before it is in the copy, and one made after it
/// touches the breaker again.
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

// shared-state-ok: the tokens of the operations running on this thread, which a release issued
// inside one reads to tag what the gate holds. The release paths take no context parameter to
// carry them; what crosses it is operation tokens, never a tile.
thread_local! {
    // shared-state-ok: the stack itself, for the reason on the macro above.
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

/// Whether this thread is replaying a durable run's recorded releases ([`Recovery`]). Only a
/// build with debug assertions asks, to check that nothing reads a position the replay rebuilt.
#[cfg(debug_assertions)]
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
    /// copy the breaker while holding the count's lock, and cover every token left on it. The
    /// copy is skipped where nothing touched the breaker since its latest copy ([`copy_touched`]);
    /// every operation's begin touches its breaker. Where others are in flight, leave the token on
    /// the breaker for the copy the last of them takes. A member of a store's group leaves its
    /// token with the store instead.
    pub(crate) fn end(mut self, breaker: &dyn BreakingProducer) {
        let token = self.token;
        let capture = self.capture.clone();
        let operations = self.pop();
        if Self::defer_to_group(&capture, token) {
            // The group's copy skips an untouched member reached through a shared handle, and
            // finds no operation in flight on a member only once the count is zero, which it
            // checks without waiting. A gate holds a release resting on the token until then, and
            // a transaction drive's superseded rows wait behind such gates.
            capture.touch();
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
            vec![(capture.clone(), copy_touched(&capture, breaker))],
            vec![token],
            Drain::Deferred,
        );
        drop(operations);
    }

    /// End the operation on a store, which the caller borrows: copy the store's group as one
    /// batch, and cover the operation and every member operation that waits on the group.
    /// Where a member is held elsewhere, the copy waits for the next borrow or the next pass.
    ///
    /// The waiting tokens are taken before the copies: a member's operation leaves its token
    /// after the change it made, so a copy taken after the token was left holds the change.
    ///
    /// The copy is written only once no nested store's group ([`Enclosure::nested`]) has a copy
    /// pending ([`Capture::copy_pending`]), so the nested groups' batches precede it in the file
    /// they share. The end first retries each pending nested copy, innermost first, and retries them
    /// once more before it discards its copies. A copy that writes its batch retries the copy of
    /// each enclosing group that waits ([`Capture::retry_enclosing`]).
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
        self.capture.retry_nested();
        let mut tokens = {
            let mut last = self.capture.last();
            last.copying = true;
            std::mem::take(&mut last.deferred)
        };
        tokens.push(self.token);
        let mut group = Vec::new();
        // A member's state holds what it read from a nested group only after the operation on the
        // nested group ended, and that end left a token on the nested store or wrote the nested
        // group's batch. So where no nested copy is pending once the copies are taken, every
        // nested change a copy holds is in a batch written before this one. A nested copy that a
        // retry writes after the copies holds every change they read. The check before the copies
        // only spares copies that would be discarded. `nested_pending` says whether a nested
        // group's pending copy, rather than a busy member, holds the copy back.
        let (copied, nested_pending) = if self.capture.nested_copy_pending() {
            (false, true)
        } else {
            let copied = copy_group(store, &self.capture, &mut group, true);
            (copied, copied && !self.capture.nested_settled())
        };
        let written = copied && !nested_pending;
        if written {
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
        self.capture.last().copying = false;
        // The nested copy that held this one back retries it once its batch is written, but that
        // retry finds this store borrowed, or no tokens deferred, where it ran before this copy
        // put them back. A pass after a commit retries every deferred copy, so one is asked for.
        if nested_pending {
            self.capture.recorder.committer.pass_again();
        }
        // A pending copy of this group may have held an enclosing group's copy back, which then
        // waits for the enclosing store's next borrow. Under steady load on this group, a borrow
        // of the enclosing store can find a copy of this group pending at every end, so this copy
        // retries theirs at once.
        if written {
            self.capture.retry_enclosing();
        }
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
            let Some(written) = self.capture.recorder.write(
                CheckpointFile::Sink(self.capture.key),
                Batch::of(vec![(
                    CheckpointKey::Sink(self.capture.key),
                    Some(encode("a sink record", &record)),
                )]),
                vec![self.token],
            ) else {
                return;
            };
            last.record = Recorded::Sink(record);
            last.latest = Some(written);
            return;
        }
        self.capture
            .recorder
            .cover(last.latest.as_ref(), vec![self.token]);
    }
}

impl Drop for Operation {
    /// An operation a panic cuts short leaves its token uncovered, so a gate holds its releases.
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
/// [`Capture::touched`] flag is clear is entered as [`Copied::Unchanged`] without a copy. A member
/// that some other producer owns is copied every time: that owner's operations and the pulls
/// through a fan-out above it reach it with no operation of its own.
fn copy_group(
    producer: &dyn TileProducer,
    head: &Arc<Capture>,
    group: &mut Vec<(Arc<Capture>, Copied)>,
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
        if !shared {
            capture.touch();
        }
        let copy = copy_touched(&capture, breaker);
        drop(operations);
        group.push((capture, copy));
    }
    let mut complete = true;
    complete &= producer.try_visit_input_producers(&mut |_, input| {
        complete &= copy_group(input, head, group, false);
    });
    complete
}

/// In a debug build, check that a fresh copy of each breaker a copy skips equals its latest
/// record. A change that reaches a breaker without touching it fails here, at the breaker's next
/// copy.
#[cfg(debug_assertions)]
fn verify_untouched(capture: &Capture, breaker: &dyn BreakingProducer) {
    // A refused write leaves the latest record behind the breaker, and the run ends at the
    // refusal.
    if capture.recorder.failure().is_some() {
        return;
    }
    let last = capture.last();
    let Recorded::Breaker(recorded) = &last.record else {
        unreachable!("a breaker's capture records a breaker")
    };
    assert!(
        recorded.released == inputs_of(breaker),
        "an untouched breaker's released guards are its latest record's: {}",
        breaker.name()
    );
    if capture.check_due() {
        check_parts(breaker, &recorded.parts);
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicU64, Ordering};

    use super::{Capture, Recorder, as_issued, current};
    use crate::interpreter::dispatcher::BreakerHandle;
    use crate::interpreter::durability::gate::ReleaseGate;
    use crate::interpreter::durability::{CheckpointCommitter, Forwarder, Passed, identity_of};
    use crate::interpreter::tile_operators::checkpoint::{decode, decode_key, encode, encode_key};
    use crate::interpreter::tile_operators::test_helpers::two_levels_of_ints;
    use crate::interpreter::tile_operators::{
        Breaker, BreakingProducer, Checkpointed, InputId, ProducerBase, Store, StoreCell,
        TileProducer, impl_producer_base, share_breaker,
    };
    use crate::interpreter::tile_operators::{Changes, KeyChanges, KeyedParts, Part};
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
        fn encode_unkeyed(&self) -> Vec<u8> {
            self.value.load(Ordering::SeqCst).to_le_bytes().to_vec()
        }

        fn decode_parts(
            &self,
            _: &[u8],
            _: KeyedParts,
        ) -> Result<crate::interpreter::tile_operators::DecodedParts, String> {
            unreachable!("no durable run restores a test breaker")
        }

        fn install_parts(&self, _: crate::interpreter::tile_operators::DecodedParts) {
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
        Capture::breaker(recorder, key, identity_of(breaker), breaker, None)
    }

    /// The state member `at`'s latest record holds.
    fn recorded(group: &Group, at: usize) -> u64 {
        recorded_value(&group.committer, at + 1)
    }

    /// The state the latest record of the counter at `key` holds.
    fn recorded_value(committer: &CheckpointCommitter, key: usize) -> u64 {
        let unkeyed = committer
            .latest(&super::CheckpointKey::unkeyed(key))
            .expect("the counter has a record");
        u64::from_le_bytes(unkeyed.as_slice().try_into().unwrap())
    }

    fn recorder() -> (Arc<CheckpointCommitter>, Recorder) {
        let committer = Arc::new(CheckpointCommitter::in_memory());
        committer
            .open(0)
            .expect("a committer over empty storage opens");
        (committer.clone(), Recorder::new(committer))
    }

    #[test]
    fn a_token_waits_on_its_batch_until_the_batch_is_durable() {
        let (committer, recorder) = recorder();
        let token = recorder.token();
        assert!(!recorder.covered(token), "a minted token");
        let written = recorder
            .write(
                super::CheckpointFile::Sink(0),
                super::Batch::of(vec![(super::CheckpointKey::Sink(0), Some(vec![0]))]),
                vec![token],
            )
            .expect("the committer takes the write");
        let unchanged = recorder.token();
        recorder.cover(Some(&written), vec![unchanged]);
        assert!(!recorder.covered(token) && !recorder.covered(unchanged));
        committer.flush();
        assert!(
            recorder.covered(token),
            "the batch's commit covers its token"
        );
        assert!(
            recorder.covered(unchanged),
            "the commit covers a token that waited on the batch"
        );
        let late = recorder.token();
        recorder.cover(Some(&written), vec![late]);
        assert!(
            recorder.covered(late),
            "a token waiting on a durable batch is covered at once"
        );
        assert!(
            recorder.covered(recorder.covered_token()),
            "a token of the start state is covered at once"
        );
    }

    /// Many operations, most of whose tokens no gate looks up, leave uncovered only the tokens
    /// whose batches are not durable yet.
    #[test]
    fn only_tokens_of_batches_not_yet_durable_stay_uncovered() {
        let group = Group::of(1);
        let mut first = None;
        for round in 0..10_000 {
            group.bump(0);
            let token = group.idle_borrow();
            first.get_or_insert(token);
            if round % 16 == 0 {
                group.committer.flush();
                assert_eq!(group.recorder.uncovered_len(), 0, "round {round}");
            }
        }
        group.committer.flush();
        let first = first.expect("a borrow ran");
        assert!(group.recorder.covered(first));
        let minted = group.recorder.token();
        assert!(
            !group.recorder.covered(minted),
            "a token stays uncovered until a commit covers it"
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

    /// The replay of recorded releases rests on no operation's token, even where it runs inside
    /// one, and the operation's tokens apply again once the replay ends.
    #[test]
    fn a_release_during_recovery_rests_on_no_token() {
        as_issued(vec![3], || {
            let recovery = super::Recovery::enter();
            assert!(current().is_empty(), "a replayed release rests on no token");
            #[cfg(debug_assertions)]
            assert!(super::recovering());
            drop(recovery);
            assert_eq!(current(), vec![3]);
        });
        #[cfg(debug_assertions)]
        assert!(!super::recovering(), "the replay has ended");
    }

    #[test]
    fn a_borrow_that_touches_no_member_writes_nothing_and_covers_its_token() {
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
        assert!(
            group.recorder.covered(token),
            "the token waits on the member's latest batch, which is durable"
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
    /// the last of them to end, which copies the breaker once and carries every token.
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
                        assert!(!recorder.covered(tokens[at]), "order {order:?}");
                    }
                }
                committer.flush();
                for token in tokens {
                    assert!(
                        recorder.covered(token),
                        "order {order:?}: the last end's copy covers token {token}"
                    );
                }
            }
        }
    }

    /// An operation that never reaches its end, as a panic leaves it, leaves its token uncovered,
    /// so a gate holds a release resting on it. It counts itself out of the operations in flight,
    /// so the next operation's end copies the breaker and carries the tokens left on it.
    #[test]
    fn an_operation_cut_short_leaves_its_token_uncovered() {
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
        assert!(recorder.covered(ended_token));
        assert!(recorder.covered(next_token));
        assert!(
            !recorder.covered(cut_short_token),
            "the token of an operation cut short is never covered"
        );
    }

    /// A refused write leaves the latest record where it was and its tokens uncovered, so no gate
    /// passes on a release the batch would have covered. A batch the storage refuses at its commit
    /// never becomes durable, so the tokens it carries are never covered.
    #[test]
    fn a_refused_write_leaves_every_token_it_would_have_covered_held() {
        let group = Group::of(1);
        group.committer.fail_commits();
        group.bump(0);
        let refused_at_commit = group.idle_borrow();
        group.committer.flush();
        assert!(matches!(
            group.recorder.failure(),
            Some(super::CheckpointError::Storage(_))
        ));
        assert!(!group.recorder.covered(refused_at_commit));
        group.bump(0);
        let refused_at_write = group.idle_borrow();
        assert!(
            !group.recorder.covered(refused_at_write),
            "a token whose write is refused stays uncovered"
        );
    }

    /// A storage failure refuses the write that follows it.
    #[test]
    fn a_write_after_a_storage_failure_leaves_its_token_uncovered() {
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
        assert!(!recorder.covered(failed_at_commit));
        let second = super::begin(&counter).expect("the run captures the breaker");
        let refused_at_write = second.token;
        counter.value.fetch_add(1, Ordering::SeqCst);
        super::end(Some(second), Some(&counter));
        assert!(!recorder.covered(refused_at_write));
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
        committer.fail_commits();
        change(&counters[1]);
        assert!(
            matches!(counters[0].1.wait_durable(), Ok(true)),
            "a record durable before the refusal stays durable"
        );
        assert!(matches!(
            counters[1].1.wait_durable(),
            Err(super::CheckpointError::Storage(_))
        ));
        assert!(
            matches!(
                counters[2].1.wait_durable(),
                Err(super::CheckpointError::Storage(_))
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
        /// A cyclic fan-out's slot, which reads a store.
        ReadsStore(StoreCell),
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
                EdgeKind::ReadsStore(_) => {}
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

        fn store_read(&self) -> Option<crate::interpreter::tile_operators::StoreRead> {
            match &self.kind {
                EdgeKind::ReadsStore(store) => {
                    Some(crate::interpreter::tile_operators::StoreRead {
                        fan: 0,
                        store: store.clone(),
                    })
                }
                _ => None,
            }
        }
    }

    /// A store reads beneath it every store that some path reaches, including one beneath a
    /// shared breaker that an earlier path reached first. Here the outer store `o` reads the
    /// shared memo `m` and then the store `s`, which reads `m` again, and `m` reads the store
    /// `n`. The walk does not go on beneath `m` at its second reach, and `n` is beneath `s` all
    /// the same.
    #[test]
    fn a_store_reads_beneath_it_a_store_under_a_breaker_reached_twice() {
        let n = Store::cell(Box::new(Counter::over(Vec::new())));
        let m = share_breaker(Counter::over(vec![Edge::boxed(EdgeKind::ReadsStore(
            n.clone(),
        ))]));
        let m_handle = m
            .shared_breaker()
            .cloned()
            .expect("the reader shares its breaker");
        let s = Store::cell(Box::new(Counter::over(vec![Edge::boxed(EdgeKind::Reads(
            m_handle,
        ))])));
        let o = Store::cell(Box::new(Counter::over(vec![
            m,
            Edge::boxed(EdgeKind::ReadsStore(s.clone())),
        ])));
        let root: crate::interpreter::sinks::ProducerSlot =
            Arc::new(std::sync::RwLock::new(Some(Box::new(Counter::over(vec![
                Edge::boxed(EdgeKind::ReadsStore(o.clone())),
            ])))));
        let mut beneath: Vec<(usize, Vec<usize>)> = Vec::new();
        assert!(crate::interpreter::durability::walk_roots_grouped(
            std::slice::from_ref(&root),
            &mut |_, group| {
                if let crate::interpreter::durability::Group::Head {
                    store,
                    beneath: below,
                    ..
                } = group
                {
                    let mut below: Vec<usize> = below.into_iter().flatten().copied().collect();
                    below.sort_unstable();
                    beneath.push((crate::interpreter::durability::store_address(store), below));
                }
            }
        ));
        let address = |store: &StoreCell| crate::interpreter::durability::store_address(store);
        let of = |store: &StoreCell| {
            beneath
                .iter()
                .find(|(at, _)| *at == address(store))
                .map(|(_, below)| below.clone())
                .expect("the walk reaches every store")
        };
        let sorted = |mut stores: Vec<usize>| {
            stores.sort_unstable();
            stores
        };
        assert_eq!(of(&o), sorted(vec![address(&s), address(&n)]));
        assert_eq!(
            of(&s),
            vec![address(&n)],
            "the store beneath the shared breaker"
        );
        assert!(of(&n).is_empty());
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
        assert!(group.recorder.covered(token));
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
        assert!(!group.recorder.covered(token));
    }

    /// A member the store owns, rather than reads through a handle, has no operations of its own:
    /// the store's operations reach it. The group's copy copies it every time, touched or not, so a
    /// change made without touching it is written at the next borrow's end.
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
        assert!(!group.recorder.covered(token));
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
        assert!(group.recorder.covered(token));
    }

    /// Two stores of one durable run, each over one shared counter, the second's group nested in
    /// the first's and written to its file, with the first copies durable.
    struct Nest {
        committer: Arc<CheckpointCommitter>,
        recorder: Arc<Recorder>,
        outer: StoreCell,
        nested: StoreCell,
        outer_head: Arc<Capture>,
        nested_head: Arc<Capture>,
        outer_handle: BreakerHandle,
        nested_handle: BreakerHandle,
        outer_value: Arc<AtomicU64>,
        nested_value: Arc<AtomicU64>,
    }

    impl Nest {
        fn new() -> Self {
            let (committer, recorder) = recorder();
            let recorder = Arc::new(recorder);
            let (outer_reader, outer_handle, outer_value) = shared_counter();
            let (nested_reader, nested_handle, nested_value) = shared_counter();
            let outer = Store::cell(Box::new(Counter::over(vec![outer_reader])));
            let nested = Store::cell(Box::new(Counter::over(vec![nested_reader])));
            let outer_head = {
                let borrow = outer.read();
                let store = borrow.untouched();
                let head = capture(&recorder, 0, store.as_breaking().unwrap());
                head.join(&outer, None);
                assert!(store.base().capture.set(head.clone()).is_ok());
                head
            };
            let nested_head = {
                let borrow = nested.read();
                let store = borrow.untouched();
                let head = capture(&recorder, 2, store.as_breaking().unwrap());
                head.join_nested(&nested, &outer_head);
                assert!(store.base().capture.set(head.clone()).is_ok());
                head
            };
            for (key, handle, cell, head) in [
                (1, &outer_handle, &outer, &outer_head),
                (3, &nested_handle, &nested, &nested_head),
            ] {
                let member = capture(&recorder, key, &**handle);
                member.join(cell, Some(head.clone()));
                assert!(handle.base().capture.set(member).is_ok());
            }
            outer_head.enclose(vec![nested_head.clone()], Vec::new());
            nested_head.enclose(Vec::new(), vec![Arc::downgrade(&outer_head)]);
            drop(nested.write());
            drop(outer.write());
            committer.flush();
            Self {
                committer,
                recorder,
                outer,
                nested,
                outer_head,
                nested_head,
                outer_handle,
                nested_handle,
                outer_value,
                nested_value,
            }
        }
    }

    /// A store's copy waits while a copy of a group it encloses is pending, and the nested copy
    /// that writes its batch retries the enclosing one, which covers the enclosing borrow's token.
    /// The nested batch precedes the enclosing one in the file they share.
    #[test]
    fn an_enclosing_copy_waits_for_a_pending_nested_copy_and_follows_it() {
        let Nest {
            committer,
            recorder,
            outer,
            nested,
            outer_head,
            nested_head,
            outer_handle,
            nested_handle,
            outer_value,
            nested_value,
        } = Nest::new();

        // An operation in flight on the nested member keeps the nested copy pending.
        let nested_member = nested_handle.base().capture.get().cloned().unwrap();
        nested_value.fetch_add(1, Ordering::SeqCst);
        nested_member.touch();
        let counted = nested_member.operations();
        let borrow = nested.write();
        let nested_token = *current().last().expect("a borrow runs as an operation");
        drop(borrow);
        assert!(
            nested_head.deferred(),
            "the nested copy finds its member busy"
        );

        outer_value.fetch_add(1, Ordering::SeqCst);
        outer_handle.base().capture.get().unwrap().touch();
        let borrow = outer.write();
        let token = *current().last().expect("a borrow runs as an operation");
        drop(borrow);
        assert!(
            outer_head.deferred(),
            "the enclosing copy waits for the pending nested copy"
        );
        assert!(
            committer.pass_scheduled(),
            "a copy held back by a nested copy asks for a pass"
        );
        assert_eq!(committer.uncommitted(), 0, "neither copy is written");
        assert!(!recorder.covered(token));

        drop(counted);
        nested_head.retry();
        assert!(!nested_head.deferred(), "the nested copy is written");
        assert!(
            !outer_head.deferred(),
            "the nested copy retries the enclosing one, which is written after it"
        );
        assert_eq!(
            committer.uncommitted(),
            2,
            "the nested batch, then the enclosing one"
        );
        assert_eq!(recorded_value(&committer, 3), 1);
        assert_eq!(recorded_value(&committer, 1), 1);
        committer.flush_first(1);
        assert!(
            recorder.covered(nested_token) && !recorder.covered(token),
            "the nested batch is first in the file"
        );
        committer.flush();
        assert!(recorder.covered(token));
    }

    /// A nested copy that ends while the enclosing store's borrow is still ending finds no tokens
    /// to retry, and the enclosing copy puts its tokens back after. The enclosing copy asks for a
    /// pass after a commit, whose retry copies it once the nested copy is no longer pending. Here
    /// a read holds the nested store, and the nested copy is marked running, as another thread's
    /// copy would be; it then ends without retrying the enclosing copy.
    #[test]
    fn an_enclosing_copy_held_by_a_nested_copy_asks_for_a_pass() {
        let Nest {
            committer,
            recorder,
            outer,
            nested,
            outer_head,
            nested_head,
            ..
        } = Nest::new();
        assert!(!committer.pass_scheduled());
        let reading = nested.read();
        nested_head.last().copying = true;
        let borrow = outer.write();
        let token = *current().last().expect("a borrow runs as an operation");
        drop(borrow);
        assert!(
            outer_head.deferred(),
            "the enclosing copy waits for the running nested copy"
        );
        assert!(
            committer.pass_scheduled(),
            "a copy held back by a nested copy asks for a pass"
        );
        nested_head.last().copying = false;
        let forwarder = forwarder_over(&recorder, vec![outer_head.clone()]);
        assert!(!forwarder.pass(), "the pass leaves no copy deferred");
        assert!(!outer_head.deferred(), "the pass's retry copies the group");
        committer.flush();
        assert!(recorder.covered(token));
        drop(reading);
    }

    /// A pass whose retry finds an enclosing copy held back by a nested copy asks for another
    /// pass, which runs after `PASS_AGAIN` rather than at once: while the nested copy stays
    /// pending, a commit thread runs a bounded number of passes, not a pass after every pass.
    #[test]
    fn a_pass_held_back_by_a_nested_copy_runs_again_after_an_interval() {
        let Nest {
            committer,
            recorder,
            outer,
            nested,
            outer_head,
            nested_head,
            nested_handle,
            nested_value,
            ..
        } = Nest::new();
        let forwarder = forwarder_over(&recorder, vec![outer_head.clone(), nested_head.clone()]);
        let passes = Arc::new(AtomicU64::new(0));
        let counted = passes.clone();
        committer.after_commit(Box::new(move || {
            counted.fetch_add(1, Ordering::SeqCst);
            forwarder.pass()
        }));
        // An operation in flight on the nested member keeps the nested copy pending.
        let nested_member = nested_handle.base().capture.get().cloned().unwrap();
        nested_value.fetch_add(1, Ordering::SeqCst);
        nested_member.touch();
        let in_flight = nested_member.operations();
        drop(nested.write());
        drop(outer.write());
        assert!(outer_head.deferred() && nested_head.deferred());
        let window = std::time::Duration::from_millis(300);
        std::thread::sleep(window);
        let run = passes.load(Ordering::SeqCst);
        assert!(run > 0, "a copy held back by a nested copy asks for a pass");
        assert!(
            run <= 60,
            "a pass runs again after an interval, not at once: {run} passes in {window:?}"
        );
        drop(in_flight);
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        while (outer_head.deferred() || nested_head.deferred())
            && std::time::Instant::now() < deadline
        {
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
        assert!(
            !outer_head.deferred() && !nested_head.deferred(),
            "the passes copy both groups once the member's operation ends"
        );
    }

    /// A store dropped while an operation on a member is in flight cannot copy its group, so the
    /// tokens deferred on it stay uncovered: no gate passes on a release that rests on a change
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
        assert!(!recorder.covered(borrow_token));
        assert!(!recorder.covered(member_token));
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
        assert!(recorder.covered(borrow_token));
        assert!(recorder.covered(member_token));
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
    #[should_panic(expected = "recorded parts are a fresh encoding of its state")]
    fn a_change_that_touches_nothing_fails_the_debug_check() {
        let group = Group::of(1);
        group.values[0].fetch_add(1, Ordering::SeqCst);
        group.idle_borrow();
    }

    /// The handle of the breaker `reader` reads.
    fn handle_of(reader: &dyn TileProducer) -> BreakerHandle {
        reader
            .shared_breaker()
            .cloned()
            .expect("the reader shares its breaker")
    }

    /// A counter behind a shared handle, captured at key 0 of a durable run over `recorder`.
    fn captured_counter(recorder: &Arc<Recorder>) -> (BreakerHandle, Arc<Capture>, Arc<AtomicU64>) {
        let counter = Counter::over(Vec::new());
        let value = counter.value.clone();
        let handle = handle_of(&*share_breaker(counter));
        let capture = capture(recorder, 0, &*handle);
        assert!(handle.base().capture.set(capture.clone()).is_ok());
        (handle, capture, value)
    }

    /// A gate over a counter's tiling holding a release that rests on the innermost operation.
    fn gate_on_current() -> (ReleaseGate, TileGuard) {
        let (_, tiling) = two_levels_of_ints();
        let gate = ReleaseGate::new(tiling.empty_guard());
        gate.issue(&tiling.universal_guard(), &tiling, current());
        (gate, tiling.universal_guard())
    }

    /// An operation that ends while another on its breaker is in flight leaves its token on the
    /// breaker. The last operation to end copies the breaker, so the token rides on a record
    /// that holds its change, and a gate passes on the release that rests on the token.
    #[test]
    fn the_last_operation_to_end_covers_the_tokens_left_on_its_breaker() {
        let (committer, recorder) = recorder();
        let recorder = Arc::new(recorder);
        let (handle, capture, value) = captured_counter(&recorder);
        let outer = super::begin(&*handle).expect("the run captures the breaker");
        let inner = super::begin(&*handle).expect("the run captures the breaker");
        value.fetch_add(1, Ordering::SeqCst);
        let (gate, released) = gate_on_current();
        super::end(Some(inner), Some(&*handle));
        assert!(
            capture.deferred(),
            "the outer operation keeps the copy waiting"
        );
        super::end(Some(outer), Some(&*handle));
        assert!(!capture.deferred(), "the last end copies the breaker");
        committer.flush();
        assert_eq!(
            gate.durable(|token| recorder.covered(token)),
            Some(released),
            "the token left on the breaker is covered by a durable record"
        );
        assert_eq!(
            recorded_value(&committer, 0),
            1,
            "the record holds the change"
        );
    }

    /// A wait returns once the latest record is durable. While an operation's copy is deferred,
    /// the latest record misses that operation's change, so the wait declines at once.
    #[test]
    fn a_wait_for_durability_covers_the_latest_record_and_declines_while_a_copy_is_deferred() {
        let (committer, recorder) = recorder();
        let recorder = Arc::new(recorder);
        let (handle, capture, value) = captured_counter(&recorder);
        let outer = super::begin(&*handle).expect("the run captures the breaker");
        let inner = super::begin(&*handle).expect("the run captures the breaker");
        value.fetch_add(1, Ordering::SeqCst);
        super::end(Some(inner), Some(&*handle));
        assert!(
            matches!(capture.wait_durable(), Ok(false)),
            "a deferred copy declines the wait"
        );
        super::end(Some(outer), Some(&*handle));
        assert!(!capture.deferred(), "the last end takes the copy");
        assert!(committer.uncommitted() > 0, "the record is not durable yet");
        assert!(matches!(capture.wait_durable(), Ok(true)));
        assert_eq!(
            committer.uncommitted(),
            0,
            "the wait returns once the record is durable"
        );
        assert_eq!(
            recorded_value(&committer, 0),
            1,
            "the record holds the change"
        );
    }

    /// An operation on a store's member leaves its token with the store, and the group's copy
    /// finds another operation on the member in flight. That operation is cut short, and the run
    /// drops the store. The drop copies the group, so the token is covered.
    #[test]
    fn dropping_a_store_once_its_members_operations_end_covers_the_tokens_deferred_on_its_group() {
        let Group {
            committer,
            recorder,
            cell,
            handles,
            values,
        } = Group::of(1);
        let head = cell.read().base().capture.get().cloned().unwrap();
        let cut_short = super::begin(&*handles[0]).expect("the run captures the member");
        let operation = super::begin(&*handles[0]).expect("the run captures the member");
        values[0].fetch_add(1, Ordering::SeqCst);
        let (gate, released) = gate_on_current();
        super::end(Some(operation), Some(&*handles[0]));
        assert!(
            head.deferred(),
            "the member's operation in flight keeps the group's copy waiting"
        );
        drop(cut_short);
        drop(handles);
        drop(cell);
        head.retry();
        committer.flush();
        assert_eq!(
            gate.durable(|token| recorder.covered(token)),
            Some(released),
            "the dropped group's token is covered by a durable record"
        );
        assert_eq!(
            recorded_value(&committer, 1),
            1,
            "the record holds the change"
        );
    }

    /// A group copy that finds a member busy discards the copy of a keyed member it took first,
    /// whose changes that copy took. The member's next copy writes every part, so the change the
    /// discarded copy took is written all the same.
    #[test]
    fn a_discarded_copy_of_a_keyed_member_writes_every_part_at_the_next_copy() {
        let (committer, recorder) = recorder();
        let recorder = Arc::new(recorder);
        let keyed = Arc::new(Keyed::new(None));
        keyed
            .state
            .lock()
            .unwrap()
            .0
            .extend((0..10).map(|at| (at, at)));
        let keyed_handle: BreakerHandle = keyed.clone();
        let (busy_reader, busy, _) = shared_counter();
        let cell = Store::cell(Box::new(Counter::over(vec![
            Edge::boxed(EdgeKind::Reads(keyed_handle)),
            busy_reader,
        ])));
        let head = {
            let borrow = cell.read();
            let store = borrow.untouched();
            let head = capture(&recorder, 1, store.as_breaking().unwrap());
            head.join(&cell, None);
            assert!(store.base().capture.set(head.clone()).is_ok());
            head
        };
        for (key, member) in [(0, &*keyed as &dyn BreakingProducer), (2, &*busy)] {
            let capture = capture(&recorder, key, member);
            capture.join(&cell, Some(head.clone()));
            assert!(member.base().capture.set(capture).is_ok());
        }
        drop(cell.write());
        committer.flush();
        keyed.set(1, Some(77));
        keyed.base().capture.get().unwrap().touch();
        let operation = super::begin(&*busy);
        drop(cell.write());
        assert!(head.deferred(), "the copy found the busy member");
        super::end(operation, Some(&*busy));
        assert!(!head.deferred(), "the busy member's end copies the group");
        committer.flush();
        assert_eq!(recovered(&committer), keyed.map());
        assert_eq!(recovered(&committer)[&1], 77);
    }

    /// A breaker whose state is a map from keys to counts over a collection of ints, one part per
    /// key, and whose changes name the keys it set. `forget` names a key whose change it leaves
    /// out.
    struct Keyed {
        base: ProducerBase,
        // shared-state-ok: the test breaker's own state.
        state: std::sync::Mutex<KeyedState>,
        forget: Option<u64>,
    }

    /// A [`Keyed`]'s map and the changes it gathers.
    type KeyedState = (BTreeMap<u64, u64>, Option<KeyChanges<u64>>);

    fn one_level() -> Tiling {
        use crate::interpreter::{BaseType, Extent};
        Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        )
    }

    impl Keyed {
        fn new(forget: Option<u64>) -> Self {
            Self {
                base: ProducerBase::unowned(Keyed::alloc_id(), &one_level()),
                state: std::sync::Mutex::default(),
                forget,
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
            if let Some(changes) = changes
                && self.forget != Some(at)
            {
                match value {
                    Some(_) => changes.change(at),
                    None => changes.remove(at),
                }
            }
        }

        /// Remove every key below `bound`, recording the region rather than the keys.
        fn drop_below(&self, bound: u64) {
            let mut state = self.state.lock().unwrap();
            let (map, changes) = &mut *state;
            map.retain(|at, _| *at >= bound);
            if let Some(changes) = changes {
                changes.remove_where(Arc::new(move |key: &[u8]| decode_key::<u64>(key) < bound));
            }
        }

        fn map(&self) -> BTreeMap<u64, u64> {
            self.state.lock().unwrap().0.clone()
        }
    }

    impl TileProducer for Keyed {
        impl_producer_base!();

        fn get_impl(&self, _: TileGuard) -> Tile {
            self.tiling().empty_tile()
        }

        fn release_impl(&self, _: TileGuard) {}

        fn visit_input_producers(&self, _: &mut dyn FnMut(&str, &dyn TileProducer)) {}

        fn as_breaking(&self) -> Option<&dyn BreakingProducer> {
            Some(self)
        }
    }

    impl Breaker for Keyed {
        fn consume_impl(&self, _: InputId, _: TileGuard) {}

        fn input_tiling(&self, _: InputId) -> Tiling {
            self.tiling().clone()
        }

        fn input_released(&self, _: InputId) -> TileGuard {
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
        fn take_changes(&self) -> Changes {
            let (values, changes) = &mut *self.state.lock().unwrap();
            KeyChanges::take(changes, |at| encode("a test", &values[at]))
        }

        fn keyed_parts(&self) -> KeyedParts {
            let state = self.state.lock().unwrap();
            state
                .0
                .iter()
                .map(|(at, value)| (encode_key(at), encode("a test", value)))
                .collect()
        }

        fn encode_unkeyed(&self) -> Vec<u8> {
            encode("a test", &())
        }

        fn decode_parts(
            &self,
            _: &[u8],
            _: KeyedParts,
        ) -> Result<crate::interpreter::tile_operators::DecodedParts, String> {
            unreachable!("no durable run restores a test breaker")
        }

        fn install_parts(&self, _: crate::interpreter::tile_operators::DecodedParts) {
            unreachable!("no durable run restores a test breaker")
        }
    }

    /// A keyed breaker over keys `0..keys`, captured at key 0 of a durable run, with its first
    /// record, of every part, durable.
    fn keyed(keys: u64, forget: Option<u64>) -> (Arc<CheckpointCommitter>, Arc<Capture>, Keyed) {
        let (committer, recorder) = recorder();
        let breaker = Keyed::new(forget);
        breaker
            .state
            .lock()
            .unwrap()
            .0
            .extend((0..keys).map(|at| (at, at)));
        let capture = capture(&Arc::new(recorder), 0, &breaker);
        record(&capture, &breaker);
        committer.flush();
        (committer, capture, breaker)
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

    /// The map a recovery reads back from `committer`'s durable records of breaker 0.
    fn recovered(committer: &CheckpointCommitter) -> BTreeMap<u64, u64> {
        let records = committer.crashed().open(0).expect("the same program opens");
        assert!(records.contains_key(&super::CheckpointKey::unkeyed(0)));
        records
            .into_iter()
            .filter_map(|(key, bytes)| match key {
                super::CheckpointKey::Part {
                    breaker: 0,
                    part: Part::Key(key),
                } => Some((decode_key(&key), decode("a test", &bytes))),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn the_parts_a_breaker_changed_recover_its_state() {
        let (committer, capture, breaker) = keyed(1000, None);
        for at in 0..10 {
            breaker.set(at % 4, Some(at + 100));
            if at % 3 == 0 {
                breaker.set(at + 10, None);
            }
            record(&capture, &breaker);
        }
        committer.flush();
        assert_eq!(recovered(&committer), breaker.map());
    }

    #[test]
    fn a_copy_of_no_change_writes_nothing() {
        let (committer, capture, breaker) = keyed(100, None);
        breaker.set(1, Some(7));
        record(&capture, &breaker);
        committer.flush();
        record(&capture, &breaker);
        assert_eq!(
            committer.uncommitted(),
            0,
            "an empty change set writes nothing"
        );
    }

    /// A copy of a touched breaker that names no change writes nothing, and a copy after a change
    /// of one key writes that key's part alone: neither the identity, which the first copy wrote,
    /// nor the released guards, which have not moved.
    #[test]
    fn a_copy_encodes_the_changed_parts_alone() {
        let (committer, capture, breaker) = keyed(100, None);
        assert!(
            committer
                .latest(&super::CheckpointKey::Identity(0))
                .is_some()
                && committer
                    .latest(&super::CheckpointKey::Released(0))
                    .is_some(),
            "the first copy writes the identity and the released guards"
        );
        let written = committer.written();
        for _ in 0..5 {
            record(&capture, &breaker);
        }
        assert_eq!(committer.written(), written);
        assert_eq!(committer.uncommitted(), 0);
        breaker.set(1, Some(7));
        record(&capture, &breaker);
        assert_eq!(
            committer.written(),
            written + encode("a test", &7u64).len(),
            "the copy writes key 1's part alone"
        );
    }

    /// A copy deletes the part of a key the breaker dropped, and a crash before that copy is
    /// durable keeps the part.
    #[test]
    fn a_dropped_key_is_deleted_from_the_storage() {
        let (committer, capture, breaker) = keyed(10, None);
        breaker.set(5, None);
        record(&capture, &breaker);
        assert!(
            recovered(&committer).contains_key(&5),
            "the deletion is not durable"
        );
        committer.flush();
        assert_eq!(recovered(&committer), breaker.map());
        assert!(!recovered(&committer).contains_key(&5));
    }

    /// A region the breaker dropped is removed by its filter, a change of a key in it made before
    /// the drop goes with it, and a key set again after the drop is written after the removal.
    #[test]
    fn a_dropped_region_is_removed_by_its_filter() {
        let (committer, capture, breaker) = keyed(10, None);
        breaker.set(2, Some(50));
        breaker.drop_below(5);
        breaker.set(3, Some(30));
        record(&capture, &breaker);
        committer.flush();
        assert_eq!(
            recovered(&committer),
            BTreeMap::from([(3, 30), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9)])
        );
        assert_eq!(recovered(&committer), breaker.map());
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "recorded parts are a fresh encoding of its state")]
    fn a_change_left_out_of_the_change_set_fails_the_debug_check() {
        let (_committer, capture, breaker) = keyed(10, Some(3));
        breaker.set(1, Some(10));
        breaker.set(3, Some(30));
        record(&capture, &breaker);
    }
}
