//! The commit thread: the one thread that writes a durable run's checkpoint batches to storage and
//! makes them durable, several batches to one commit (`docs/durability.md`, "Checkpoints").
//!
//! [`CheckpointCommitter`] writes over a [`CheckpointStorage`]. Its `write` queues the batch with
//! the tokens it covers, hands out the batch's [`Written`] handle, and returns, so no step of a run
//! waits for the storage. The thread commits when a caller waits for a batch, when a quiescent run
//! asks for the queued batches, or once the oldest queued batch has waited [`COMMIT_INTERVAL`]. It
//! then takes every batch queued since its last commit and commits them to the storage in one
//! commit. Then it marks each batch durable, covers the tokens each batch carries ([`Tokens`]), and
//! runs the durable run's pass, which passes on what the durable records cover
//! ([`CheckpointCommitter::after_commit`]).

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use super::records::{Batch, CheckpointError, CheckpointKey, check_batch};

/// Storage that makes batches durable in the order committed: a crash keeps a prefix of the
/// batches committed, each batch whole or not at all. Of each key it keeps the latest durable
/// record, and none where the latest durable write deletes it, as [`CheckpointCommitter`] requires.
pub(crate) trait CheckpointStorage: Send + Sync {
    /// Take the storage for one process running `program`, as [`CheckpointCommitter::open`] does.
    /// Answers [`CheckpointError::OtherProgram`] where the storage holds another program's records,
    /// and [`CheckpointError::Storage`] where the storage fails.
    fn open(&self, program: u64) -> Result<HashMap<CheckpointKey, Vec<u8>>, CheckpointError>;

    /// Write `batches`, in order, and return once every one of them is durable. Answers
    /// [`CheckpointError::Storage`] where the storage fails.
    fn commit(&self, batches: Vec<Batch>) -> Result<(), CheckpointError>;
}

/// Where a run's checkpoints are written, through a thread of its own (the module doc), as batches
/// of records that become durable whole: a crash keeps every record of a batch or none of them. A
/// write returns before its batch is durable, and the run learns which batches are from the
/// tokens their commits cover ([`Tokens`]). The storage keeps, per key, only the latest durable
/// record, and none for a key whose latest durable write deletes it.
///
/// A committer opens once, and is the only committer over its storage: the caller opens no other
/// committer over the same storage while this one runs. The redb storage's file lock holds this
/// across processes. Once the storage fails a commit, the committer refuses every batch, and no
/// token a refused batch carries is covered.
pub(crate) struct CheckpointCommitter {
    state: Arc<CheckpointCommitterState>,
    thread: Option<JoinHandle<()>>,
    /// The storage, where it is a [`MemoryStorage`] a test reads back
    /// ([`in_memory`](Self::in_memory)).
    #[cfg(test)]
    memory: Option<Arc<MemoryStorage>>,
}

struct CheckpointCommitterState {
    storage: Arc<dyn CheckpointStorage>,
    // shared-state-ok: the committer's queue, which every write and the commit thread reach; no
    // operator reads it.
    queue: Mutex<Queue>,
    /// Signalled when a batch is queued or the committer closes.
    queued: Condvar,
    /// Signalled when the thread has committed the batches it took, been refused, or stopped.
    committed: Condvar,
    /// The run's tokens, which each commit covers as it makes their batches durable.
    tokens: Arc<Tokens>,
    /// What runs after each commit, on the thread that committed
    /// ([`CheckpointCommitter::after_commit`]).
    after_commit: std::sync::OnceLock<AfterCommit>,
}

/// The tokens of a durable run's operations (`crate::interpreter::durability::capture`), and which
/// of them a durable record covers. A token is minted uncovered. A commit covers the tokens its
/// batches carry, and [`CheckpointCommitter::cover`] covers a token whose operation wrote nothing,
/// once the breaker's latest batch is durable. A token is never uncovered again.
#[derive(Default)]
pub(crate) struct Tokens {
    next: AtomicU64,
    // shared-state-ok: the run's uncovered tokens, which an operation's begin, a commit and a
    // gate's pass reach on any thread; no operator reads it.
    uncovered: Mutex<HashSet<u64>>,
}

impl Tokens {
    fn uncovered(&self) -> MutexGuard<'_, HashSet<u64>> {
        self.uncovered
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// A new token, uncovered.
    pub(crate) fn mint(&self) -> u64 {
        let mut uncovered = self.uncovered();
        let token = self.next.fetch_add(1, Ordering::SeqCst);
        uncovered.insert(token);
        token
    }

    /// Whether a durable record covers the operation of `token`.
    pub(crate) fn covered(&self, token: u64) -> bool {
        debug_assert!(
            token < self.next.load(Ordering::SeqCst),
            "a token is minted before it is looked up: token {token}"
        );
        !self.uncovered().contains(&token)
    }

    fn cover(&self, tokens: impl IntoIterator<Item = u64>) {
        let mut uncovered = self.uncovered();
        for token in tokens {
            uncovered.remove(&token);
        }
    }

    /// How many tokens are uncovered.
    #[cfg(test)]
    pub(crate) fn uncovered_len(&self) -> usize {
        self.uncovered().len()
    }
}

/// A batch the committer has taken: the handle a breaker's capture keeps of its latest record. It
/// holds the tokens the batch covers until a commit makes the batch durable and covers them. A
/// batch the committer refuses keeps its tokens uncovered for good.
pub(crate) struct Written {
    /// The batch's place in the order the committer took its batches, which is the order it
    /// commits them in.
    seq: u64,
    // shared-state-ok: the tokens waiting on this batch, which an operation's end adds to and the
    // commit takes; no operator reads it.
    waiting: Mutex<Option<Vec<u64>>>,
}

impl Written {
    fn waiting(&self) -> MutexGuard<'_, Option<Vec<u64>>> {
        self.waiting.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Whether the batch is durable.
    pub(crate) fn durable(&self) -> bool {
        self.waiting().is_none()
    }

    /// The later of two batches: the one whose durability implies the other's.
    pub(crate) fn later<'a>(a: &'a Arc<Written>, b: &'a Arc<Written>) -> &'a Arc<Written> {
        if a.seq >= b.seq { a } else { b }
    }
}

/// A durable run's pass over its gates after a commit. It answers whether it left work, which the
/// commit thread then runs it again for after [`PASS_AGAIN`].
pub(crate) type AfterCommit = Box<dyn Fn() -> bool + Send + Sync>;

/// How long the commit thread waits before it runs an after-commit pass again that left work, such
/// as a store a reader held.
const PASS_AGAIN: Duration = Duration::from_millis(10);

struct Queue {
    /// The batches queued and not committed yet, in the order written.
    batches: Vec<(Arc<Written>, Batch)>,
    /// The number of the last batch written.
    last: u64,
    /// How many batches a commit in flight holds.
    in_flight: usize,
    /// Whether the thread is committing batches it has taken from `batches`.
    committing: bool,
    /// Whether the committer is dropping: the thread stops once the queue is empty.
    closed: bool,
    /// Whether the committer's one open has succeeded. It takes writes only after.
    opened: bool,
    /// Whether the thread has stopped: a commit panicked, or a test halted the committer
    /// ([`CheckpointCommitter::halt`]). Every write and wait after it is refused with
    /// [`CheckpointError::Stopped`].
    stopped: bool,
    /// The storage failure a commit answered ([`CheckpointError::Storage`]). The thread commits
    /// nothing after it, and every write and wait after it is refused with it.
    failed: Option<CheckpointError>,
    /// Whether the thread leaves the queued batches for a test to commit
    /// ([`CheckpointCommitter::flush_first`]), except while a caller waits for one
    /// ([`CheckpointCommitter::wait_durable`]).
    #[cfg(test)]
    held: bool,
    /// How many callers wait for a batch to become durable.
    waiting: usize,
    /// When the oldest batch in `batches` was queued, `None` while it is empty.
    oldest: Option<Instant>,
    /// Whether a quiescent run asked for the queued batches now
    /// ([`CheckpointCommitter::settling`]). The thread clears it as it takes them.
    hurried: bool,
    /// Whether an after-commit pass is due or running. A commit's end sets it under the lock that
    /// clears `committing`, and the pass's end clears it.
    forwarding: bool,
    /// When the thread runs the after-commit pass again with no commit, where the last pass left
    /// work.
    again_at: Option<Instant>,
    /// The bytes of every record written, committed or not.
    #[cfg(test)]
    written: usize,
}

/// How long a queued batch waits for a commit that no caller asks for. A transaction writer's wait
/// commits at once, so the batches its step wrote before it go out in the wait's commit rather
/// than in one of their own; any other batch becomes durable within this interval.
pub(crate) const COMMIT_INTERVAL: Duration = Duration::from_millis(10);

impl Queue {
    /// Why a write is refused, where it is.
    fn refusal(&self) -> Option<CheckpointError> {
        if self.stopped {
            return Some(CheckpointError::Stopped);
        }
        self.failed.clone()
    }

    /// Whether the thread commits the queued batches at `now`: a caller waits for one, a quiescent
    /// run asked for them, the oldest has waited [`COMMIT_INTERVAL`], or the committer is closing.
    fn demanded(&self, now: Instant) -> bool {
        self.waiting > 0
            || self.hurried
            || self.closed
            || self
                .oldest
                .is_some_and(|oldest| now.duration_since(oldest) >= COMMIT_INTERVAL)
    }

    /// Whether a commit or an after-commit pass can still pass a release on: a batch the thread
    /// will commit, a commit in flight, or a pass due, running or scheduled again.
    fn settling(&self) -> bool {
        self.committing
            || self.forwarding
            || self.again_at.is_some()
            || (!self.batches.is_empty() && !self.held_back() && self.refusal().is_none())
    }

    /// Whether the thread leaves the queued batches where they are: a test holds them and no caller
    /// waits for one.
    fn held_back(&self) -> bool {
        #[cfg(test)]
        {
            self.held && self.waiting == 0
        }
        #[cfg(not(test))]
        {
            false
        }
    }
}

impl CheckpointCommitter {
    /// A committer that writes through `storage` on a thread it starts.
    pub(crate) fn new(storage: Arc<dyn CheckpointStorage>) -> Self {
        let state = Arc::new(CheckpointCommitterState {
            storage,
            queue: Mutex::new(Queue {
                batches: Vec::new(),
                last: 0,
                in_flight: 0,
                committing: false,
                closed: false,
                opened: false,
                stopped: false,
                failed: None,
                #[cfg(test)]
                held: false,
                waiting: 0,
                oldest: None,
                hurried: false,
                forwarding: false,
                again_at: None,
                #[cfg(test)]
                written: 0,
            }),
            queued: Condvar::new(),
            committed: Condvar::new(),
            tokens: Arc::new(Tokens::default()),
            after_commit: std::sync::OnceLock::new(),
        });
        let thread = std::thread::Builder::new()
            .name("checkpoint-commit".to_owned())
            .spawn({
                let state = state.clone();
                move || state.run()
            })
            .expect("the checkpoint commit thread starts");
        Self {
            state,
            thread: Some(thread),
            #[cfg(test)]
            memory: None,
        }
    }

    /// Run `pass` after each commit, on the thread that committed: the commit thread, or a test's
    /// [`flush_first`](Self::flush_first). A pass that answers `true` left work, and the commit
    /// thread runs it again after [`PASS_AGAIN`], commit or not.
    ///
    /// # Panics
    ///
    /// Where a pass is set already.
    pub(crate) fn after_commit(&self, pass: AfterCommit) {
        assert!(
            self.state.after_commit.set(pass).is_ok(),
            "a committer serves one durable run"
        );
    }

    /// Whether a commit or an after-commit pass can still pass a release on (`Queue::settling`):
    /// a run that is otherwise quiescent waits for it. The run has nothing to do until then, so
    /// the thread commits the queued batches at once rather than after [`COMMIT_INTERVAL`].
    pub(crate) fn settling(&self) -> bool {
        let mut queue = self.state.queue();
        if !queue.batches.is_empty() && !queue.hurried {
            queue.hurried = true;
            self.state.queued.notify_all();
        }
        queue.settling()
    }

    /// Wait until the storage has committed or refused every batch written so far. Answers
    /// [`CheckpointError::Stopped`] where the thread has stopped, and the storage's failure where
    /// it failed: the batches it refused never become durable.
    pub(crate) fn wait_until_committed(&self) -> Result<(), CheckpointError> {
        let mut queue = self.state.queue();
        queue.waiting += 1;
        self.state.queued.notify_all();
        while !queue.stopped
            && queue.failed.is_none()
            && (!queue.batches.is_empty() || queue.committing)
        {
            queue = self
                .state
                .committed
                .wait(queue)
                .unwrap_or_else(PoisonError::into_inner);
        }
        queue.waiting -= 1;
        if queue.stopped {
            return Err(CheckpointError::Stopped);
        }
        queue.failed.clone().map_or(Ok(()), Err)
    }

    /// How many batches are written and not committed yet.
    #[cfg(test)]
    pub(crate) fn uncommitted(&self) -> usize {
        let queue = self.state.queue();
        queue.batches.len() + queue.in_flight
    }

    /// A committer over `storage` whose thread commits nothing until the test commits it
    /// ([`flush_first`](Self::flush_first)) or a caller waits for a batch
    /// ([`CheckpointCommitter::wait_durable`]).
    #[cfg(test)]
    pub(crate) fn held(storage: Arc<dyn CheckpointStorage>) -> Self {
        let committer = Self::new(storage);
        committer.state.queue().held = true;
        committer
    }

    /// A held committer over a new [`MemoryStorage`].
    #[cfg(test)]
    pub(crate) fn in_memory() -> Self {
        Self::over_memory(Arc::new(MemoryStorage::default()))
    }

    #[cfg(test)]
    fn over_memory(storage: Arc<MemoryStorage>) -> Self {
        let mut committer = Self::held(storage.clone());
        committer.memory = Some(storage);
        committer
    }

    /// The committer a crash leaves now: a held committer over what the in-memory storage has
    /// committed.
    ///
    /// # Panics
    ///
    /// Where the storage is not a [`MemoryStorage`].
    #[cfg(test)]
    pub(crate) fn crashed(&self) -> Self {
        Self::over_memory(Arc::new(self.memory().crashed()))
    }

    /// Fail every commit of the in-memory storage from now on ([`MemoryStorage::fail_commits`]).
    #[cfg(test)]
    pub(crate) fn fail_commits(&self) {
        self.memory().fail_commits();
    }

    /// A committer of another process over the same in-memory storage, while this one still runs.
    #[cfg(test)]
    pub(crate) fn another_process(&self) -> Self {
        Self::over_memory(self.memory().clone())
    }

    #[cfg(test)]
    fn memory(&self) -> &Arc<MemoryStorage> {
        self.memory
            .as_ref()
            .expect("a committer over in-memory storage (`in_memory`)")
    }

    /// Commit every batch queued so far, and wait for the commit.
    #[cfg(test)]
    pub(crate) fn flush(&self) {
        self.flush_first(usize::MAX);
    }

    /// Commit the first `count` batches queued and not committed, in the order written, as a
    /// committer that stops partway through committing them does. A commit the storage refuses
    /// drops them.
    #[cfg(test)]
    pub(crate) fn flush_first(&self, count: usize) {
        let taken = {
            let mut queue = self.quiet();
            if queue.refusal().is_some() || queue.batches.is_empty() || count == 0 {
                return;
            }
            let count = count.min(queue.batches.len());
            let taken: Vec<_> = queue.batches.drain(..count).collect();
            queue.again_at = None;
            queue.committing = true;
            queue.in_flight = taken.len();
            taken
        };
        let _stop = StopOnUnwind(&self.state);
        let committed = self.state.commit(taken);
        if !self.state.committed(committed) {
            self.state.run_after_commit();
        }
    }

    /// With at least `batches` queued, return the number dropped and stop committing. With fewer
    /// queued, leave the committer running. A crash that loses a pending batch therefore counts
    /// it and stops the commit thread in one operation.
    ///
    /// Stop committing, as a crash stops the process: the storage takes no commit after this
    /// returns, the queued batches are dropped, and every write and wait after it is refused with
    /// [`CheckpointError::Stopped`]. It waits for a commit and an after-commit pass in flight.
    ///
    /// A test that crashes a process while its workers run on halts the committer before it takes
    /// what the crash leaves ([`crashed`](Self::crashed)). A commit after that copy would make
    /// durable a record that the copy does not hold. A commit between the end of the process's
    /// sends and the copy would make durable a sink's record of a send that the recipient never
    /// received.
    #[cfg(test)]
    pub(crate) fn halt_with_at_least(&self, batches: usize) -> Option<usize> {
        let mut queue = self.quiet();
        let lost = queue.batches.len();
        if lost < batches {
            return None;
        }
        queue.stopped = true;
        queue.again_at = None;
        queue.batches.clear();
        queue.oldest = None;
        queue.hurried = false;
        drop(queue);
        self.state.committed.notify_all();
        self.state.queued.notify_all();
        Some(lost)
    }

    /// Run `copy`, a copy of the storage, while no commit and no after-commit pass is in flight,
    /// so the copy holds no commit in part.
    #[cfg(test)]
    pub(crate) fn while_quiet<R>(&self, copy: impl FnOnce() -> R) -> R {
        let _quiet = self.quiet();
        copy()
    }

    /// The queue, once no commit and no after-commit pass is in flight. The thread starts neither
    /// while the caller holds it, so a copy of the storage taken under it holds no commit in part,
    /// and the gates read under it hold no pass in part.
    #[cfg(test)]
    fn quiet(&self) -> MutexGuard<'_, Queue> {
        let mut queue = self.state.queue();
        while queue.committing || queue.forwarding {
            queue = self
                .state
                .committed
                .wait(queue)
                .unwrap_or_else(PoisonError::into_inner);
        }
        queue
    }

    /// The latest write of `key`: the last batch written that names it, committed or not, or
    /// else the in-memory storage's record. `None` where that write deletes the record, a removal
    /// of that batch names the key, or nothing wrote it.
    #[cfg(test)]
    pub(crate) fn latest(&self, key: &CheckpointKey) -> Option<Vec<u8>> {
        let queue = self.quiet();
        for (_, batch) in queue.batches.iter().rev() {
            if let Some((_, record)) = batch
                .writes
                .iter()
                .rev()
                .find(|(written, _)| written == key)
            {
                return record.clone();
            }
            if batch.removals.iter().any(|removal| removal.deletes(key)) {
                return None;
            }
        }
        drop(queue);
        self.memory().record(key)
    }

    /// How many bytes the records written so far hold.
    #[cfg(test)]
    pub(crate) fn written(&self) -> usize {
        self.state.queue().written
    }
}

/// What the commit thread leaves if a commit unwinds: the committer stopped, so that no write or
/// wait expects the thread again.
struct StopOnUnwind<'a>(&'a CheckpointCommitterState);

impl Drop for StopOnUnwind<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            let mut queue = self.0.queue();
            queue.stopped = true;
            queue.committing = false;
            queue.in_flight = 0;
            queue.forwarding = false;
            queue.again_at = None;
            queue.batches.clear();
            queue.oldest = None;
            drop(queue);
            self.0.committed.notify_all();
            self.0.queued.notify_all();
        }
    }
}

impl CheckpointCommitterState {
    fn queue(&self) -> MutexGuard<'_, Queue> {
        self.queue.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The commit thread: commit every batch queued since the last commit in one commit per wait,
    /// until the committer closes with nothing queued.
    fn run(&self) {
        let _stop = StopOnUnwind(self);
        loop {
            let taken = {
                let mut queue = self.queue();
                // A test's `flush_first` commits on its own thread; this thread takes no batch
                // while that commit is in flight, so the commits follow the order written.
                loop {
                    let now = Instant::now();
                    let idle = !queue.committing && !queue.forwarding;
                    let ready = idle
                        && !queue.batches.is_empty()
                        && !queue.held_back()
                        && queue.demanded(now);
                    if ready || queue.closed || queue.stopped || queue.failed.is_some() {
                        break;
                    }
                    let retry = queue.again_at.filter(|_| idle);
                    if retry.is_some_and(|again| now >= again) {
                        queue.again_at = None;
                        queue.forwarding = true;
                        drop(queue);
                        self.run_after_commit();
                        queue = self.queue();
                        continue;
                    }
                    let commit_due = queue
                        .oldest
                        .filter(|_| idle && !queue.held_back())
                        .map(|at| at + COMMIT_INTERVAL);
                    let due = [commit_due, retry]
                        .into_iter()
                        .flatten()
                        .min()
                        .map(|at| at.saturating_duration_since(now));
                    queue = match due {
                        Some(due) => {
                            self.queued
                                .wait_timeout(queue, due)
                                .unwrap_or_else(PoisonError::into_inner)
                                .0
                        }
                        None => self
                            .queued
                            .wait(queue)
                            .unwrap_or_else(PoisonError::into_inner),
                    };
                }
                if queue.batches.is_empty() || queue.refusal().is_some() {
                    return;
                }
                queue.again_at = None;
                queue.committing = true;
                queue.in_flight = queue.batches.len();
                queue.oldest = None;
                queue.hurried = false;
                std::mem::take(&mut queue.batches)
            };
            let committed = self.commit(taken);
            if self.committed(committed) {
                return;
            }
            self.run_after_commit();
        }
    }

    /// Run the after-commit pass where a durable run set one, and schedule it again where it left
    /// work. The queue's lock is not held: the pass writes batches.
    fn run_after_commit(&self) {
        let again = self.after_commit.get().is_some_and(|pass| pass());
        let mut queue = self.queue();
        queue.forwarding = false;
        queue.again_at = again.then(|| Instant::now() + PASS_AGAIN);
        drop(queue);
        self.committed.notify_all();
        self.queued.notify_all();
    }

    /// Record the end of a commit that answered `committed`, and wake every waiter. Answers
    /// whether the thread stops: the storage failed.
    fn committed(&self, committed: Result<(), CheckpointError>) -> bool {
        let mut queue = self.queue();
        queue.committing = false;
        queue.in_flight = 0;
        queue.forwarding = committed.is_ok() && self.after_commit.get().is_some();
        let stop = match committed {
            Ok(()) => false,
            Err(failed) => {
                queue.failed = Some(failed);
                queue.again_at = None;
                queue.batches.clear();
                queue.oldest = None;
                queue.hurried = false;
                true
            }
        };
        drop(queue);
        self.committed.notify_all();
        // The thread waits on `queued` while another thread's commit is in flight.
        self.queued.notify_all();
        stop
    }

    /// Commit `batches` to the storage in one commit, then mark each durable and cover the tokens
    /// it carries. Answers the storage failure after which the thread commits nothing more.
    ///
    /// # Panics
    ///
    /// Where the storage refuses a commit for a reason other than a storage failure.
    fn commit(&self, batches: Vec<(Arc<Written>, Batch)>) -> Result<(), CheckpointError> {
        let (written, batches): (Vec<Arc<Written>>, Vec<Batch>) = batches.into_iter().unzip();
        debug_assert!(
            !written.is_empty(),
            "the thread commits only where a batch is queued"
        );
        debug_assert!(
            written.windows(2).all(|pair| pair[0].seq < pair[1].seq),
            "a commit takes its batches in the order written"
        );
        match self.storage.commit(batches) {
            Ok(()) => {
                for written in written {
                    let tokens = written.waiting().take();
                    self.tokens
                        .cover(tokens.expect("a batch becomes durable once"));
                }
                Ok(())
            }
            Err(failed @ CheckpointError::Storage(_)) => Err(failed),
            Err(other) => panic!("the storage refuses a commit with {other:?}"),
        }
    }
}

impl CheckpointCommitter {
    /// Take the storage for one process running `program`, a digest of the program's text, and
    /// answer the latest durable record of each key. The first open of the storage records
    /// `program`, and every later open refuses another.
    ///
    /// # Panics
    ///
    /// Where an earlier open of this committer succeeded.
    pub(crate) fn open(
        &self,
        program: u64,
    ) -> Result<HashMap<CheckpointKey, Vec<u8>>, CheckpointError> {
        let mut queue = self.state.queue();
        assert!(
            !queue.opened,
            "a commit thread opens once; a later open makes a new commit thread"
        );
        let records = self.state.storage.open(program)?;
        queue.opened = true;
        Ok(records)
    }

    /// Queue `batch` for the thread and hand out its handle, without waiting for the storage. The
    /// commit deletes the records `batch`'s removals name, then writes each record of `batch` as
    /// its key's latest checkpoint and deletes each record it deletes, all of them durable
    /// together, and then covers `tokens`. The caller passes a batch that holds at least one
    /// removal or write and names each key once in its writes.
    /// Refuses every batch once the storage has failed a commit, and once the thread has stopped.
    ///
    /// # Panics
    ///
    /// Where the committer has not opened.
    pub(crate) fn write(
        &self,
        batch: Batch,
        tokens: Vec<u64>,
    ) -> Result<Arc<Written>, CheckpointError> {
        check_batch(&batch);
        let mut queue = self.state.queue();
        assert!(queue.opened, "a committer takes writes only after its open");
        if let Some(refusal) = queue.refusal() {
            return Err(refusal);
        }
        #[cfg(test)]
        {
            queue.written += batch
                .writes
                .iter()
                .flat_map(|(_, record)| record)
                .map(Vec::len)
                .sum::<usize>();
        }
        queue.last += 1;
        let written = Arc::new(Written {
            seq: queue.last,
            waiting: Mutex::new(Some(tokens)),
        });
        if queue.batches.is_empty() {
            queue.oldest = Some(Instant::now());
        }
        queue.batches.push((written.clone(), batch));
        drop(queue);
        self.state.queued.notify_one();
        Ok(written)
    }

    /// The run's tokens.
    pub(crate) fn tokens(&self) -> &Arc<Tokens> {
        &self.state.tokens
    }

    /// Cover `tokens` once `latest` is durable, at once where it is or where there is none: the
    /// operations of `tokens` wrote nothing, and `latest` is the batch that holds what they
    /// changed.
    pub(crate) fn cover(&self, latest: Option<&Arc<Written>>, tokens: Vec<u64>) {
        if let Some(latest) = latest
            && let Some(waiting) = &mut *latest.waiting()
        {
            waiting.extend(tokens);
            return;
        }
        self.state.tokens.cover(tokens);
    }

    /// Wait until `written` is durable. Answers the committer's refusal where it refuses the
    /// batch, or has refused a write before ([`failure`](Self::failure)) and the batch is not
    /// durable.
    pub(crate) fn wait_durable(&self, written: &Written) -> Result<(), CheckpointError> {
        let mut queue = self.state.queue();
        queue.waiting += 1;
        self.state.queued.notify_all();
        let waited = loop {
            // A batch durable before a refusal stays durable, so durability answers first.
            if written.durable() {
                break Ok(());
            }
            if let Some(refused) = queue.refusal() {
                break Err(refused);
            }
            queue = self
                .state
                .committed
                .wait(queue)
                .unwrap_or_else(PoisonError::into_inner);
        };
        queue.waiting -= 1;
        waited
    }

    /// Why the committer refuses every write from now on, where it does: its storage failed, or the
    /// thread stopped.
    pub(crate) fn failure(&self) -> Option<CheckpointError> {
        self.state.queue().refusal()
    }
}

impl Drop for CheckpointCommitter {
    /// Commit what is queued, then stop the thread, and raise a panic the thread ended with.
    fn drop(&mut self) {
        self.state.queue().closed = true;
        self.state.queued.notify_all();
        // The last handle can drop on the commit thread itself, at the end of an after-commit
        // pass whose run ended meanwhile. The thread then stops on its own once the queue drains.
        if let Some(thread) = self.thread.take()
            && thread.thread().id() != std::thread::current().id()
            && let Err(panic) = thread.join()
            && !std::thread::panicking()
        {
            std::panic::resume_unwind(panic);
        }
    }
}

/// Storage in memory that keeps every commit, for a test of a run through the commit thread
/// ([`crashed`](Self::crashed)).
#[cfg(test)]
#[derive(Default)]
pub(crate) struct MemoryStorage {
    // shared-state-ok: the storage's own records, which the commit thread and a test reach.
    state: Mutex<MemoryStorageState>,
}

#[cfg(test)]
#[derive(Default, Clone)]
struct MemoryStorageState {
    program: Option<u64>,
    /// Whether every commit fails from now on ([`fail_commits`](MemoryStorage::fail_commits)).
    failing: bool,
    durable: HashMap<CheckpointKey, Vec<u8>>,
    /// How many commits the storage has taken, and how many batches.
    commits: usize,
    batches: usize,
}

#[cfg(test)]
impl MemoryStorage {
    fn state(&self) -> MutexGuard<'_, MemoryStorageState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The storage a crash leaves now: every record committed so far, and nothing written later.
    pub(crate) fn crashed(&self) -> MemoryStorage {
        MemoryStorage {
            state: Mutex::new(self.state().clone()),
        }
    }

    /// The record the storage holds of `key`.
    pub(crate) fn record(&self, key: &CheckpointKey) -> Option<Vec<u8>> {
        self.state().durable.get(key).cloned()
    }

    /// Fail every commit from now on, as a disk that fills up does.
    pub(crate) fn fail_commits(&self) {
        self.state().failing = true;
    }

    /// How many commits the storage has taken, and how many batches they held.
    pub(crate) fn commits(&self) -> (usize, usize) {
        let state = self.state();
        (state.commits, state.batches)
    }
}

#[cfg(test)]
impl CheckpointStorage for MemoryStorage {
    fn open(&self, program: u64) -> Result<HashMap<CheckpointKey, Vec<u8>>, CheckpointError> {
        let mut state = self.state();
        if state.program.is_some_and(|recorded| recorded != program) {
            return Err(CheckpointError::OtherProgram);
        }
        state.program = Some(program);
        Ok(state.durable.clone())
    }

    fn commit(&self, batches: Vec<Batch>) -> Result<(), CheckpointError> {
        let mut state = self.state();
        if state.failing {
            return Err(CheckpointError::Storage("the disk is full".into()));
        }
        state.commits += 1;
        state.batches += batches.len();
        for batch in batches {
            super::records::make_durable(&mut state.durable, batch);
        }
        Ok(())
    }
}

#[cfg(test)]
pub(super) mod tests {
    use std::sync::Arc;

    use super::{COMMIT_INTERVAL, CheckpointCommitter, CheckpointStorage, MemoryStorage};
    use crate::interpreter::durability::records::{CheckpointError, CheckpointKey};
    use std::time::Instant;

    /// Storage whose commits wait until the test lets them through, so batches queue behind a
    /// commit in flight.
    #[derive(Default)]
    struct Held {
        storage: MemoryStorage,
        open: std::sync::Mutex<bool>,
        opened: std::sync::Condvar,
    }

    impl Held {
        fn let_through(&self) {
            *self
                .open
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner) = true;
            self.opened.notify_all();
        }
    }

    impl CheckpointStorage for Held {
        fn open(
            &self,
            program: u64,
        ) -> Result<std::collections::HashMap<CheckpointKey, Vec<u8>>, CheckpointError> {
            self.storage.open(program)
        }

        fn commit(&self, batches: Vec<super::Batch>) -> Result<(), CheckpointError> {
            let mut open = self.open.lock().expect("no test panics");
            while !*open {
                open = self.opened.wait(open).expect("no test panics");
            }
            drop(open);
            self.storage.commit(batches)
        }
    }

    /// A committer over blocked storage. The test can observe the first durability wait and
    /// release the storage. The guard opens storage on unwind before joining a waiting worker.
    pub(crate) fn blocked_storage() -> (Arc<CheckpointCommitter>, impl Fn(), impl Drop) {
        let held = Arc::new(Held::default());
        let release = LetThrough(held.clone());
        let writer = Arc::new(CheckpointCommitter::held(held));
        let waiting = writer.clone();
        (
            writer,
            move || {
                let (queue, _) = waiting
                    .state
                    .queued
                    .wait_timeout_while(
                        waiting.state.queue(),
                        std::time::Duration::from_secs(10),
                        |q| q.waiting == 0,
                    )
                    .unwrap();
                assert!(
                    queue.waiting > 0,
                    "a validated store package waits for storage"
                );
            },
            release,
        )
    }

    /// Lets a held storage's commits through when dropped, so a test that fails while the writer
    /// thread waits in a commit fails rather than hangs in the writer's drop.
    struct LetThrough(Arc<Held>);

    impl Drop for LetThrough {
        fn drop(&mut self) {
            self.0.let_through();
        }
    }

    fn record(key: usize, value: u8) -> super::Batch {
        super::Batch::of(vec![(CheckpointKey::unkeyed(key), Some(vec![value]))])
    }

    /// Wait until the commit thread has taken the queued batches into a commit.
    fn committing(writer: &CheckpointCommitter) {
        while !writer.state.queue().committing {
            std::thread::yield_now();
        }
    }

    #[test]
    fn a_write_returns_before_its_commit_and_batches_queued_behind_one_commit_together() {
        let held = Arc::new(Held::default());
        let writer = CheckpointCommitter::new(held.clone());
        let _let_through = LetThrough(held.clone());
        let _ = writer.open(7).expect("empty storage opens");
        let first = writer
            .write(record(0, 1), vec![])
            .expect("the committer takes the write");
        committing(&writer);
        let second = writer
            .write(record(1, 2), vec![])
            .expect("the committer takes the write");
        let third = writer
            .write(record(0, 3), vec![])
            .expect("the committer takes the write");
        assert!(
            Arc::ptr_eq(super::Written::later(&first, &third), &third)
                && Arc::ptr_eq(super::Written::later(&second, &first), &second),
            "a later write is the later batch"
        );
        assert!(!third.durable(), "nothing is durable yet");
        held.let_through();
        writer.wait_until_committed().expect("the storage commits");
        assert!(first.durable() && second.durable() && third.durable());
        assert_eq!(
            held.storage.commits(),
            (2, 3),
            "the batches queued behind the first commit commit together"
        );
        let records = held
            .storage
            .crashed()
            .open(7)
            .expect("the same program opens");
        assert_eq!(
            records,
            std::collections::HashMap::from([
                (CheckpointKey::unkeyed(0), vec![3]),
                (CheckpointKey::unkeyed(1), vec![2]),
            ]),
            "each key keeps its latest record"
        );
    }

    /// Wait until `done` holds, failing the test after a bound loose enough for a loaded machine.
    fn eventually(what: &str, done: impl Fn() -> bool) {
        let deadline = Instant::now() + 1000 * super::PASS_AGAIN;
        while !done() {
            assert!(Instant::now() < deadline, "{what}");
            std::thread::sleep(super::PASS_AGAIN / 10);
        }
    }

    /// The pass set with `after_commit` runs after each commit, and a pass that leaves work runs
    /// again with no further commit, the committer settling until it no longer does.
    #[test]
    fn a_pass_runs_after_a_commit_and_again_while_it_leaves_work() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let writer = CheckpointCommitter::new(Arc::new(MemoryStorage::default()));
        let passes = Arc::new(AtomicUsize::new(0));
        writer.after_commit(Box::new({
            let passes = passes.clone();
            // The first two passes leave work, the third does not.
            move || passes.fetch_add(1, Ordering::SeqCst) < 2
        }));
        let _ = writer.open(7).expect("empty storage opens");
        assert!(!writer.settling(), "nothing is queued");
        let written = writer
            .write(record(0, 1), vec![])
            .expect("the write is queued");
        writer.wait_until_committed().expect("the batch commits");
        eventually("the passes run until one leaves no work", || {
            passes.load(Ordering::SeqCst) == 3 && !writer.settling()
        });
        assert!(written.durable());
    }

    #[test]
    fn halting_cancels_the_pass_a_callback_scheduled() {
        let writer = CheckpointCommitter::in_memory();
        writer.open(7).unwrap();
        writer.after_commit(Box::new(|| true));
        writer.write(record(0, 1), vec![]).unwrap();
        writer.flush();
        assert!(writer.settling(), "the after-commit pass left work");
        assert_eq!(writer.halt_with_at_least(0), Some(0));
        assert!(
            !writer.settling(),
            "a halted committer has no pass left to run"
        );
    }

    #[test]
    fn a_flush_takes_over_a_pending_retry_before_running_the_pass() {
        let writer = CheckpointCommitter::in_memory();
        writer.open(7).unwrap();
        let state = Arc::downgrade(&writer.state);
        writer.after_commit(Box::new(move || {
            let state = state.upgrade().expect("the committer owns the active pass");
            let queue = state.queue();
            assert!(
                queue.forwarding && queue.again_at.is_none(),
                "a flush owns the pass exclusively and supersedes its pending retry"
            );
            false
        }));
        writer.state.queue().again_at = Some(Instant::now() + std::time::Duration::from_secs(3600));
        writer.write(record(0, 1), vec![]).unwrap();
        writer.flush();
        assert!(
            !writer.settling(),
            "a pass that finished its work leaves no timer"
        );
    }

    #[test]
    fn a_panicking_pass_leaves_no_work_to_settle() {
        let writer = CheckpointCommitter::new(Arc::new(MemoryStorage::default()));
        writer.after_commit(Box::new(|| panic!("the pass failed")));
        writer.open(7).unwrap();
        writer.write(record(0, 1), vec![]).unwrap();
        eventually("the committer reports the failed pass", || {
            writer.failure().is_some()
        });
        let settling = writer.settling();
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drop(writer))).is_err(),
            "dropping the stopped committer reports the pass panic"
        );
        assert!(!settling, "a stopped thread can pass on no more releases");
    }

    #[test]
    fn an_unwind_in_a_held_commit_or_its_pass_stops_the_committer() {
        for storage_panics in [true, false] {
            let writer = if storage_panics {
                CheckpointCommitter::held(Arc::new(Panics))
            } else {
                let writer = CheckpointCommitter::in_memory();
                writer.after_commit(Box::new(|| panic!("the pass failed")));
                writer
            };
            writer.open(7).unwrap();
            writer.write(record(0, 1), vec![]).unwrap();
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| writer.flush())).is_err()
            );
            writer.flush();
            assert!(matches!(
                writer.wait_until_committed(),
                Err(CheckpointError::Stopped)
            ));
            assert!(
                !writer.settling(),
                "a held committer that unwinds owes no pass"
            );
            assert!(matches!(
                writer.write(record(0, 2), vec![]),
                Err(CheckpointError::Stopped)
            ));
        }
    }

    #[test]
    fn a_refused_commit_cancels_the_scheduled_pass_and_keeps_its_tokens_uncovered() {
        struct Refuses;
        impl CheckpointStorage for Refuses {
            fn open(
                &self,
                _: u64,
            ) -> Result<std::collections::HashMap<CheckpointKey, Vec<u8>>, CheckpointError>
            {
                Ok(std::collections::HashMap::new())
            }
            fn commit(&self, _: Vec<super::Batch>) -> Result<(), CheckpointError> {
                Err(CheckpointError::Storage("refused".into()))
            }
        }
        let writer = CheckpointCommitter::held(Arc::new(Refuses));
        writer.open(7).unwrap();
        writer.state.queue().again_at = Some(Instant::now() + std::time::Duration::from_secs(3600));
        let token = writer.tokens().mint();
        let written = writer.write(record(0, 1), vec![token]).unwrap();
        writer.flush();
        assert!(matches!(
            writer.failure(),
            Some(CheckpointError::Storage(_))
        ));
        assert!(!writer.settling(), "a refused commit leaves no pass to run");
        assert!(
            !written.durable() && !writer.tokens().covered(token),
            "a storage refusal covers neither the batch nor its token"
        );
    }

    #[test]
    fn a_gate_advances_after_the_batch_covers_its_attached_tokens() {
        use crate::interpreter::durability::gate::ReleaseGate;
        use crate::interpreter::{BaseType, Extent, Tiling};
        let writer = CheckpointCommitter::in_memory();
        writer.open(7).unwrap();
        let tokens = writer.tokens();
        let first = tokens.mint();
        let second = tokens.mint();
        let third = tokens.mint();
        let written = writer.write(record(0, 1), vec![first]).unwrap();
        writer.cover(Some(&written), vec![second]);
        let tiling = Tiling::Scalar(Extent::Base(BaseType::Int));
        let gate = ReleaseGate::new(tiling.empty_guard());
        gate.issue(
            &tiling.universal_guard(),
            &tiling,
            vec![first, second, third],
        );
        assert!(!tokens.covered(first) && !tokens.covered(second));
        writer.flush();
        assert!(tokens.covered(first) && tokens.covered(second));
        assert_eq!(
            gate.durable(|t| tokens.covered(t)),
            None,
            "the release still waits for the third operation"
        );
        writer.cover(Some(&written), vec![third]);
        assert_eq!(
            gate.durable(|t| tokens.covered(t)),
            Some(tiling.universal_guard()),
            "attaching to a durable batch covers the final token at once"
        );
    }

    #[test]
    #[should_panic(expected = "a commit thread opens once")]
    fn a_writer_thread_refuses_a_second_open() {
        let writer = CheckpointCommitter::new(Arc::new(MemoryStorage::default()));
        writer.open(7).expect("empty storage opens");
        let _ = writer.open(7);
    }

    /// Storage whose commits panic.
    struct Panics;

    impl CheckpointStorage for Panics {
        fn open(
            &self,
            _: u64,
        ) -> Result<std::collections::HashMap<CheckpointKey, Vec<u8>>, CheckpointError> {
            Ok(std::collections::HashMap::new())
        }

        fn commit(&self, _: Vec<super::Batch>) -> Result<(), CheckpointError> {
            panic!("the storage fails");
        }
    }

    #[test]
    fn a_commit_that_panics_stops_the_committer_and_its_drop_raises_the_panic() {
        let writer = CheckpointCommitter::new(Arc::new(Panics));
        let _ = writer.open(7).expect("the storage opens");
        writer
            .write(record(0, 1), vec![])
            .expect("the write is queued");
        assert!(matches!(
            writer.wait_until_committed(),
            Err(CheckpointError::Stopped)
        ));
        assert!(matches!(
            writer.write(record(0, 2), vec![]),
            Err(CheckpointError::Stopped)
        ));
        let dropped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drop(writer)));
        assert!(dropped.is_err(), "the drop raises the thread's panic");
    }

    /// A halted committer commits nothing more. A wait for a batch queued before the halt is
    /// refused rather than committing it, and what a crash leaves holds only the commits before
    /// the halt.
    #[test]
    fn a_halted_committer_commits_nothing_more() {
        let committer = CheckpointCommitter::in_memory();
        let _ = committer.open(7).expect("empty storage opens");
        committer
            .write(record(0, 1), vec![])
            .expect("the committer takes the write");
        committer.flush();
        let queued = committer
            .write(record(0, 2), vec![])
            .expect("the committer takes the write");
        assert_eq!(committer.halt_with_at_least(1), Some(1));
        assert!(matches!(
            committer.wait_durable(&queued),
            Err(CheckpointError::Stopped)
        ));
        assert!(!queued.durable());
        assert!(matches!(
            committer.write(record(0, 3), vec![]),
            Err(CheckpointError::Stopped)
        ));
        let records = committer.crashed().open(7).expect("the same program opens");
        assert_eq!(
            records,
            std::collections::HashMap::from([(CheckpointKey::unkeyed(0), vec![1])]),
            "a crash after the halt keeps only the commits before it"
        );
    }

    #[test]
    fn dropping_the_committer_commits_what_is_queued() {
        let storage = Arc::new(MemoryStorage::default());
        let writer = CheckpointCommitter::new(storage.clone());
        let _ = writer.open(7).expect("empty storage opens");
        for value in 0..5 {
            writer
                .write(record(0, value), vec![])
                .expect("the committer takes the write");
        }
        drop(writer);
        let records = storage.crashed().open(7).expect("the same program opens");
        assert_eq!(records.get(&CheckpointKey::unkeyed(0)), Some(&vec![4]));
    }

    #[test]
    fn a_batch_is_read_back_once_durable_and_lost_before() {
        let committer = CheckpointCommitter::in_memory();
        let records = committer
            .open(7)
            .expect("a committer over empty storage opens");
        assert!(records.is_empty());
        let first = committer
            .write(record(0, 1), vec![])
            .expect("the committer takes the write");
        assert!(!first.durable());
        committer.flush();
        assert!(first.durable());
        let second = committer
            .write(record(0, 2), vec![])
            .expect("the committer takes the write");
        assert!(!second.durable());
        let records = committer.crashed().open(7).expect("the same program opens");
        assert_eq!(
            records,
            std::collections::HashMap::from([(CheckpointKey::unkeyed(0), vec![1])]),
            "a crash keeps the latest durable record"
        );
    }

    #[test]
    fn a_crash_keeps_a_prefix_of_the_batches_each_whole_or_not_at_all() {
        let committer = CheckpointCommitter::in_memory();
        let _ = committer
            .open(7)
            .expect("a committer over empty storage opens");
        let batch = |value| {
            super::Batch::of(vec![
                (CheckpointKey::unkeyed(0), Some(vec![value])),
                (CheckpointKey::Sink(0), Some(vec![value])),
            ])
        };
        committer
            .write(batch(1), vec![])
            .expect("the committer takes the write");
        committer
            .write(batch(2), vec![])
            .expect("the committer takes the write");
        committer.flush_first(1);
        assert_eq!(committer.uncommitted(), 1);
        let records = committer.crashed().open(7).expect("the same program opens");
        assert_eq!(
            records,
            std::collections::HashMap::from([
                (CheckpointKey::unkeyed(0), vec![1]),
                (CheckpointKey::Sink(0), vec![1]),
            ]),
            "a crash keeps each record of the durable batch and none of the later one"
        );
    }

    #[test]
    fn a_held_committer_commits_while_a_caller_waits() {
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let _ = committer
            .open(7)
            .expect("a committer over empty storage opens");
        let written = committer
            .write(record(0, 1), vec![])
            .expect("the committer takes the write");
        committer
            .wait_durable(&written)
            .expect("the wait lets the commit through");
        assert!(written.durable());
        committer
            .write(record(0, 2), vec![])
            .expect("the committer takes the write");
        assert_eq!(
            committer.uncommitted(),
            1,
            "with no waiter the committer holds again"
        );
    }

    #[test]
    fn a_committer_refuses_another_program() {
        let committer = CheckpointCommitter::in_memory();
        committer
            .open(7)
            .expect("a committer over empty storage opens");
        assert!(matches!(
            committer.another_process().open(8),
            Err(CheckpointError::OtherProgram)
        ));
    }

    /// A batch that no caller waits for becomes durable once it has waited the commit interval,
    /// with no step or wait to ask for it.
    #[test]
    fn a_batch_nobody_waits_for_is_durable_within_the_interval() {
        let writer = CheckpointCommitter::new(Arc::new(MemoryStorage::default()));
        let _ = writer.open(7).expect("empty storage opens");
        let written = writer
            .write(record(0, 1), vec![])
            .expect("the committer takes the write");
        // The claim is that the batch becomes durable with no waiter; the bound only keeps a
        // broken thread from hanging the test, and is loose for a loaded machine.
        let deadline = Instant::now() + 1000 * COMMIT_INTERVAL;
        while !written.durable() {
            assert!(
                Instant::now() < deadline,
                "the batch becomes durable with no waiter"
            );
            std::thread::sleep(COMMIT_INTERVAL / 10);
        }
    }

    #[test]
    fn waiting_with_nothing_written_returns_at_once() {
        let writer = CheckpointCommitter::new(Arc::new(MemoryStorage::default()));
        writer.wait_until_committed().expect("nothing waits");
    }
}
