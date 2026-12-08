//! The commit thread: the one thread that writes a durable run's checkpoint batches to storage and
//! makes them durable, several batches to one commit (`docs/durability.md`, "Checkpoints").
//!
//! [`CheckpointCommitter`] writes over a [`CheckpointStorage`]. Its `write` queues the batch with
//! the tokens it covers, hands out the batch's [`Written`] handle, and returns, so no step of a run
//! waits for the storage. The thread commits when a caller waits for a batch, when a quiescent run
//! asks for the queued batches, or once the oldest queued batch has waited [`COMMIT_INTERVAL`]. It
//! then takes every batch queued since its last commit and commits them to the storage in one
//! commit, under the fence its open answered. Then it marks each batch durable, covers the tokens
//! each batch carries ([`Tokens`]), and runs the durable run's pass, which passes on what the
//! durable records cover ([`CheckpointCommitter::after_commit`]).

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use super::records::{Batch, CheckpointError, CheckpointKey, Fence, check_batch};

/// Storage that makes batches durable in the order committed: a crash keeps a prefix of the
/// batches committed, each batch whole or not at all. Of each key it keeps the latest durable
/// record, and none where the latest durable write deletes it, as [`CheckpointCommitter`] requires.
pub(crate) trait CheckpointStorage: Send + Sync {
    /// Take the storage for one process running `program`, as [`CheckpointCommitter::open`] does.
    /// Answers [`CheckpointError::OtherProgram`] where the storage holds another program's records,
    /// and [`CheckpointError::Storage`] where the storage fails.
    fn open(
        &self,
        program: u64,
    ) -> Result<(Fence, HashMap<CheckpointKey, Vec<u8>>), CheckpointError>;

    /// Write `batches`, in order, and return once every one of them is durable. Refuses the
    /// batches of a fence an open has replaced ([`CheckpointError::Fenced`]), and answers
    /// [`CheckpointError::Storage`] where the storage fails.
    fn commit(&self, fence: Fence, batches: Vec<Batch>) -> Result<(), CheckpointError>;
}

/// Where a run's checkpoints are written, through a thread of its own (the module doc), as batches
/// of records that become durable whole: a crash keeps every record of a batch or none of them. A
/// write returns before its batch is durable, and the run learns which batches are from the
/// tokens their commits cover ([`Tokens`]). The storage keeps, per key, only the latest durable
/// record, and none for a key whose latest durable write deletes it.
///
/// A committer opens once, and a process that opens the storage again makes a new committer over
/// it, so every batch a committer takes carries the one fence its open answered. An open by another
/// committer of the same storage replaces that fence. From then on the committer refuses every
/// batch, at the write or at the commit that would have made it durable, and a batch refused at its
/// commit never becomes durable. No batch of the committer becomes durable after a refused one, so
/// no token a refused batch carries is covered.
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
    /// The fence the committer's one open answered, which every write carries. `None` before it.
    fence: Option<Fence>,
    /// Whether the storage refused a commit under the fence: another committer's open of the
    /// storage replaced it. Every write after it is refused, and the thread drops the queued
    /// batches.
    fenced: bool,
    /// Whether the thread has stopped: a commit panicked. Every write and wait after it is
    /// refused with [`CheckpointError::Stopped`].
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
        if let Some(failed) = &self.failed {
            return Some(failed.clone());
        }
        self.fenced.then_some(CheckpointError::Fenced)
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
                fence: None,
                fenced: false,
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
    /// [`CheckpointError::Stopped`] where the thread has stopped, and the refusal where a later
    /// open fenced the committer or the storage failed: the batches it refused never become
    /// durable.
    pub(crate) fn wait_until_committed(&self) -> Result<(), CheckpointError> {
        let mut queue = self.state.queue();
        queue.waiting += 1;
        self.state.queued.notify_all();
        while !queue.stopped
            && !queue.fenced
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
        if queue.fenced {
            return Err(CheckpointError::Fenced);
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
    /// committer that stops partway through committing them does. A commit the storage refuses drops them.
    #[cfg(test)]
    pub(crate) fn flush_first(&self, count: usize) {
        let (fence, taken) = {
            let mut queue = self.quiet();
            if queue.refusal().is_some() || queue.batches.is_empty() || count == 0 {
                return;
            }
            let count = count.min(queue.batches.len());
            let taken: Vec<_> = queue.batches.drain(..count).collect();
            queue.committing = true;
            queue.in_flight = taken.len();
            let fence = queue
                .fence
                .expect("a committer takes writes only after its open");
            (fence, taken)
        };
        let committed = self.state.commit(fence, taken);
        if !self.state.committed(committed) {
            self.state.run_after_commit();
        }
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
            queue.batches.clear();
            queue.oldest = None;
            drop(queue);
            self.0.committed.notify_all();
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
            let (fence, taken) = {
                let mut queue = self.queue();
                // A test's `flush_first` commits on its own thread; this thread takes no batch
                // while that commit is in flight, so the commits follow the order written.
                loop {
                    let now = Instant::now();
                    let ready = !queue.batches.is_empty()
                        && !queue.held_back()
                        && !queue.committing
                        && queue.demanded(now);
                    if ready || queue.closed {
                        break;
                    }
                    if queue.again_at.is_some_and(|again| now >= again) {
                        queue.again_at = None;
                        queue.forwarding = true;
                        drop(queue);
                        self.run_after_commit();
                        queue = self.queue();
                        continue;
                    }
                    // A queued batch nobody waits for is due once the oldest has waited the
                    // interval, and a pass that left work once its retry is due; the thread sleeps
                    // until the first of them, or until a write or a wait wakes it.
                    let commit_due = queue
                        .oldest
                        .filter(|_| !queue.held_back() && !queue.committing)
                        .map(|oldest| oldest + COMMIT_INTERVAL);
                    let due = [commit_due, queue.again_at]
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
                if queue.batches.is_empty() {
                    return;
                }
                queue.committing = true;
                queue.in_flight = queue.batches.len();
                queue.oldest = None;
                queue.hurried = false;
                let fence = queue
                    .fence
                    .expect("a committer takes writes only after its open");
                (fence, std::mem::take(&mut queue.batches))
            };
            let committed = self.commit(fence, taken);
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
        if again {
            queue.again_at = Some(Instant::now() + PASS_AGAIN);
        }
        drop(queue);
        self.committed.notify_all();
        self.queued.notify_all();
    }

    /// Record the end of a commit that answered `committed`, and wake every waiter. Answers
    /// whether the thread stops: the storage failed.
    fn committed(&self, committed: Result<bool, CheckpointError>) -> bool {
        let mut queue = self.queue();
        queue.committing = false;
        queue.in_flight = 0;
        queue.forwarding = matches!(committed, Ok(true)) && self.after_commit.get().is_some();
        let stop = match committed {
            Ok(true) => false,
            Ok(false) => {
                queue.fenced = true;
                queue.batches.clear();
                queue.oldest = None;
                queue.hurried = false;
                false
            }
            Err(failed) => {
                queue.failed = Some(failed);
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

    /// Commit `batches` to the storage in one commit under `fence`, then mark each durable and
    /// cover the tokens it carries. Answers whether the storage committed them, `false` where the
    /// storage refused the fence, or the storage failure after which the thread commits nothing
    /// more.
    ///
    /// # Panics
    ///
    /// Where the storage refuses a commit for a reason other than a fence or a storage failure.
    fn commit(
        &self,
        fence: Fence,
        batches: Vec<(Arc<Written>, Batch)>,
    ) -> Result<bool, CheckpointError> {
        let (written, batches): (Vec<Arc<Written>>, Vec<Batch>) = batches.into_iter().unzip();
        debug_assert!(
            !written.is_empty(),
            "the thread commits only where a batch is queued"
        );
        debug_assert!(
            written.windows(2).all(|pair| pair[0].seq < pair[1].seq),
            "a commit takes its batches in the order written"
        );
        match self.storage.commit(fence, batches) {
            Ok(()) => {
                for written in written {
                    let tokens = written.waiting().take();
                    self.tokens
                        .cover(tokens.expect("a batch becomes durable once"));
                }
                Ok(true)
            }
            Err(CheckpointError::Fenced) => Ok(false),
            Err(failed @ CheckpointError::Storage(_)) => Err(failed),
            Err(other) => panic!("the storage refuses a commit with {other:?}"),
        }
    }
}

impl CheckpointCommitter {
    /// Take the storage for one process running `program`, a digest of the program's text, and
    /// answer the latest durable record of each key. Records the open's fence, which every write of
    /// this committer carries. The first open of the storage records `program`, and every later
    /// open refuses another.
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
            queue.fence.is_none(),
            "a commit thread opens once; a later open makes a new commit thread"
        );
        let (fence, records) = self.state.storage.open(program)?;
        queue.fence = Some(fence);
        Ok(records)
    }

    /// Queue `batch` for the thread and hand out its handle, without waiting for the storage. The
    /// commit deletes the records `batch`'s removals name, then writes each record of `batch` as
    /// its key's latest checkpoint and deletes each record it deletes, all of them durable
    /// together, and then covers `tokens`. The caller passes a batch that holds at least one
    /// removal or write and names each key once in its writes.
    /// Refuses every batch once the storage has refused the committer's fence, and once the thread
    /// has stopped.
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
        assert!(
            queue.fence.is_some(),
            "a committer takes writes only after its open"
        );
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

    /// Why the committer refuses every write from now on, where it does: a later open fenced it
    /// out, or its storage failed.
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
    fence: u64,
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

    /// How many commits the storage has taken, and how many batches they held.
    pub(crate) fn commits(&self) -> (usize, usize) {
        let state = self.state();
        (state.commits, state.batches)
    }
}

#[cfg(test)]
impl CheckpointStorage for MemoryStorage {
    fn open(
        &self,
        program: u64,
    ) -> Result<(Fence, HashMap<CheckpointKey, Vec<u8>>), CheckpointError> {
        let mut state = self.state();
        if state.program.is_some_and(|recorded| recorded != program) {
            return Err(CheckpointError::OtherProgram);
        }
        state.program = Some(program);
        state.fence += 1;
        Ok((Fence(state.fence), state.durable.clone()))
    }

    fn commit(&self, fence: Fence, batches: Vec<Batch>) -> Result<(), CheckpointError> {
        let mut state = self.state();
        if fence.0 != state.fence {
            return Err(CheckpointError::Fenced);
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
mod tests {
    use std::sync::Arc;

    use super::{COMMIT_INTERVAL, CheckpointCommitter, CheckpointStorage, MemoryStorage};
    use crate::interpreter::durability::records::{CheckpointError, CheckpointKey, Fence};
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
        ) -> Result<(Fence, std::collections::HashMap<CheckpointKey, Vec<u8>>), CheckpointError>
        {
            self.storage.open(program)
        }

        fn commit(&self, fence: Fence, batches: Vec<super::Batch>) -> Result<(), CheckpointError> {
            let mut open = self.open.lock().expect("no test panics");
            while !*open {
                open = self.opened.wait(open).expect("no test panics");
            }
            drop(open);
            self.storage.commit(fence, batches)
        }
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
            .expect("the fence writes");
        committing(&writer);
        let second = writer
            .write(record(1, 2), vec![])
            .expect("the fence writes");
        let third = writer
            .write(record(0, 3), vec![])
            .expect("the fence writes");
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
        let (_, records) = held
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

    #[test]
    fn a_commit_refused_as_fenced_refuses_every_later_write() {
        let storage = Arc::new(MemoryStorage::default());
        let writer = CheckpointCommitter::new(storage.clone());
        let _ = writer.open(7).expect("empty storage opens");
        storage.open(7).expect("another process opens the storage");
        let token = writer.tokens().mint();
        let written = writer
            .write(record(0, 1), vec![token])
            .expect("the write is queued");
        assert!(
            matches!(writer.wait_until_committed(), Err(CheckpointError::Fenced)),
            "a refused batch is dropped, and the wait answers the refusal"
        );
        assert!(!written.durable());
        assert!(
            !writer.tokens().covered(token),
            "a refused batch covers nothing"
        );
        assert!(matches!(writer.failure(), Some(CheckpointError::Fenced)));
        assert!(matches!(
            writer.write(record(0, 2), vec![]),
            Err(CheckpointError::Fenced)
        ));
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
    fn a_later_writer_writes_after_an_earlier_writers_fence_is_refused() {
        let held = Arc::new(Held::default());
        let _let_through = LetThrough(held.clone());
        let earlier_writer = CheckpointCommitter::new(held.clone());
        let _ = earlier_writer.open(7).expect("empty storage opens");
        let refused = earlier_writer
            .write(record(0, 1), vec![])
            .expect("the write is queued");
        let later_writer = CheckpointCommitter::new(held.clone());
        let _ = later_writer.open(7).expect("the same program opens again");
        let first = later_writer
            .write(record(1, 2), vec![])
            .expect("the later fence writes");
        held.let_through();
        assert!(
            matches!(
                earlier_writer.wait_until_committed(),
                Err(CheckpointError::Fenced)
            ),
            "the storage refuses the earlier fence's batch"
        );
        later_writer
            .wait_until_committed()
            .expect("the later fence's batch commits");
        assert!(
            !refused.durable(),
            "the earlier writer's refused batch is never durable"
        );
        assert!(
            matches!(
                earlier_writer.write(record(0, 9), vec![]),
                Err(CheckpointError::Fenced)
            ),
            "the earlier writer refuses every write after its fence's refusal"
        );
        assert!(first.durable());
        let (_, records) = held
            .storage
            .crashed()
            .open(7)
            .expect("the same program opens");
        assert_eq!(
            records,
            std::collections::HashMap::from([(CheckpointKey::unkeyed(1), vec![2])]),
            "the earlier fence's batch never became durable"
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
        ) -> Result<(Fence, std::collections::HashMap<CheckpointKey, Vec<u8>>), CheckpointError>
        {
            Ok((Fence(1), std::collections::HashMap::new()))
        }

        fn commit(&self, _: Fence, _: Vec<super::Batch>) -> Result<(), CheckpointError> {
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

    #[test]
    fn dropping_the_committer_commits_what_is_queued() {
        let storage = Arc::new(MemoryStorage::default());
        let writer = CheckpointCommitter::new(storage.clone());
        let _ = writer.open(7).expect("empty storage opens");
        for value in 0..5 {
            writer
                .write(record(0, value), vec![])
                .expect("the fence writes");
        }
        drop(writer);
        let (_, records) = storage.crashed().open(7).expect("the same program opens");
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
            .expect("the open's fence writes");
        assert!(!first.durable());
        committer.flush();
        assert!(first.durable());
        let second = committer
            .write(record(0, 2), vec![])
            .expect("the open's fence writes");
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
            .expect("the open's fence writes");
        committer
            .write(batch(2), vec![])
            .expect("the open's fence writes");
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
            .expect("the open's fence writes");
        committer
            .wait_durable(&written)
            .expect("the wait lets the commit through");
        assert!(written.durable());
        committer
            .write(record(0, 2), vec![])
            .expect("the open's fence writes");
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

    #[test]
    fn a_batch_written_before_another_process_opens_is_refused_at_its_commit() {
        let committer = CheckpointCommitter::in_memory();
        let _ = committer
            .open(7)
            .expect("a committer over empty storage opens");
        let written = committer
            .write(record(0, 1), vec![])
            .expect("the open's fence writes");
        let other = committer.another_process();
        other.open(7).expect("the same program opens again");
        committer.flush();
        assert!(!written.durable(), "the refused batch is never durable");
        assert!(matches!(
            committer.wait_durable(&written),
            Err(CheckpointError::Fenced)
        ));
        assert!(matches!(
            committer.write(record(0, 2), vec![]),
            Err(CheckpointError::Fenced)
        ));
        let records = committer.crashed().open(7).expect("the same program opens");
        assert!(records.is_empty(), "the refused batch left no record");
    }

    /// A batch that no caller waits for becomes durable once it has waited the commit interval,
    /// with no step or wait to ask for it.
    #[test]
    fn a_batch_nobody_waits_for_is_durable_within_the_interval() {
        let writer = CheckpointCommitter::new(Arc::new(MemoryStorage::default()));
        let _ = writer.open(7).expect("empty storage opens");
        let written = writer
            .write(record(0, 1), vec![])
            .expect("the fence writes");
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
